import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s41662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 1035935128759353396) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 9297996777246626889772) (lf 17114325151) (lf 17114325151)) (node (lf 66527500754985) (lf 129751768203276) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3020136461) (lf 3260747) (lf 3020136461) (lf 3020136461)) (node (lf 1342130966965370924) (lf 1035951072684589152) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15906611405) (lf 9371954901322555981888) (lf 15906611405) (lf 15906611405)) (node (lf 1144045712428351662) (lf 87970862596116) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893331) (lf 864774700667502616) (lf 10268893331) (lf 10268893331)) (node (lf 3288703017) (lf 9371657643955939688476) (lf 3288703017) (lf 3288703017)) (node (lf 6241869851) (lf 98417296834586) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 8707601881097975398432) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915351) (lf 878296496611885096) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120705081) (lf 9371900838335818137628) (lf 8120705081) (lf 8120705081)) (node (lf 8657838173) (lf 1153052358504087662) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 8781713125362212110384) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1135009370007896122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119008) (lf 9150611975841031946284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020816129425576) (lf 81373390077966) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 927837191354310794) (lf 3244383) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 59926672416805) (lf 1135033563021803622) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998018190) (lf 1117018065336205412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395038865129520) (lf 108861583835156) (lf 1657395038865129520) (lf 1657395038865129520))) (node (node (lf 10805780629) (lf 774704907143184412) (lf 10805780629) (lf 10805780629)) (node (lf 105564995961000) (lf 7084324429206577840156) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492374438441861204) (lf 1112510064977739808) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 130852622024736) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552427150) (lf 1135014319756378152) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341787) (lf 9372080982320913285148) (lf 4228341787) (lf 4228341787)) (node (lf 15504023779) (lf 8559955859918876213260) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590849) (lf 1153049056546455620) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1155205) (lf 3391797) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 1144019867797536832) (lf 15503515783) (lf 15503515783)) (node (lf 12027736546106338197510) (lf 9297996781644673400884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 3375473) (lf 46731190542357) (lf 46731190542357)) (node (lf 129753983254668) (lf 7084360455804573614104) (lf 129753983254668) (lf 129753983254668)) (node (lf 134705007206549) (lf 1112470481216372748) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859795) (lf 999887084514967578) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 1008892087766876188) (lf 15944730714125) (lf 15944730714125)) (node (lf 101716973625493) (lf 9297942725255005323292) (lf 101716973625493) (lf 101716973625493)) (node (lf 9298167940976811344028) (lf 2023492) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419804) (lf 1062939679261229092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87046201075363972919820312) (lf 1116987274916986924) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362510381) (lf 9150359772062875484200) (lf 4362510381) (lf 4362510381)) (node (lf 130307766132901) (lf 87970325725196) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224555201) (lf 140752387571806) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 1026937276360065108) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246157188972610) (lf 8265006138411358617658) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135037413930598572) (lf 127552879132686) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 855780697969049742) (lf 8265105198911463276568) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798001593970114710) (lf 1071955127001006092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 15838576666) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223348365) (lf 837756401438113822) (lf 88521223348365) (lf 88521223348365)) (node (lf 1466535) (lf 9297996768450533867548) (lf 1466535) (lf 1466535)) (node (lf 140202699612375) (lf 15570722920) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747998) (lf 990888681219326000) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1335331) (lf 1026927929101942830) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 8265096200508301541416) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 96766418878476) (lf 131407277777063) (lf 131407277777063)) (lf 3260685)))) (node (node (node (node (lf 548871) (lf 3244315) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 864793392365174842) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575969) (lf 9150449846254446313516) (lf 8657575969) (lf 8657575969)) (node (lf 8121032745) (lf 8560280119092047478796) (lf 8121032745) (lf 8121032745))) (node (node (lf 918828891447050372) (lf 3227993) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288703013) (lf 1135030264486920288) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 9372081002112122585152) (lf 6375989319) (lf 6375989319)) (node (lf 7449976881) (lf 738671707312914452) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671546515) (lf 1008889888743620632) (lf 10671546515) (lf 10671546515)) (node (lf 4362477609) (lf 7084306414808068325404) (lf 4362477609) (lf 4362477609)) (node (lf 14967087323) (lf 2023450) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943288) (lf 96767761055776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 8412724189696705167388) (lf 12416622761) (lf 12416622761)) (node (lf 12987084341976450695200) (lf 639588117464072204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841401) (lf 14898937924) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597579) (lf 3424553) (lf 1597579) (lf 1597579)) (node (lf 3154452519) (lf 109964250579008) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 1117020815994978472) (lf 738668406630465550) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3288604687) (lf 3514795) (lf 3288604687) (lf 3288604687)) (node (lf 3020201997) (lf 1144050654123114616) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 9150593983432754987092) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 129752305074196) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278484) (lf 810733704162213916) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 417827) (lf 8412490002516081475612) (lf 417827) (lf 417827)) (node (lf 12839492374438441811996) (lf 12013830180) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 8707854082677108604960) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 878300894926897196) (lf 35736342749209) (lf 35736342749209)) (node (lf 137451705688242) (lf 8264916051025648255006) (lf 137451705688242) (lf 137451705688242)) (node (lf 15772442787) (lf 792710503452590092) (lf 15772442787) (lf 15772442787)) (node (lf 8658034785) (lf 127556637229126) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 125357748936804) (lf 57727649128485) (lf 57727649128485)) (node (lf 7896134315035445444742) (lf 9150449850652492824628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 8117360104038119899150) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980732527781374738436) (lf 3539313) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 7084387477402337886232) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 806234502648332300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 11006148634) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 51129237069837) (lf 51129237069837)) (node (lf 1098979476296319124) (lf 900818891990007836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826911) (lf 129754385449028) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 122056797306916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910169) (lf 1144021519279570988) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389140525) (lf 7084360464600666636328) (lf 8389140525) (lf 8389140525)) (node (lf 1062977070778040484) (lf 8781370831999322030092) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 1157564759124213952) (lf 130857722298476) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13490135173) (lf 3227973) (lf 13490135173) (lf 13490135173)) (node (lf 128104984289445) (lf 1135023663659057236) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925325) (lf 1135017069743407162) (lf 1925325) (lf 1925325)) (node (lf 1135037413527748780) (lf 9445723835731228196878) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 9298167903037351002136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967255) (lf 1112516660839645198) (lf 8120967255) (lf 8120967255)) (node (lf 16980549845) (lf 1044956066809085978) (lf 16980549845) (lf 16980549845))) (node (node (lf 87971467526284) (lf 109964250300446) (lf 87971467526284) (lf 87971467526284)) (node (lf 2023615) (lf 9298023790048298139676) (lf 2023615) (lf 2023615)) (node (lf 8265145767599913156766) (lf 15973376110) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 108863462883376) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1017911383462019235) (lf 1135014320159031342) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341883) (lf 9150611973642008690728) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 8781442889593360089100) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130181) (lf 954870335869190202) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 1035937877001551916) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835915977) (lf 9445732841830971326476) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3154370575) (lf 3178845) (lf 3154370575) (lf 3154370575)) (node (lf 368677) (lf 1035953271707844708) (lf 368677) (lf 368677)) (node (lf 6375989263) (lf 1035944475950366804) (lf 6375989263) (lf 6375989263)) (node (lf 8657936489) (lf 8117360107336654782484) (lf 8657936489) (lf 8657936489))) (node (node (lf 14429642887) (lf 1035935126880305176) (lf 14429642887) (lf 14429642887)) (node (lf 97318524526761) (lf 8412471988117571960860) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846151899) (lf 135805256138778) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 10737975328) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365609119) (lf 963877533915988008) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526425) (lf 8486529180390187106332) (lf 12953526425) (lf 12953526425)) (node (lf 141302345474209) (lf 9445372553860781031436) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658083961) (lf 17180917828) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 1008913531800387648) (lf 11342766243) (lf 11342766243)) (node (lf 1859779) (lf 9150611976940543574062) (lf 1859779) (lf 1859779)) (node (lf 909419) (lf 990869989521309710) (lf 909419) (lf 909419))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 8264843990133075312664) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 9150611998930776129622) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 9445723839029763080212) (lf 2007219) (lf 2007219))) (node (node (lf 10404368998033204142098) (lf 864776899690758172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466531) (lf 6862972507520915324956) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 1112511164757819428) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 792723698934480932) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293663) (lf 878307491996762156) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362559517) (lf 7084387480700872769566) (lf 4362559517) (lf 4362559517)) (node (lf 59930430971941) (lf 999876089398640652) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002361) (lf 122060555403356) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1171591) (lf 3244349) (lf 1171591) (lf 1171591)) (node (lf 10920940892388331929636) (lf 136352865214584) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012103) (lf 9298113875234985246772) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639781) (lf 990869989521653774) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 83418980840616371656237060) (lf 3506547) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 91277957943850287122137102) (lf 9298023787849274884120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376054855) (lf 9396215820) (lf 6376054855) (lf 6376054855)) (node (lf 8121131061) (lf 557082) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521685) (lf 1135014318951071772) (lf 51129505521685) (lf 51129505521685)) (node (lf 516135) (lf 9297969746852769595420) (lf 516135) (lf 516135)) (node (lf 69825364418591) (lf 1112516664597741638) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 140748495257636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123705863938201) (lf 878307492130979886) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389042205) (lf 9150422822457658785832) (lf 8389042205) (lf 8389042205)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8707908158857985982556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 109961364422788) (lf 3162439) (lf 109961364422788) (lf 109961364422788)) (node (lf 12416589993) (lf 1026938372113596502) (lf 12416589993) (lf 12416589993)) (node (lf 1925327) (lf 9150620990736868098106) (lf 1925327) (lf 1925327)) (node (lf 8523735087) (lf 738671705165348884) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309074) (lf 3539327) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 6420178592157042720796) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510256153) (lf 12013699092) (lf 6510256153) (lf 6510256153)) (node (lf 16443416757) (lf 1062977062656868378) (lf 16443416757) (lf 16443416757))) (node (node (lf 990879889489035404) (lf 1008913529518686238) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9076653869361316282518) (lf 1035937875927810076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 1071977669606621276) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887615) (lf 127555160834096) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894308389) (lf 864790093830291508) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 9371729710346070769708) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266164902) (lf 1044912086343778316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 1026927929907249210) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695649) (lf 9371909854331165917228) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899561) (lf 666610811921399822) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198828687) (lf 3293533) (lf 113811198828687) (lf 113811198828687)) (node (lf 892973) (lf 1135032463510175844) (lf 892973) (lf 892973)) (node (lf 13893165199) (lf 1035945575461994582) (lf 13893165199) (lf 13893165199)) (node (lf 1657395038999380072) (lf 990873288056537108) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 10330428900450345598996) (lf 711654512359882780) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 864788446912544936) (lf 9371702679952213475356) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057749) (lf 12013797408) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 120957017227296) (lf 2056315) (lf 2056315))) (node (node (lf 999887088878010510) (lf 1026927928699289640) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 16711622809) (lf 9150620974244193681436) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 666609715228344332) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658083905) (lf 1044957166320730180) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 1116998270033264704) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 7896044232040197341236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726115) (lf 6493992582353198022670) (lf 15906726115) (lf 15906726115))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 96768634421388) (lf 900814493674995736) (lf 96768634421388) (lf 96768634421388)) (node (lf 6241820693) (lf 9150621013826612281444) (lf 6241820693) (lf 6241820693)) (node (lf 2023603) (lf 792721498568917018) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 954848892238331932) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639445) (lf 8264925057125391384604) (lf 3825639445) (lf 3825639445)) (node (lf 139103322218653) (lf 135801497747504) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067565) (lf 8781442902787499622436) (lf 8658067565) (lf 8658067565))) (node (node (lf 4362346521) (lf 1008913530458210348) (lf 4362346521) (lf 4362346521)) (node (lf 8389091381) (lf 9150593953745941037086) (lf 8389091381) (lf 8389091381)) (node (lf 130307766132963) (lf 1152998479010938892) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358969537) (lf 140752253354076) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 1008922874092453972) (lf 97318121824421) (lf 97318121824421)) (node (lf 876623) (lf 9371954894725486215220) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 1152999578522910734) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626131) (lf 3424633) (lf 99516339626131) (lf 99516339626131)) (node (lf 131404458762415) (lf 7896161310237346398232) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951430) (lf 999897532962947084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852564565) (lf 13288128538) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946329101) (lf 878296495940796446) (lf 1946329101) (lf 1946329101)) (node (lf 1515687) (lf 7822257242551085383708) (lf 1515687) (lf 1515687)) (node (lf 123710025195679) (lf 14764925020) (lf 123710025195679) (lf 123710025195679)) (node (lf 1139548161054703836) (lf 9445777891021384646692) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1008894837821505688) (lf 963865987097739310) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658900736126092673052) (lf 1026930677478359080) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 108203214782563847118798886) (lf 8707601870102859120652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 9445795942803289505896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438312068) (lf 3342663) (lf 109962438312068) (lf 109962438312068)) (node (lf 8560118009301034123428) (lf 1135024766928781398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925339) (lf 8412679173491640680512) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 1044916484389945364) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 878294296514854936) (lf 1237015) (lf 1237015)) (node (lf 4362477615) (lf 7895918118056491204636) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248956272664) (lf 1044933529773604884) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 974951) (lf 738678304382681120) (lf 974951) (lf 974951))) (node (node (lf 52229017165847) (lf 1116999920575774750) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639449) (lf 8265096193911231774748) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 1062971569863491678) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578693311) (lf 8191345257408394657840) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 88255274414894044026257412) (lf 963877534721294388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 9297969755648862617644) (lf 12819325087) (lf 12819325087)) (node (lf 66527500755045) (lf 8560181039900245147660) (lf 66527500755045) (lf 66527500755045)) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1116999922052169780) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 900825490133614636) (lf 1581121) (lf 1581121)) (node (lf 8121032805) (lf 130851279847436) (lf 8121032805) (lf 8121032805))) (node (node (lf 1206988891270258692) (lf 3293515) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1342130966965354530) (lf 1117015862219309152) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14832738445) (lf 9150611986836148224064) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 8117288049742616723476) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 4362477613) (lf 6346436651858344083484) (lf 4362477613) (lf 4362477613)) (node (lf 6376087635) (lf 135800692178970) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 8781388857392947822624) (lf 2023639) (lf 2023639))) (node (node (lf 34636696870927) (lf 878297596123529256) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825541145) (lf 8265105201110486532124) (lf 3825541145) (lf 3825541145)) (node (lf 6510321697) (lf 5460875833932270125068) (lf 6510321697) (lf 6510321697)) (node (lf 9445881518900173848766) (lf 13288128580) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1135014320964337722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231053472) (lf 9150620983040286703660) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1049465172316979368) (lf 8117234003248553295886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842271574514024582) (lf 3277151) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288702989) (lf 1144040762276560998) (lf 3288702989) (lf 3288702989)) (node (lf 6107619411) (lf 1117019164847833190) (lf 6107619411) (lf 6107619411)) (node (lf 1007733) (lf 120956211920916) (lf 1007733) (lf 1007733))) (node (node (lf 101715631349909) (lf 878296495806578716) (lf 101715631349909) (lf 101715631349909)) (node (lf 105564995944616) (lf 900814493943431196) (lf 105564995944616) (lf 105564995944616)) (node (lf 12839366271999406669852) (lf 1112516662047604768) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 140748226822176) (lf 17114833147) (lf 17114833147))) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 483355) (lf 6862963501421172195358) (lf 483355) (lf 483355)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603)) (node (lf 8658067553) (lf 1153051255569743940) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1220741) (lf 3473717) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 7822284277342989189172) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742821) (lf 8707601871202370748430) (lf 7315742821) (lf 7315742821))) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693858444) (lf 8264952076524132401176) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 98415686139916) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 1044923081459761178) (lf 1859763) (lf 1859763))) (node (node (lf 1946378261) (lf 1008913529384468508) (lf 1946378261) (lf 1946378261)) (node (lf 134702322458773) (lf 9371729701549977747484) (lf 134702322458773) (lf 134702322458773)) (node (lf 9298167940976811278492) (lf 135804450734148) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768237) (lf 108862657576996) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357631641) (lf 1116999921515298860) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362510365) (lf 7084333443002902364200) (lf 4362510365) (lf 4362510365)) (node (lf 134705812644005) (lf 8117288045344570212364) (lf 134705812644005) (lf 134705812644005)) (node (lf 141303956119745) (lf 129757942218856) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11342651527) (lf 3547567) (lf 11342651527) (lf 11342651527)) (node (lf 15637749927) (lf 1035944475614822484) (lf 15637749927) (lf 15637749927)) (node (lf 1695949) (lf 9150449853951027707962) (lf 1695949) (lf 1695949)) (node (lf 1067481769849749676) (lf 129751902421006) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176731410598) (lf 9150548914451132366872) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510272597) (lf 1112519959240359948) (lf 6510272597) (lf 6510272597)) (node (lf 16712114389) (lf 15972810778) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682645) (lf 878304192522305566) (lf 121506840682645) (lf 121506840682645)) (node (lf 1466519) (lf 7822284264148849655836) (lf 1466519) (lf 1466519)) (node (lf 122610245099679) (lf 16577790056) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 1044931877553078320) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 303139) (lf 1035935128356700206) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 9150539916047970631720) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 8117360102938608271372) (lf 128108608413863) (lf 128108608413863)) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 878307492936286266) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862469153) (lf 9298023798844391161900) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835916005) (lf 8781641047976964751372) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453707914) (lf 3277145) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 401453) (lf 1144037459983581280) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 963886881912307796) (lf 7449731143) (lf 7449731143)) (node (lf 8657952873) (lf 90169885884436) (lf 8657952873) (lf 8657952873))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 14429642899) (lf 14429642899)) (node (lf 4362477609) (lf 900812294920142876) (lf 4362477609) (lf 4362477609)) (node (lf 14832853203) (lf 135804450734106) (lf 14832853203) (lf 14832853203)) (node (lf 141303956283625) (lf 8117360113933724549152) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326807) (lf 109962438205480) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622745) (lf 9150593952646429409308) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490653) (lf 78074720927756) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658083965) (lf 15570108484) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 8264979110216524578862) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 792711602964217870) (lf 1925227) (lf 1925227))) (node (node (lf 3288604685) (lf 3391845) (lf 3288604685) (lf 3288604685)) (node (lf 7315234853) (lf 1144050657881211000) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 9298167936022699835476) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 130851816718356) (lf 2056437) (lf 2056437))) (node (node (lf 32437673631771) (lf 878300893853155356) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 9150359765465805717532) (lf 417811) (lf 417811)) (node (lf 123709890978005) (lf 16577232932) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 8781641058972081029152) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 837764098019508268) (lf 53328528793625) (lf 53328528793625)) (node (lf 16778748082) (lf 9371720695450234617886) (lf 16778748082) (lf 16778748082)) (node (lf 8634112179769926238370) (lf 76970377560076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658034753) (lf 129755660517446) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 126457260105830) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 9298023803242437673012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 8560081961807954444302) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980840616371656237074) (lf 3391859) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 8264979098121896673304) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283796) (lf 1112479277309526028) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389599349) (lf 96761587040282) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241361947) (lf 1116978478823964700) (lf 6241361947) (lf 6241361947)) (node (lf 9002839869819446395028) (lf 7822230220953321111580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701911) (lf 135805658841156) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719069) (lf 127554355527716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954585) (lf 878300895061114926) (lf 123705863954585) (lf 123705863954585)) (node (lf 8389140509) (lf 7084387486198430908456) (lf 8389140509) (lf 8389140509)) (node (lf 1099005867797004452) (lf 9445453618654073847820) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 1157564758855778496) (lf 140753327095916) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13490266245) (lf 3260741) (lf 13490266245) (lf 13490266245)) (node (lf 12416524453) (lf 1135023667417153620) (lf 12416524453) (lf 12416524453)) (node (lf 1679499) (lf 9298167921729048674362) (lf 1679499) (lf 1679499)) (node (lf 1957999) (lf 8707908115977032499214) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 9371954879332323426328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272537) (lf 806234503185203220) (lf 6510272537) (lf 6510272537)) (node (lf 16980549813) (lf 1062970465587003418) (lf 16980549813) (lf 16980549813))) (node (node (lf 120957017759892) (lf 954870333990141982) (lf 120957017759892) (lf 120957017759892)) (node (lf 1368215) (lf 954873082634993692) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194654) (lf 16577839214) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 8781541988576371720240) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9150620980841263448104) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 9395798028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244303)))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 963877535123947578) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 1117002670294368300) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915945) (lf 8707908114877520871436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301985295) (lf 3195229) (lf 5301985295) (lf 5301985295)) (node (lf 3020201997) (lf 1117018061242564708) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 1117009269243183188) (lf 7449731087) (lf 7449731087)) (node (lf 7315726385) (lf 8560081965106489327636) (lf 7315726385) (lf 7315726385))) (node (node (lf 7895918115861830975622) (lf 1116999920173121560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 8486258964412544385052) (lf 106114751783085) (lf 106114751783085)) (node (lf 1126021967399051474) (lf 140749501890586) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153058410315284664) (lf 1044923081460056096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218043535) (lf 1008898684836642856) (lf 122606218043535) (lf 122606218043535)) (node (lf 16711688377) (lf 9150611967044938924060) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 666609712409772044) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023808609) (lf 1044956066809086020) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 1026926277485690944) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 7084387492795500675124) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 876643) (lf 1044913185855062030) (lf 876643) (lf 876643))) (node (node (lf 5570256915) (lf 3424615) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577765) (lf 8264898033328603856920) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 9150621006130030886998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 8707908119275567382548) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501156891) (lf 878307490923020316) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466515) (lf 900815593455075356) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 1071955128611618852) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 96768029491236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830105) (lf 109962706640940) (lf 2214830105) (lf 2214830105)) (node (lf 8389140539) (lf 9298023791147809767454) (lf 8389140539) (lf 8389140539)) (node (lf 57731139018789) (lf 1044912086343434252) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002337) (lf 127558113624156) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (node (lf 10920940896786378440740) (lf 138551888470140) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15570903238) (lf 9371900851529957670964) (lf 15570903238) (lf 15570903238)) (node (lf 130307900350637) (lf 1044913185855406094) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 963880281621315608) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 16577036300) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 120952453627930) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214830093) (lf 1144000076588236828) (lf 2214830093) (lf 2214830093)) (node (lf 93696104730989123072213014) (lf 9371756723147742019612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 1062958375723958342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153060609606975724) (lf 8781641061171104284708) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454621) (lf 109964250431534) (lf 123708011454621) (lf 123708011454621)) (node (lf 8388976669) (lf 9297996775047603634216) (lf 8388976669) (lf 8388976669)) (node (lf 61029942616135) (lf 90169349013516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293443) (lf 9445777921807710224476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 109962438164612) (lf 3211591) (lf 109962438164612) (lf 109962438164612)) (node (lf 128105521225897) (lf 1026938375871692886) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695883) (lf 9298194943326812946490) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 81368424071188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 702645114081869848) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719405) (lf 6862900449926877265948) (lf 3288719405) (lf 3288719405)) (node (lf 8120868889) (lf 9933086740) (lf 8120868889) (lf 8120868889)) (node (lf 9298276040562678857908) (lf 1153049056546455578) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 1026907585788018718) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 1117002669220626460) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1112519964609069148) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 129754184122416) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894341157) (lf 878307492533633076) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 1062926485121695756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1035935129162006586) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 9150593961442522431532) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474212521) (lf 6051198666989325418510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206178758790) (lf 3342685) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7315234829) (lf 1144039659006836836) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 1117010368754810966) (lf 16040845519) (lf 16040845519)) (node (lf 13577380159482921549872) (lf 999880487445495828) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 88520954929301) (lf 878288799225069596) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912544936) (lf 6420241642551826022428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332555767837) (lf 10738393120) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 122056528871456) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581619609750) (lf 1035935127954047016) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9150449853405299277976) (lf 9298194926834138529820) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140752589652128) (lf 81373255860236) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023611969) (lf 1153043558988234820) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1116999922857476160) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 738668408778031118) (lf 16846266603) (lf 16846266603))) (node (node (lf 945853788350218387) (lf 3342701) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 129754184655012) (lf 8264916047727113371672) (lf 129754184655012) (lf 129754184655012)) (node (lf 5704818709) (lf 9298276031209849946212) (lf 5704818709) (lf 5704818709)) (node (lf 2056419) (lf 87965493887002) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 954870333855924252) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557072917) (lf 8412499009715336232988) (lf 3557072917) (lf 3557072917)) (node (lf 139103053717661) (lf 12013928496) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067549) (lf 11006410788) (lf 8658067549) (lf 8658067549))) (node (node (lf 6509830169) (lf 1026915282369413164) (lf 6509830169) (lf 6509830169)) (node (lf 3959791645) (lf 9298167906335885885470) (lf 3959791645) (lf 3959791645)) (node (lf 128108474425509) (lf 6051252709085342334988) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358772929) (lf 127558247841886) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 1008922871206674499) (lf 11342766245) (lf 11342766245)) (node (lf 745539) (lf 9298185932829023305780) (lf 745539) (lf 745539)) (node (lf 130307497500845) (lf 108861181181966) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403519221903) (lf 8265096191712208519192) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951382) (lf 1112511163147206668) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852564533) (lf 14764703770) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 783713205909569566) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515671) (lf 8264979100320919928860) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 16577691740) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609204256988) (lf 8781713118765142343716) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1008911880453079196) (lf 963877534318641198) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1564735) (lf 1035937876733116456) (lf 1564735) (lf 1564735)) (node (lf 131407277777123) (lf 8781388846397831544844) (lf 131407277777123) (lf 131407277777123)) (lf 3383707))) (node (node (node (lf 1155211) (lf 3162443) (lf 1155211) (lf 1155211)) (node (lf 3959808045) (lf 1144031966183538774) (lf 3959808045) (lf 3959808045)) (node (lf 1794187) (lf 9298122889031309770816) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 1071938082556821524) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838675991) (lf 783709907374686232) (lf 5838675991) (lf 5838675991)) (node (lf 4362477615) (lf 8264852999531353325596) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248956256280) (lf 1112516661242298388) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974935) (lf 90170691190816) (lf 974935) (lf 974935))) (node (node (lf 34636831121423) (lf 1135014319085289502) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 8412670146501176623132) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 1062977067421630568) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 8560280138883256778800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044227608580) (lf 1008913530995081268) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 7084387488397454164012) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 120955675049996) (lf 57731273498665) (lf 57731273498665)) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 1135014320561684532) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362477601) (lf 8265006130714777223212) (lf 4362477601) (lf 4362477601)) (node (lf 7047258153) (lf 140746884644876) (lf 7047258153) (lf 7047258153))) (node (node (lf 774704907278172292) (lf 3342667) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1342130966965370914) (lf 1117015865977405536) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 15906480269) (lf 9298276011418640646208) (lf 15906480269) (lf 15906480269)) (node (lf 7449976937) (lf 8707583860102396117012) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 10268893319) (lf 10268893319)) (node (lf 4362477613) (lf 6420223628153316507676) (lf 4362477613) (lf 4362477613)) (node (lf 6376087579) (lf 16576446490) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 792721499911225376) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 878300894658461736) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 9150548916650155622428) (lf 8120639529) (lf 8120639529)) (node (lf 70925010313249) (lf 639588114645499916) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 1044943972181000260) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3375401) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 1144021520219095098) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933327044768) (lf 9372062976718496792620) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9150634525732254580904) (lf 8559955861018387841038) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214715405) (lf 3318163) (lf 2214715405) (lf 2214715405)) (node (lf 7315267629) (lf 1135043454868357240) (lf 7315267629) (lf 7315267629)) (node (lf 5839151123) (lf 8265105231896812109908) (lf 5839151123) (lf 5839151123)) (node (lf 958563) (lf 122055723565076) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 783712106397941788) (lf 12416393365) (lf 12416393365)) (node (lf 434227) (lf 7822194192156302082076) (lf 434227) (lf 434227)) (node (lf 12839492374438441861148) (lf 1112519960582537248) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 8191345248612301635616) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214846493) (lf 878297596391964716) (lf 2214846493) (lf 2214846493)) (node (lf 12752216242) (lf 900814494077648926) (lf 12752216242) (lf 12752216242)) (node (lf 15772475619) (lf 720652908340920332) (lf 15772475619) (lf 15772475619)) (node (lf 8658067521) (lf 120959567364166) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1351813) (lf 3359031) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 123158725681248) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 7896071253637961613364) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478821) (lf 792711604306575374) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 9150395792063801491480) (lf 1433647) (lf 1433647)) (node (lf 120960574963860) (lf 135799081484300) (lf 120960574963860) (lf 120960574963860)) (node (lf 1728691) (lf 1062937480237678618) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069845) (lf 1026906486276390940) (lf 51129237069845) (lf 51129237069845)) (node (lf 828761849185206420) (lf 6862999529118679597084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298154428528259072156) (lf 127555362160708) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224768221) (lf 8781541981979301953572) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677910173) (lf 1135001673426501676) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389140533) (lf 8264925063722461151272) (lf 8389140533) (lf 8389140533)) (node (lf 134706081079461) (lf 8560009903114404757516) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410592) (lf 130857453863016) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13490135175) (lf 3178821) (lf 13490135175) (lf 13490135175)) (node (lf 101716705222821) (lf 1117009265149542484) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 9298023806540972556346) (lf 1679555) (lf 1679555)) (node (lf 1135037413930401964) (lf 130851414065166) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190661) (lf 3391869) (lf 99516071190661) (lf 99516071190661)) (node (lf 1071953480082833550) (lf 8412724187497681911832) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8120885333) (lf 12013649934) (lf 8120885333) (lf 8120885333)) (node (lf 16712114357) (lf 17180917786) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682637) (lf 864777999202385950) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564839) (lf 8265006121918684200988) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 15839158380) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 1062946276330995760) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11208532131) (lf 1116988374428614702) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 8265105207707556298792) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 8560081960708442816524) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)))) (node (node (node (node (lf 548883) (lf 3293467) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 109963646165050) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268019740704) (lf 963880282963492908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608659657) (lf 9445723834631716569100) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702989) (lf 1144037463741677664) (lf 3288702989) (lf 3288702989)) (node (lf 5302181903) (lf 1008922878186094676) (lf 5302181903) (lf 5302181903)) (node (lf 7449944113) (lf 792714902841458708) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671546503) (lf 1026904287253135384) (lf 10671546503) (lf 10671546503)) (node (lf 401449) (lf 7822176177757792567324) (lf 401449) (lf 401449)) (node (lf 16846135515) (lf 135804584968218) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 8191147090228696973344) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282383) (lf 954855489308098600) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622837) (lf 9298167905236374257692) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212065) (lf 8559928838321111941132) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841377) (lf 15838576708) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 78069889187854) (lf 7449976939) (lf 7449976939))) (node (node (lf 149536802865166) (lf 3457381) (lf 149536802865166) (lf 149536802865166)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 140747421515796) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 837755301926486044) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482931) (lf 9297933718055750565916) (lf 1482931) (lf 1482931)) (node (lf 139103322218715) (lf 990890335318802468) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 8707908125872637149216) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362346527) (lf 878304193461829676) (lf 4362346527) (lf 4362346527)) (node (lf 4362559541) (lf 6862999530218191224862) (lf 4362559541) (lf 4362559541)) (node (lf 1876069) (lf 9395453964) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 130855172161606) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 126457260564582) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466154191170060422) (lf 1135017069340753972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792429613) (lf 8781442890692871716878) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840614172431630340) (lf 3424627) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243471) (lf 8265006119719660945432) (lf 4228243471) (lf 4228243471)) (node (lf 1761367) (lf 9395658764) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 11811553306) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888187405) (lf 1116999920441557020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1098977826827436180) (lf 8264952078723155656732) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690001951) (lf 13289021510) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 129753378816036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454623) (lf 837765197531136046) (lf 123708011454623) (lf 123708011454623)) (node (lf 3557138461) (lf 8412553059507934543912) (lf 3557138461) (lf 3557138461)) (node (lf 1099008066820260004) (lf 6493992581253686394892) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157563659344150720) (lf 140753461313646) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13490266265) (lf 3293509) (lf 13490266265) (lf 13490266265)) (node (lf 128105521160357) (lf 1144030866671910996) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695939) (lf 8486529196882861523002) (lf 1695939) (lf 1695939)) (node (lf 8523735143) (lf 8781695092272004923406) (lf 8523735143) (lf 8523735143))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 9150611964845915668504) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 1112479277846396948) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 1071977664975962138) (lf 16443547861) (lf 16443547861))) (node (node (lf 120957017759884) (lf 963877533244899358) (lf 120957017759884) (lf 120957017759884)) (node (lf 2023591) (lf 1008916278163537948) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161129118) (lf 17181335680) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985919) (lf 120958090969136) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 29140078370853) (lf 837768496066019380) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 7084333445201925619756) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 990868890010025996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326223)))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 1008913531397734458) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 8265096202707324796972) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608430249) (lf 8781695091172493295628) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105864873598982) (lf 3244381) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7315234853) (lf 1117018065000661092) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 1144030867007455316) (lf 14966972615) (lf 14966972615)) (node (lf 8657936433) (lf 8707655917696434176020) (lf 8657936433) (lf 8657936433))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 9150341751067296202780) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 1112479278651703328) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 1062937480237973536) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592719) (lf 1008913530189774888) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416524441) (lf 9298185919634883772444) (lf 12416524441) (lf 12416524441)) (node (lf 123709958095008) (lf 5903624713299868942348) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023808577) (lf 1062970465587003460) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 1026927930309902400) (lf 11342766215) (lf 11342766215)) (node (lf 1459212463387459588) (lf 900822192135553076) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1007723) (lf 87970459942926) (lf 1007723) (lf 1007723))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130304007577741) (lf 6641602569237720039448) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 9298276029010826690656) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 9445804903823055896596) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426366930962) (lf 109961632899100) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1482805) (lf 7822203199355556839452) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 1112519960850972708) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8117360116132747804708) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 109964250415148) (lf 4362346525) (lf 4362346525)) (node (lf 3959857197) (lf 1035937876062027806) (lf 3959857197) (lf 3959857197)) (node (lf 59930162274341) (lf 1062926485121351692) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002305) (lf 129757136912476) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1368199) (lf 3309885) (lf 1368199) (lf 1368199)) (node (lf 10920940896786848227366) (lf 139651400097918) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 647235) (lf 9298122882434240004148) (lf 647235) (lf 647235)) (node (lf 139104127639725) (lf 1062927584633323534) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190675) (lf 3375481) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 1008916277895102488) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211661586583) (lf 990890333708189708) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 127550328700954) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521677) (lf 1144021518205829148) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515699) (lf 7084387479601361141788) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664121374) (lf 14764703795) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153060609606975708) (lf 8781650068370359042084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 123708011454617) (lf 954858787842981934) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658630516849915559964) (lf 8265006128515753967656) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 57731273252903) (lf 8191093036038052151308) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 9445804944504986124382) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652477572) (lf 3227975) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 15637815465) (lf 1117010364661170262) (lf 15637815465) (lf 15637815465)) (node (lf 1794243) (lf 8265096213702441074752) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 9932324884) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957683957892) (lf 878287699444989976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 900806797361922076) (lf 3288719401) (lf 3288719401)) (node (lf 8120967193) (lf 16577101844) (lf 8120967193) (lf 8120967193)) (node (lf 991351) (lf 1153052355081388058) (lf 991351) (lf 991351))) (node (node (lf 18144022454287) (lf 1026927928028200990) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543157) (lf 1135017067730141212) (lf 4362543157) (lf 4362543157)) (node (lf 6510338141) (lf 1044957171353976926) (lf 6510338141) (lf 6510338141)) (node (lf 140204578824415) (lf 130853695766576) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88253503491431971867082756) (lf 109964250480692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 1152998479011282956) (lf 1908841) (lf 1908841)) (lf 3391763)))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 1116994971498381370) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194036617376) (lf 9298167914032467279916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835670185) (lf 6493920524759159963662) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394254614662) (lf 3162463) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703013) (lf 1144039662764933220) (lf 3288703013) (lf 3288703013)) (node (lf 14966972559) (lf 1117015866312949856) (lf 14966972559) (lf 14966972559)) (node (lf 1657385143260479536) (lf 1044916484390289428) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10268893333) (lf 756690508633669660) (lf 10268893333) (lf 10268893333)) (node (lf 97318457409704) (lf 6641602571436743295004) (lf 97318457409704) (lf 97318457409704)) (node (lf 68725987057693) (lf 16577200160) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615723) (lf 127554087092256) (lf 8389615723) (lf 8389615723))) (node (node (lf 999903581619609742) (lf 1116985075893731368) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8117234002149041668108) (lf 6913040483) (lf 6913040483)) (node (lf 8658067577) (lf 1062977062656868420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 1135012668542779456) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504854511682) (lf 8412553066105004310580) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 90169483231246) (lf 16040943843) (lf 16040943843))) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 8264925054926368129048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995510293) (lf 9372081032898448162936) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 10737680410) (lf 2056403) (lf 2056403))) (node (node (lf 2214830107) (lf 963856091493089308) (lf 2214830107) (lf 2214830107)) (node (lf 7852171301) (lf 8486285986010308657180) (lf 7852171301) (lf 7852171301)) (node (lf 9298167940976811344076) (lf 16577331248) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389566573) (lf 990882084149559332) (lf 8389566573) (lf 8389566573))) (node (node (lf 53330676293657) (lf 1026927928967725100) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389091373) (lf 9371954882630858309662) (lf 8389091373) (lf 8389091373)) (node (lf 130307497681061) (lf 6493974566855176880140) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 129757271130206) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 1008922877850550356) (lf 128104447402149) (lf 128104447402149)) (node (lf 876611) (lf 7822284280641524072506) (lf 876611) (lf 876611)) (node (lf 139104127393965) (lf 120955809267726) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283283) (lf 3473785) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 9150539907251877609496) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 1044933529236733964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852433461) (lf 14898937882) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361941) (lf 878297595452440606) (lf 6241361941) (lf 6241361941)) (node (lf 2023609) (lf 8412553052910864777244) (lf 2023609) (lf 2023609)) (node (lf 123710025162911) (lf 14899634270) (lf 123710025162911) (lf 123710025162911)) (node (lf 2089087) (lf 9445804912619148918820) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079192) (lf 1008913530592428078) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592315) (lf 1117002670025932840) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 792710504794947596) (lf 128108608643271) (lf 128108608643271)) (lf 3178765))) (node (node (node (lf 1171595) (lf 3195211) (lf 1171595) (lf 1171595)) (node (lf 1342104577880981538) (lf 1026943869671735392) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925259) (lf 9150593972437638709312) (lf 1925259) (lf 1925259)) (node (lf 1076488969238724782) (lf 6051252713483388846100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5838659603) (lf 878297595049787416) (lf 5838659603) (lf 5838659603)) (node (lf 401455) (lf 8412426952121298173980) (lf 401455) (lf 401455)) (node (lf 1794139) (lf 1062947928283119636) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 8117306070738196004896) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 1144001176099864606) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 9150539909450900865052) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 1071984266676387944) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106334) (lf 8707854091473201627184) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95119098552483) (lf 1026919680415924276) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 8264979109117012951084) (lf 12819226783) (lf 12819226783)) (node (lf 8121032807) (lf 122055186694156) (lf 8121032807) (lf 8121032807)) (lf 3277077))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 125906229436579) (lf 1144021519816441908) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575985) (lf 8412580083304722071596) (lf 8657575985) (lf 8657575985)) (node (lf 66527500738601) (lf 8191345237617185357836) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918820095354028164) (lf 3211609) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1417261) (lf 1135030260728823904) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9372062987713613070400) (lf 1695823) (lf 1695823)) (node (lf 8657952877) (lf 8781370836397368541204) (lf 8657952877) (lf 8657952877))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 14429659287) (lf 14429659287)) (node (lf 401453) (lf 6862945485923151052828) (lf 401453) (lf 401453)) (node (lf 104576584825608357357961242) (lf 1466394) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034793) (lf 7305703374689027883040) (lf 8658034793) (lf 8658034793))) (node (node (lf 86441664369572614550765582) (lf 878304193193394216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 6051171644292049518604) (lf 8657838113) (lf 8657838113)) (node (lf 2105473) (lf 14764703812) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3408169) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 109964048818240) (lf 1368103) (lf 1368103)) (node (lf 1153027619828400288) (lf 900818893197967406) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117020816129196200) (lf 720654007852548110) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288457229) (lf 3473761) (lf 3288457229) (lf 3288457229)) (node (lf 59926672416781) (lf 1135043458626453624) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 127553281785876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 878297595318222876) (lf 12416458905) (lf 12416458905)) (node (lf 483379) (lf 8264916049926136627228) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 806241101328810020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 8560280130087163756576) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214846489) (lf 810742500255236140) (lf 2214846489) (lf 2214846489)) (node (lf 137451705688242) (lf 7895981169550786134046) (lf 137451705688242) (lf 137451705688242)) (node (lf 15504007331) (lf 738667307118837772) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 122059079008326) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 125357748478052) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007083520135) (lf 8265006135112823734324) (lf 127007083520135) (lf 127007083520135)) (node (lf 8389501029) (lf 96766553096206) (lf 8389501029) (lf 8389501029))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719375) (lf 9297969744653746339864) (lf 3288719375) (lf 3288719375)) (node (lf 134154714497172) (lf 1112477078286237708) (lf 134154714497172) (lf 134154714497172)) (node (lf 9224480056518695862450) (lf 1071944679626637338) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946378253) (lf 1026927927893983260) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319140) (lf 7084360458003596869660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976408625308) (lf 135805256138820) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180253) (lf 120957285662756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863954589) (lf 1135014320024813612) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362444829) (lf 8412499016312405999656) (lf 4362444829) (lf 4362444829)) (node (lf 1099008067021611234) (lf 8707583855704349605900) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124410560) (lf 140753058660456) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11342651525) (lf 3195205) (lf 11342651525) (lf 11342651525)) (node (lf 11879653541) (lf 1117009268907638868) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 1117002671233892410) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 140747018862606) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071961176731410574) (lf 9150593950447406153752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839167513) (lf 16577052686) (lf 5839167513) (lf 5839167513)) (node (lf 16980549861) (lf 999920069864292378) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572181645) (lf 878307491057238046) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564823) (lf 9150449837458353291292) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194702) (lf 16577822828) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711701987074490430) (lf 1071953475719954480) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15235063971) (lf 1116999921649516590) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 8486529186987256873000) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526567) (lf 8707655913298387664908) (lf 131407143526567) (lf 131407143526567)) (lf 3162383)))) (node (node (node (node (lf 548899) (lf 3326235) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 109964250529850) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 1026930677746794540) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659625) (lf 8781650055176219508748) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 1035953267949748324) (lf 7315267629) (lf 7315267629)) (node (lf 7449862223) (lf 1026937276695609428) (lf 7449862223) (lf 7449862223)) (node (lf 8657952817) (lf 96766955749396) (lf 8657952817) (lf 8657952817))) (node (node (lf 14429708439) (lf 1026927927625547800) (lf 14429708439) (lf 14429708439)) (node (lf 532529) (lf 8264898035527627112476) (lf 532529) (lf 532529)) (node (lf 14967070931) (lf 127555362160666) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284712) (lf 8781442900588476366880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326799) (lf 954870334661230632) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526441) (lf 9371954881531346681884) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 8707502790911056789516) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841345) (lf 15972810820) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1008911878976176192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 893035) (lf 9529671694) (lf 893035) (lf 893035))) (node (node (lf 149536802865164) (lf 3359079) (lf 149536802865164) (lf 149536802865164)) (node (lf 7315234829) (lf 7822122132363240767512) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 8560280123490093989908) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845128286226) (lf 878304192388087836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1532083) (lf 9371720694350722990108) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 999897534573559844) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816699) (lf 8781713116566119088160) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509830175) (lf 864785695783780396) (lf 6509830175) (lf 6509830175)) (node (lf 4362559533) (lf 7084360459103108497438) (lf 4362559533) (lf 4362559533)) (node (lf 59930430971973) (lf 990868890009681932) (lf 59930430971973) (lf 59930430971973)) (node (lf 8657838145) (lf 140750776959046) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 89464347826477860678582308) (lf 136352864755832) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489704943750) (lf 8265096207105371308084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590572) (lf 9530015758) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371454885892) (lf 3473779) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468943) (lf 8412580072309605793816) (lf 7449468943) (lf 7449468943)) (node (lf 5839151175) (lf 12013633548) (lf 5839151175) (lf 5839151175)) (node (lf 8121131093) (lf 990888681219162138) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214830101) (lf 1134992877333479452) (lf 2214830101) (lf 2214830101)) (node (lf 466983) (lf 9150395794262824747036) (lf 466983) (lf 466983)) (node (lf 69825498701855) (lf 16577511494) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527069) (lf 130852890460196) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677893785) (lf 878304193596047406) (lf 106113677893785) (lf 106113677893785)) (node (lf 8389042221) (lf 8486340035802906968104) (lf 8389042221) (lf 8389042221)) (node (lf 1099008067021611172) (lf 738667309266403340) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162371) (lf 9445732885811436437596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92369178378372) (lf 3342661) (lf 92369178378372) (lf 92369178378372)) (node (lf 15637749925) (lf 1008923977362178134) (lf 15637749925) (lf 15637749925)) (node (lf 1794255) (lf 9150611983537613340730) (lf 1794255) (lf 1794255)) (node (lf 7449927727) (lf 8781713106670514438158) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 6198817663272125448220) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967253) (lf 9932529684) (lf 8120967253) (lf 8120967253)) (node (lf 16443547829) (lf 1153042459476590618) (lf 16443547829) (lf 16443547829))) (node (node (lf 120956816359564) (lf 1008893187278503966) (lf 120956816359564) (lf 120956816359564)) (node (lf 2023575) (lf 1026930676673052700) (lf 2023575) (lf 2023575)) (node (lf 9371954918370892693662) (lf 17181892736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887647) (lf 122057602613296) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528357437477) (lf 878304193998700596) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 8264925065921484406828) (lf 12953575611) (lf 12953575611)) (node (lf 9076843046387410583718) (lf 999876089398984716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440913)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1026922978950807610) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695665) (lf 8265105209906579554348) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 9445777877827245113356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198697607) (lf 3277149) (lf 113811198697607) (lf 113811198697607)) (node (lf 368653) (lf 1135032459752079460) (lf 368653) (lf 368653)) (node (lf 16040714439) (lf 1008923977697722454) (lf 16040714439) (lf 16040714439)) (node (lf 8657903665) (lf 9932668948) (lf 8657903665) (lf 8657903665))) (node (node (lf 2214797333) (lf 1144021517937393688) (lf 2214797333) (lf 2214797333)) (node (lf 106114751766697) (lf 9297915703657241051164) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725718605853) (lf 10737836064) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 108862389141536) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 855771900802154638) (lf 1026913083346157608) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16711622825) (lf 9371972895929856196636) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 6051198665889813790732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658083937) (lf 1153042459476590660) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 1035935129564659776) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 7822257255745224917044) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 8117288046444081840142) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 6862963498122637312024) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820741) (lf 9372063005305799114848) (lf 6241820741) (lf 6241820741)) (node (lf 2023635) (lf 738678302235164698) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 109964250284060) (lf 1286173) (lf 1286173)) (node (lf 3825639461) (lf 7895990175650529263644) (lf 3825639461) (lf 3825639461)) (node (lf 139103322218701) (lf 98418102403120) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615725) (lf 8707655926492527198244) (lf 8389615725) (lf 8389615725))) (node (node (lf 6509830173) (lf 954870334929666092) (lf 6509830173) (lf 6509830173)) (node (lf 3959857181) (lf 8412679154799943008286) (lf 3959857181) (lf 3959857181)) (node (lf 107598678076773038304280612) (lf 1071933684510310412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969569) (lf 130856648556636) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1630343) (lf 3326269) (lf 1630343) (lf 1630343)) (node (lf 10920940896786848227364) (lf 963886881576763476) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 745551) (lf 9298167918430513791028) (lf 745551) (lf 745551)) (node (lf 139104127590605) (lf 1071934784022282254) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108257235091) (lf 3408249) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015240155279) (lf 1117002668952191000) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 1112510063635562508) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566517) (lf 129749620391962) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241394717) (lf 878294296917508126) (lf 6241394717) (lf 6241394717)) (node (lf 1564857) (lf 900822190524940316) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 14765416540) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1153060609606910172) (lf 8781695104366632828964) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 864779649745649816) (lf 954870335063883822) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11658900736126495326236) (lf 954873083440300072) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 61029808365639) (lf 8560027917512914272268) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326211) (lf 8781713156148537688168) (lf 3326211) (lf 3326211)))) (node (node (node (lf 109962438312070) (lf 3260743) (lf 109962438312070) (lf 109962438312070)) (node (lf 15637881001) (lf 1117010368419266646) (lf 15637881001) (lf 15637881001)) (node (lf 1925315) (lf 9298113881832055013440) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 990873288056193044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309060) (lf 711652313336627224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 7822131141761518780444) (lf 3288719401) (lf 3288719401)) (node (lf 1549291054145634328) (lf 990890334245060628) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1040503) (lf 6493992592248802672672) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 1035935127282958366) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 7896161312436369653788) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 1112516666208354398) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824383) (lf 140749300564016) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274378863047984037892) (lf 954870335466537012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 8264952087519248678956) (lf 12819325103) (lf 12819325103)) (node (lf 7047274597) (lf 108861046964236) (lf 7047274597) (lf 7047274597)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1116999922454822970) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231119024) (lf 9371954890327439704108) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1117020816129425608) (lf 666610814739972110) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927837190347636870) (lf 3211615) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 26941055082509) (lf 1117019164512288870) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 1035953272043389028) (lf 16040714383) (lf 16040714383)) (node (lf 1657395038999347248) (lf 1062930883168206868) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 10805780631) (lf 878294296783290396) (lf 10805780631) (lf 10805780631)) (node (lf 105564995961004) (lf 6862963500321660567580) (lf 105564995961004) (lf 105564995961004)) (node (lf 68725718556701) (lf 990890335050367008) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 129753110380576) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843072142) (lf 1116999921246863400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516155) (lf 9372062967922403770396) (lf 516155) (lf 516155)) (node (lf 7181475939) (lf 8191020978444014092300) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590881) (lf 1071984262045827140) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 12027664488512300269574) (lf 9150422829054728552500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 8117306060842591354894) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 129754184654988) (lf 6862999526919656341528) (lf 129754184654988) (lf 129754184654988)) (node (lf 121510330785941) (lf 806225706555179020) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056371) (lf 990879885126008858) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 963877533110681628) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568007182266614972436) (lf 9150368772665060474908) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8265136760400524181660) (lf 1466436) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389501021) (lf 1044925280483311652) (lf 8389501021) (lf 8389501021))) (node (node (lf 6510092321) (lf 1035935128222482476) (lf 6510092321) (lf 6510092321)) (node (lf 8389091357) (lf 8486276985408123666472) (lf 8389091357) (lf 8389091357)) (node (lf 134706081112293) (lf 720652910756888588) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 130856782774366) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 13355901063) (lf 13355901063)) (node (lf 11879653543) (lf 1026937272601968724) (lf 11879653543) (lf 11879653543)) (node (lf 876635) (lf 7896071256936496496698) (lf 876635) (lf 876635)) (node (lf 1135037413930598604) (lf 122055320911886) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 86321931657349) (lf 3539321) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458745999) (lf 9298113859841822457880) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553853078) (lf 1112516660705427468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 15570108442) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241361933) (lf 878300893987373086) (lf 6241361933) (lf 6241361933)) (node (lf 1564851) (lf 9150422815860589019164) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 16577708126) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 11811717168) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880453062808) (lf 1026916381881040942) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 7896161319033439420456) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 7305703363693911605260) (lf 131407277777095) (lf 131407277777095)) (lf 3244301))) (node (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 1342130966160048162) (lf 1026943873429831776) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8634058124478226382986) (lf 9298167925027583557696) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712696787118) (lf 720657308803399700) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838725143) (lf 878300893584719896) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 9150296715071022415900) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 135800423710746) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 8560027928508030550048) (lf 2089207) (lf 2089207))) (node (node (lf 17044242358287) (lf 1144021518340046878) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543129) (lf 9298113862040845713436) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 1112519965414375528) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106302) (lf 8781695110963702595632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517145063587) (lf 1026927929504596020) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 9150422824656682041388) (lf 17114325167) (lf 17114325167)) (node (lf 7047274537) (lf 127552744914956) (lf 7047274537) (lf 7047274537)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p41662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x594043510f8e061bfc2b8510d88ce118c885c7030dfe159a884c3610d8617b2405c8bf1015441e3b7856ca20b104c20c8370a2071194235910186660cc401850ffa1fe3ee42ba8fc0a1ff15ec2c08fb0a1fb10b47f88371089611341188473092a00c425784daa1f709dc0928074a1f301cc0388395025143de0c4818d06e122e61158fda8adf229445c456b8ade11bc2b550f58216136a422c6ff07f621123c0c6ff0f01436e3948752a1231c6c37b878b0ce21d8a552c32d01c20e2c1a443a5865e0e9251eca3d14721e9455247a7a1b642443d38a82a1e70d6c1ab81a0a1e316342a14885910a11821d2c3f907491c4e37e8712a1df01f485f50458dfa4112876c3f5083d1c5e37e8716a1d70e8c76650e9a1d224b41de8920a1d30efc1e989aaa1cf24640488924a1bf0b8411f8678a14b437c7845015802a00741c88a2f871e01ba4b7c47b08e615b40d8856691d3429447449018dfa40520dec399202906c603e83f3021e065a0d5c1ab145e25bc48441ab835606c448041ab837a06aa570c029004e005400e8473020e2b82872c07d21c70d6c1ab819692fb0f741f18961151625f2870c8eb11d1437e03d807d1c8e43760528de0a1b7424451c50d98a0a061409850d783a6108a86ac0b10261219e4718866a1a704c4868cffb0fb9411630e9044a19f043c866c4a709b923de3f2885910dd06c60d888f692df06a40de896ea1970ff417050c9829239ca863c2370bdd42fe1f890bea18b39fc6cc813b1ce5430e2dc86c6a183030c74e507f8dfa0e5c83f50bf84660c5417050bd8dfa186438850bb85263d3285cc6950d1e3f2285bc6fd20fd2aa65548797150542d635e8754a0ef0ffc33e4a41a0ee1eac3d48a2e89972904265509d8f52427284dc0e90a7d401e1a990071049290684d8a40a16705746d74a8b87f62a2a858c6ff0e461df2857c7ab126142b603d81d302d142ae29c81d3214d42a619683870dd60d22853c07b02d9429647588d4947b1e743d58a3ca147425c12a482b918e20aa7f7c07d0abe0662545c32f1fdd290652087ad1515428642f88d991b6236284fc6e70ea942763c88a8a907b024441e496584420b020d5c1ab12c90d36196834ca1371e4c3ca8a2ea1130cbc84450998e461d4a84bc82b118e237284ac32d070e0d22849c3cd076a24b2848d091150e1e8451750918f3e1eb451e508f820606761f98196833306641b3819ca0e710048394ec187463b02846c6eb0ea9218637590788fb31f64430508b8b42171a401c8db100542261f783a4a0e701f40879072a10f1bf4370908306b21c42842c6fd0dca0e3438850838b4217ba42ec85d1083239c42048458e5e1e023edc7db108a0d4a840c85f1053236c41448af91d622ba83fc6df0e21231646388c4a0fb1afc1b8507b8e461b1a83cc7230ea941de51c87af150541d60898370a0e715940d05071865e1bfc39786c6934f269c0f781ed13f9269e4dd81f1134d0d1e196834686970cb41a5506d80f641b4837c293052a379a836c07b20d73cdc14d8dcc8f4f1e9c5525069915e23ac41242e78e461dfa172c2e506ca0b9a833c16303bd41963fe80c89797079412147fd90d61d6e45f87fc868b0cb41a247578eb61aac3ab4bc996122f241db8bcaa0c70cbc39483aaa0c31c0c08384a709b5417e37e86e115c5416e19783a4933b1bf482d49938dd21d624c6c993133a13bc4c64be18dfa2f822e7c7010476169c2f645c98b921ab42e74427896e12ec7114423884e0d5c211505d8e9a1f3429e905b872e1b8c38a50598f760fd43c0505782c2415603d8047010d414e20b841106e1414603d82b7090a012404448b7916e21a64698868a09f0d9420f504d8906011c0b38086a0970e4c38b504990ce238c443483d85a20d4c41e88db1091112e216844aa08f1bf4822c3970e2d132e5548a830f3628e2262c4c50d5e132a821c6ab0d7a130a820c2b1011140fe19981091fe140f611b85f095c70e5c38a4ae1820604042b4847b00612b765708add15c6138c573503b81d2131a5f2c3990e2d2f861cc871497bf2f7c5f284e517c12f7e27484ef17bd2b8656c8adb95c2139456d4ad989d213bc56c503980fa027a81bc23f0b4217b281ac6e10e1d40ce03e809d013e01cc038810f07fa0e547f8503191c220ba817c4290fba219421a84b5010604dc2a2502d870e1082815c7e1205322fc44b5027885216d401f8436a04b1b9c36347d58faa20da811c63708fd408609080eca03f00fc214843703f24076436881f914a207a80dc50f0d8d40661fe83709063238c4184ff79fee20c280bc631059209fa80ac6df0e25404e01f82490b6607da808c0210032403e13a8072a01b0e5413c500b87221092438c8e110e14026010801900e5401e4758844a00b0fc4175500384ce01ca800c82f11c21f727ffc26f00e53fce20087231fe51f9e47087e69ffb047c1b84ffb91c220127fcc8071fef238c3f44ff58fbe206e469881a9fe71bfc2af87b30f01037e06980df00613fc6380823706e13fbe39783a88ecf19c43cc87669fdb127c0514feb840208440184fe98722073c0944fe78dfe19dc7f2c23f0be52fae2fb860517d53f8e11b85ec9fc317dc2ce85b69fbf041c26d426184e609841b84cb38df21bec6594fdd80be113a7edc59d0bb1082e0fe820b00612b161ba837f1589) (q (ReplayFast.packedGroup 6 0x224e22c828b1126413489284891e363ec42028157230e45040b9913ba3663b7289bc6e70eb144ce1c3839101d944ae1c480eca24b413414584871e2e02ac6fb911502e644aa826d16309123ec439f8fbc912744740b98459051601f489284891e36461c8268ea51dba053c4495125a23a05cc145807d226e41348998ea11db2224e2439196906f142c3634805a2ae12242458fbe88b3121c8ad807d08b2475c4028153027a053c0ab91d91cea41348f5480588b220148eb8487080a02ac8ec911502e64772402c45923a6475c449848723da47ac145840500fa02ac8ec904d106e15cc4028695234a05cc88a48378a12121c2b68173106d224e8f691eb0a120a2c8eb8487222e05cc2af88370156476241bc73522da4664770445988b247942439125051611648a1918d02e606540c9917f0ae6464c2028837233e0bf48e2804122d60b74449483788ae46ac1d18133101a229441b82fd227546ae76d873f1dc1464e8f39192a2ff46340c9819502e6450c243912505161164176917f0e6a464c202919f05fa4714020916b05ba160c449c051080a0a2c22b85251132224c45288e310aa20541eb81c1022a01bc1d18ee11a121a4c1b882771dbd467e76d91ab2339464e22b91e91d7a0bec8af518da282450e145845905da0afc88e819502da0c3c18691e31641449622c91d109163edc7908fc902ae1014152873f231a45040b991b31dc5137613b837088b301f417684870a12162c892876f22fe159c3a5874508b204dc26e91270906021c00d847ea24f467c8c98dc088b3162c2438509224a1dbc2b3870305da45fc39a911f032606540b9828b23aa01f48a1848308b20bf48e28051008245ac04482dd05760dc4135806f07220e643e5445988b20bec202916f224e47be14091958faa20328a1c735061e47a417e80ab228636b2892d1d509163c847e49125027a3b8a892c48b223a3b8c0b982a500fa121c8c6904d224a4652426c35310c621328eac58b05da121c8e8911f051645fc0b98735225744ac8ea514d8f9245343e551ed8e761cfc7e551eb9f6a1a547dc51e9a3663af2403c8e3100d479e78f873f1e3147968f2814b02ae3af28f2cf19027a3b6a8f1cb03071e10728f0c6290c4e16842f951df8e161f328eec28b23ba1a548d98ee0a3bb3b948d6919ca3b71ea48d651d99c021a5470251d79e3e1a5479144dd8e0611a409b853f094e13748b391911a31475678b8ed9080a46ca8e9cfab0d2a3eba8e8cfab0d123eb28e7c42f08fd3b9e5188a430f2628ea22ac03d08ae115425e8527086a225e44b88bf10d536c67738e07029636c2773c14702be3b9a8b9c72d0f0120be8b9882ea39b0d5c17151cb81e605ba8e4c0511d7f010c0374daf8ee20b7c33f43a9865e0fe41d44da59b4a054c09e81571b5d369675f815f0296369275fcdc3028e3afa5f2c6fd17c90e9e19783a689bb129c26084dd06c61b1c8b3843108fd471e0a38e2ea38b450c68351c38e061372459c8db116547060af8fb4a37f129c36351bda36a09dc8ddc39100dd46e613591b7824a01ba8dac70d0f8d232e46586a6a3670e8c8cec457233946c622c8457074604cc40688a5106e45ac1628280a35f040c1fe8196a35b0e8c77251ab87463b6a8d4c021043d469e010821aa347468c09a4805891a398c03d8487222a05cc8268ee1100a3aa28d2cead100a3b928d1c00b0505468603d904ca2df0e8c75e513186b6066a402d131022e20148b781c0a33f054c09e8daca33b0f5c099919b9ff6213a8ccc13d0906121c2a181671d52465e8989125901a229441b912522d546562458ee322623aaa8b6c483090e1cd439c8543026e059c756916d1dc9464e0a38ebca32304f40a78e74a24f122c2438d1d1e42447c0b981931d7a449c74081432261461e2449186a31b122c8c6518f8156380a8c6d1851c05462e6c59189815638d28c3cdfd01563c6a8c2c0ab1e4145fe3b7917ea307160c2915181820643e28bfc7c90f8a0e4c20e819505be15b423c867e8ff3238c3fc517d86ce1072379c6f30d8d45ee11982e2a19f1c0c86751798f921f141c9841ca2ef033c3fdc8d30ff545d6402917391c221928b8c12906b20b8a896c48300f60594896516f91c2204a8b6d11522d605cc1629131101a229441b913aa2d7014481c512da25a444a878c50921e145a6028804100e5433638190cca2cf18fc31e86c6a2cb063c88351639f561cfc7d2516180fa02828afd13b074620d44058132a2bb44141b8870d0f99456e0c79116a2b308841a08370a2af3eb42478fa6a2ab37dc0538e5aa20f163c88351538ef615b28a8c045024e09ac03c514f8ede19fa8a6c6df0eb1452e39483a6a29310c436351339e2e053c0ab9132a28f15f40e05145872210728a1c3a322760f5c41788e1109d45062439114a27f15dc292513d871e107a89dc459224522d681888b4a27304941b851379e2e02ac6fb513580fa3b640a5814322673e948268ea0a263115c86a512f824201c2896c08b00920aea895cf17027a3b62429c8bf10a51f9642c87e4a24f1dbc284848302ce162c29f91270acd205e45f8816a253238c4495127897e1372892c459058a448e1d18280a24314242b6511f8a121dbc2c5856ca23b121c88b511b8dd21d4a88ac07b222944660ab8524a22f01f488ac0510139444e241807d2223) (ReplayFast.packedGroup 6 0x5c0785259a0764952130c18d031243dc13084150641495e458888b0b6d4956240865f239f1d3c3a38837239e1b1a929c3f710fd49463188822a49f050486a524d8c6e0acc331524b8faa1ffa924c49f2229491e24c9038a3d305cc8f4524580a2070c0c681892487239403752418e921b1a91fc481247b1d3432f523b8b6610da91cc4bd08694176159905ca46f1cd432f52358f9a1f2c3918784a4670fec3978784a18716fc86152318b4217b243ec5b7113a21f2917c7b10ea948b623184710cc548ae04e805906e148a60208088a44f21ac3ad80cea44b202c23052238b5a198a910c6370cc5487e2808134a0bb0114133831d225a0c8c16a8ffd20b9487627f85229ffb049c7fe521b89ae044a8f8c4ff23e1486621f9217086948562d99214a42f21c44325215886e174c43288710881484e3838ca8a4231704331520f8aa621de4518876a41b1ba43aa520b80920ac4042520984de01ba255c4ab0175481e466876f23ad48163b78566a40702c40a28130a4030dc48ffc109021a00c28fec4c70a8947ee04a8ff704fd47e60238084a3ef007c03851f583c609fa8f9c8650a02208a8f8c5750a4547b602b8030a1a720c431782c721a62122008c62f03c6004444251eb88c6021a8f4c2c5013547668ec827ea3cf208c8f1c8910a454776892806ea3b320e444251d788f219e28eac2c1064540ee0f3903aa3a7106c0ee51d184ea0c828e2c2cf04fd46ce25b8434a363079401851ab8a0204ca8d2c41b0641467e0ad8035010546662f48bcaa32f12f421c51938ede1f228c6c11f11c9048e0258122a30f3fec2808131001a208a8bfc50122cb02c409a51538ba611028a5c057223f011488f513b84ce0c8a88fc26700dd4426207913a9d7f048475f510785b640e287dc50511a5434e007827ea0bb44ec0375041892e112281dc5bb0bb616aa819c49f22c13f6e24c805d014536be2f0824295b318bc475c2c70501239e14383228bbf177c22548e584be09c41b848e38932017404e48e18902417246dc0512065234e01a90d28ecf0f8c3b348d1893e36ba467c04321f5233624d91069197127c8b248c78936454a45cc6f9117122fe144906e915b1bc481d48ab80f64102454c4f515b1229637c8fda8bb31be42ec4435885210d221cc429087110ce2148432886f10a421b47098dea1c223b2c6f70ec91d8637b87608ec71bdc3b1443d885610f2220c42b08810cfe192833e887f10ac21f487f865e452a431c49b223d20b6431882c8fe7218c3f9485991b621fa3fac8db0fe9004642c801090af216442b483990b220e2410c8591041203e42c880e9003216440047ed90b21fb2424c8e3109121ee454887a913b231c45647f1918e1fc2447c8e7119502d647380b4911b239c472488b91ce22aa283c8eb0a0d20ee475883a90ab229442a4889917e222a117c8d3045d1f4646987d09107234c444487591a621d2411c8e110451f3e47087ce9103238444e46a791a21a9a43fc8cd0d4d21f646786a68a0f2234283487b911e141a230c88108c1212e43f8460909321f4230484791061182411c87b08c10d4e42583528feb21241a947d7908e0d4a117c823045d02d63fa80b480231f5c00847d38fa600423e8c7d100211f3e3e78010a1eb01f40cc41bd8dfa06f2848c3eb2121431e38090c6a17b12bc87a42e78dfe0b9a843c3972179182e3059086a1071c0484150598dfe416281ac6fd2069412e37e904a95c71bf457150378e0240da81ec7012079113e216844e813701f404d4fed80fa3fb2051c07d01453f762168fdc8efb1bfc3be4ac587022b121d5c32f07551e1637f87848eff1bfc3bf44b3885e12ca045c07b0115023603d808c810b01ec04247158dfa1c52388c6fd0e211c3e37e870e8f071bfc3c140bb866602ea1a4c32d069117be38085ee9fcb1c047f245f38e0217ca2f5c7010bd53f8e3808fe28bdb1c042f645f18e0217c2226c42d0899112621684488b5710c42d541e9866207a204ec07d0139022603d8088810f01ec0434fdf8e063f7a26cc70309b1138638184e089b71c0c26d44df8e06137a04fc49f013d1ae635c910892fb0f844be505f8c32417a659c6f51965228e45f88a2a1a7050405890d3010545b62f4824282470dc4091834101d9458e24b847e906f143441b515f824e09c4037514182424724138825f21ee45040eb515d89a2118421f887d11c621ca8adc46308de14fa8abc2d306e1450e16d867ca28343dc03e840f062a0dc402c809aa23b048488e513b882a449289ac04b043d44960299124a25b103c16c8320a24b01541b8511da09a03ba888c07b09064442834c49b0a1216342b4504d803e01ba449d069049d116603d848302ca0104043407984ea01de03b801300f109b639f85248143116405091d309123ef434a8fc0814311641458893014209b4244911d02e63b6482691350746357c17d919ca09b116444980a104da122488e8ed9090e05cc1458df7028e46c2136c28b05da44740b98edd04da44b47d8814b22760bec6afc45722bd09b676e828b1bfa051c187913a844b09b41b8421d844a006410e40a19126116440284870e6a41342c8809f1abe12247d58d4d1a9e1a4c0508fa89abf027c6ae8d5f1f7a1a4c7dd80a1814206340c4915c813f01f402d82dd013d028603e80a1013a0b7416f805922b9))) (q (ReplayFast.packedGroup 6 0x16d473540e79caa16c472940d781ce035c0184d8f89b622a21e6c3c7079a0eec6194bfb8532363a58ecbfb17ba2c741d68b2097bb2fec1d883b717e92f6e9cd8bdd0bfa2f6a8efc2b32695434660786031825302e0588035026a43440414bfb963e2fcc1e18bfa98031d2c8ef4bf9a772302c5fc83ad18014ee69dc8bfb07722fd29dcc3b3078a2fca64bc0e9192d4ede082810100614ed666980a719cd4ece9d78d3a9d6712ec75941fb84920cec0fd53b191ee020a9d7cccf275b029c67253ab9036202280ec437203a07ea9d4c5b9106d32760858030993717942274c978de20d2a56bce011ee6029c7314ad5821200c2569cad3192e2b542748ad6992f13b42758c9c95a7325c56984f519354e9e027848d012931a61e883b718d14e960538e4ea7473e240c28e4ea74300f421a4b4d969a2d6c1dc8b8ca73f11e4233865ea5df1b44977539d91b2230a9cdc6090bfe328a657c7010dfe19e2653c04b01d92b76308871491532b744548ca709d6139c6544ca7994e13c465748a989e622a42768ca4a73318348415313809603c4077832d26252f665ec86050c1232825eccbdd0c062f629cbc1730ad1151e02784408a8315042338546821b04340818070a01b01c4039823320194e568148528a72701049714881910221929c8c191031623929c7c4d1271b013c21f538ba0524e0a9c4d17f019e4e1e1dc8526a70b1cfc29352038a02480a9c1c4b923e14e0644b852690af215c44d537f901e226a9bec7dd01054dee25b9379886a4dde44b8522a6eb0484021840f082a49b489280b724854dce2429054a6e3114c03b536f8c5e0a0a9b6c50525e547ae02091eb22d54dae2809330a5c712149715369893e45aa9b3c051220d4d9635587128cd3187457146618cc211a433453638e4641662ad9058a6c300c4880823906e14206840840ca0331afc359823f20311c96392872708fd4d7e1f58762a6bb0b7c0c69160a6b70b2414045df88a2015c2ef53598906059429f53578f961f2436f8ae2a6ab0fbc1d3535383a61082923c05d248d4d4638d8762a69f1bac552534da69a2f745ed85f917b14d369a686070c02327a9a6cca30bf632829a5c6370cc94d263918780a27f13fc89f53478a12126c23f534588021e12455c04911554cfe31b865e908720ac42145b7849e4cfc2db534387f221fa9a0c4790cc54cfe4458826a67b11e429f533b8c9210da99cc58b24094cde023816701194cd62669204a6670594947520589364812998c46120521482997c6fd0c4149be33486630e4a49ba996c26926570acc1915329887e4b7427580c8a64f12740c7809ca64b47c427f92dea6471d342c88543264311e432f531f858a458298ec41b0645004605885010021208641088ba816b02d43eb531b8e9a14f20fbc7e30fba207c43884410bfe17dc0fb531983c607da424c50110914c5e2c585428bc7178c1b853158c6e19fa980c6ef26014c4e05b8370a6234b5c188810323914c3e9128134a56b0b1495a52ed807e4bb2979c62f110a203c41c92f2a61b40740fb530ba306225c21a5309a2ae4c1e0c9809ca60b007c07952f3a5e604c2981c49d0139487601f85b50871478e90e800323c54c0610a8346a5ff18bc42452fda22a0ff48b552fb893a065488a52f98c5e09fa97bc16b010d4bd61378220a43b487421a48db8932015c46d52f3801609fa978c4bd2472487644b921ca5df0dec38452eda476407480952eb905e10da974c0b1259300f496452e78a8614fc37487250d8d4ab605892ac8e5f1cbc1fd877ea5cb100c1905239807a48e2971c2b501114b8616791faa5bf40a42305181a30201c296ec4e3087d4b6e43a8808a30712dc8c152d780a2455c47292d6a5b30dc496bc12523914b5608784dea093134427bc435209213da26ec26309b9478e28092ad0af23fec8f152d38a0a4b462478822a577014495d92be91b7112446d844aa59f04ec28281770aa6227c450880710ea04c4002843ea2af02748ab9038a59b114c95c52cb87160d22964c4bb25321ff421a52c78b5e4b1693980829003200444d52c385ba0b7c1b852c1897e49c295fc051223d4af60c9819506e14aee04e9039024a04748abc3fd22ad4ae6022805120054ade25791c2a43b15e490e52b582e6028a959c4d309654ac61038030a55f0d5c0cd52ad82ee141409852ab8c6209fa954c49f0139454e2459152912708ac44988b8a54f049489252a580420882951c7db104a0952948c42d25214a6625d9298a5430114038529f823a0dc294ec06106e14a6e05880c8a533045c064529789021d3c26085448bbf125c2ef52958082021a949c485056e012404652918c6e458a947c485056a022a946c7fb10114a2e1498082a5131d34480525b8dca496a469c18511a548260229208a50f134493b528589a2174c64c528380e64a060109268a4ff03b437880eea4fb063c24e9116a4f7127c04f90f7222d49e62c88542a20f127c88352778916174c21e52758cb20c8a939c8f7086d49c631d926f8c721b1a936c0ed01de1bc41a3526b8162050486c52698436087c2e28348819b0cd4066526790ea2252932c4d1087d498e14991c58c62078c8e25261906e1b1c31d847ea4b301f424f86370b82496292fc5ad086d4976424889ea42b122c90a525b871a1c4a89ad135069103de19a80f181ee) (q (ReplayFast.packedGroup 6 0x277c03d9089142e0e0c18b82be849b01f41268a33217e42244ef8a17288a0e0e13d89ba849b511412689ba860703840b4424d87920ebc54b9063142d069e1e38303034e28cc426897312fa259418181a714660e0c54b81ad132e0df4184807b058207ac1d98a17151650fc54d89df0f1e08a4206885f105209321c1d063142e511c9a7838292cb0f1c547484d80f60f1c1818027002a069c519884d12c92a3e03d8303004e00544b2484da1ca0e9450b9447020604a40708383876225120d3c99700f6009c00a807d151e07ac1109089057e285c1768313064e277c11483e5034e25cc0d883f3032e29c407c81030df624341c190071099069e8448a170122325c0d381af034a390c4864c9780fa269e1d18e268607265c013801500fa087ca238303134e423c4b949a7937601ec03e89a7192e36ec6c381751b4d269e4dd89a7052646bc0d781a51c8729f44a280e121590c0e4dd8303002a009c10f906d288e28cc18c8e43202a25cc0d68293235f01ec14a8dc6a02b01f48d74e4393760054013821f28e2325e03e8bfb014a0a6c7214bfb85363c021e3c07b17f60afc1e38a7d004e005400e8c9704ce447c110812702420d243789474992f2a3c5fdc3c714fa5184a3789bb17f628cc80a9447024e0484a398c97069651d652f86e509de2a4aa39d4731375405653e8a3304ea4054a39c3c113f951c603d8dd3052a3802a37c027002a5196133821ea8c326ec1818027002a41b4111821f04de4056a328a4697f701ec03e901517f626eca30829915ad51864dd83c714fa106c8448a17077a46b454b87a912022a4a5fdc015003a2fec4b981c928dd2fee00a801d00fa5184189831713be01bc8448091039e285c717812b12890f1e00a801d078e2fec0ea946fa8de01baa36c5390ead2fee5fd946d078d51be03d82bf04ce0b02a36ca33288a27f41d6946b942e418c1e28a96a8d319c43cc872126bd2fee1e38015003a5184190806f146607444a2943f0762285a547c07b05810f1e013801513760c0c1e3821f288e41b40ea8322878f26ec03d807d078e25cc54781d3217e2fec4a24a8f93760c0ca348a8f063d51a603d807d15ae0a6ca344a8f946626ec18181a300fa08cca378a9b28e22a3ca3682eb0cd651ac1ba838106fe27f4549890d0c261b945f0547188fa11cc03e85d10cf20baca36c3f728d951be4dd8a33151651b61d78a16878f26ec0e681c7078e28caa35c3e30f32103442d90e10ec61c6439083a7142d51a603d8de0a8cf0ffc3c143c7878e25123b2c71b0ec92fee4ef808101222feaa32d46515261b94571546589ea01b448650ef85fa0c3c18690eea8c70fdc33f546180f60afaa2fc027002a517692d904704410c0e1798303060243be4ef8a3321de265aa2dc6df20f1004601d8010a8b35164504495b830a256aa2cc9ed078a288209ad0311ff60a0413e845f001604d2a2bc8f10fb21032446c88d11ad4e469c8806e9feb3fd40fc509d80fa066423d847303621f043da85669553427455454558e42153c3b2544f8dca513a9f5c7f527d5514e1f984208357068c87a81aaa1030df4840824ea8a30e341a4544f871a1c52a26c38d0dca0d1aa25c8530fc1512623e846b05661992857d0af1295511e00a801d00dd511623e846b00f60e2410482c1068e1bbc375865ea8871bc40759094950f113c2294a598a3a2a1c28f8a58a88320a4127543f87ee416aa1cc07b02d20744a1c543d83a214f2a1cd43902dd50ee0f1901ea873038423d846b07160d249a786f10a7929a637583488a3b50e428d851d14d150e649c8519129d50de434884aa86b10b421793c2a8670e4c3dc90eca863118c04e542f87fa01c4039810d230204941198370a85b01cc08684dca8571b8c5f054298ee606442b64ff9830a43647fc93a6a84f14041d193f9232a4d6aa12c36b05c5508e1ca8370a84341145f2806ea83f078c80b541d80ba00c2a0dc6c722ce10c49a3468388ee1a0a22ec40708b94d6e318935aa8330e2c1a2541783d200c2a0ac05700e5454e0279152a82701448f581c30135504609781a907a9503e23b8030a81b0a5c6f9540ba4fe130c07751a9802646a2a04c0570895501e2d085eaa80b32a40e88b7ca8071f54931540188c602229ffc05104e2097c87b809a88bb1cec1eb445b88b6003422e93f907464ff640693fb8faa0a0a9fcc3a3029604d29fbc38906894fd612d81e504354fce05b811d01e54fc62e285bd0d8d4fbe0e388e2a683119c9a053ed86f60cfa426c38304990f9e19383e710994fae4768764a7d3170424282b724414f9e317829907461184423880b0faa04d4005936ea7cb140409f8130a7c7055c2bc84ff04d94c7e7fd9031026609f40b9931ea7c300e421a5397899a4e5a22bc13f08ae12dc9efd183112222547fd88690262000c21a53dd886a225c29053db87e20b8a9ecc10f09b54f5e2e08660a7ab063c47153d3912a4f464348432a79f0994191531b8a12162c98d529d80be4a729e6c8c70be54f2e015801901e54f261fa93c4a78f210c19f5163885a458a9e2c39108414f0e08391c2a783222c46b53bf83de07c41ec53bd80264a929ddd03104f94ee602580f3005608829cdd2a500dd4c16021930500dd4e36246938c9cab14cc37487509c83157c200878281cf039c71d8e410b5e390a073c0e70b66) (ReplayFast.packedGroup 6 0xdc2a77c2df1fb552de24c94b6a9db0a8431794eca1ab04e486a54ed8faa207c98c82f723e953a628094e89b931a246e448218c5e4c64410864ea9d7002c06754e9827e148aa73c0a129b9539616f81951fd94f8e523889127c5089612e82248bc317845e554e38682086aa70c28b027a0e8c9ad91952919537e2b7864e8aa705dc2828552a44b14149128a7ca9bb04f49f34fef91c63fbc92354db80a2010488a942f22d5536625d8e8aa9af12ec75554d582a6534e0ac8e80a9a301f402880452201458616b916125630fcc18f421984324ac2a67c21d21520c8aa66c26506820872a65cefb0b663c72a64cea70b663a2aa63c15302be3c62a60c03902925304a62d02b01054c1e02c9306a9873d1c0a88f48a98314040a48524a97f3b242d98edea97b3d3c2d98fc4a9773d1c9558fb6a973119c23c8664a96f1c04381805d089d3bb60a3815f1dd952d60af81591d054dde9bb9238a967129c26154b182b252be25d94ad810623dc21a540b8072051c1d1940b010552ae16b818d013552a60358076a94f48e48ba9202a7ab491c16b82d327aa126402e806b08a2112c22480770e023f7c3628ffca94b1054139832299ef12dc25d8cf6a94704848e454a1a47223dc8cf549f8b6652760f18a32a93701ac92382d705a6238c24c842d00a201f4021945f2392440409292d728de2b56380844e80d7491c16b88e309324d9c028827504e22b54035844b08921ae40878ff095ab09c413a924705ae0b4c4718499085a4d9c028807d2202236ca37844f0e02173c56a549980a2010ca4bc45300e53cae77e8f2b2557078c955526189024982a23c463288d52567e28edf0c624b4aa49c2931d1552462828822a5a313fc31892d0a91f140427f8edca61312740289308a91b14140bb8132a01f0144021900ea91704240818ca6a913209441d82d0a90f16b432f548582be020aa25c08328960f52a41c26b00dd52063f09029153551fe028906ca8fb1c1c27d547b893a063c8b05479803600bc10d547788c611c4333547587de21faa39c6ef068d51c635586bb0b9548ae87b922aa8df1c0c0878370a65f1c04997546ba78a0c8a56ac05100fa23940358ad4a8cb1b9c2e554618dfa22a29d0c4bb2741517e08e91c8a8af040c8ab5427820604a28d7c10b235d28ce01f8a3283f700ec0fd52cf89124b3a869c28f21a52f761459426879b0f345ee48d38a0a234a605c14118154c8e2409322a42b00fc90a5299807a4a62903c49b240d4ba609c92e8a55b0acc95653f98a024fe252cc13714b150a681a945ea71f163ca14424d8f3a093222dc00f08b54d4e246938ea4770e1c9a9521b807e48ea02fc05f24354846159921095b30a3c56c5197807a465a340c3f30d0122962fb88a4a7e7010c9f953f5808a4fd22a3c48d0a8d4fb636893ec9937125c64d4add8dc62b729aec49f26b945fe0a2917e917317ec45c533789064cdaa2ac7bd0379433608390cca07718f481d50bd8e0642f2843c6e1210d511e2388664a87318c41415135a26a0872a05c7e30c624fea956c48104ea01142e0821d249a087c0f281e70cc21d34987802125594c3e22885f324b61882956d2ad00e94c36081819ea5e312ec06752ad837a18a294dc3f105d149963578712a3e313fc2a951b1852647628d7c10709aa502a8c6c4b727c1452637785c6a0ef41dc33c512f808a519287ac5bf0d8d43be2d0860f1fc5437e2c6853ea15b00e421b50aba2ee1f7a853c137252905460a892f0a14b4294038918d00e5429602a80531ffa239403b508f8afa13442448552a0e7493c25d880910d24f82836c043225d40560b982c50129401e090911ea00701148014fff897648727f7c3fd05c5390e0228ffe9c4f0e643894dbb831a137264bc04322392fee09091c904d649ea570c81b10652a6e25b91f0952f0354018452d8a5a11fa27cc4cd09f12a4e27f8524951f10bc8a44a7d82724ab2538c1392535297e371870e948f10ac27f8489104528ce98684368d0307249e2467b8d0211c433d4a17874618c498749fd885a01848d849df891249924ddc07b1b4903a637880e92595265e0709438914b08b433788a492df11ec239896f039215b24bec6cd0c0e25ce1c2870892cb0ff417549458cd61d8a486c3e928a91d9e23e847300fa437c17243838dc619a2126c6cb0c121c220d3c1a708fa11ac32f824d20c6285c87790ea849b069c23e846b049a0e0c3338015004e087c4dd9063142e1d9c519884d076a27f23b3d063142e0ebc4dd4383834e11f4235865f034e0acc8318a17070628cc1e38a93109a27f41db894521561d9c3a6841b214d21361c386f68ecf476c53e46f78dd60d1a1e3c7bf072624021c1c1a70566418c50b83ad13fa1baca268a93075a0ec44fe8945069a4d3c075890d09e6297a126c1a708fa11ac33181a708fa11ac18b8a330cbe511483189fd075a285a0d3c1a7070628cc426897d05da25941e381a7049a27f41c18a3306ea291c1888a7113be25cc1ef90f5132e152454d86f70f32515c3b34a4780f6009c00a8223148e36ea538c31113be024464b946a948f009c00a89bb04462fea4bec3c721de42924b2c1eb00f625944be499780fa43d483984011fde29c40cb8a7d15c213ac486497d858226ea4b2c293078e069c1c18a33235e21360dc890d00da291a1c1c07d217e)))) (q (q (ReplayFast.packedGroup 6 0x549625d8ea0aa4318b4245882294e312ec538551ba5a22192a8bcffb27f1544e1fa8782aa1f0b1433d541b8e8a1d2ca0d533589fa4cd2a85c4d12aa554063178a46a9cf1334aa95395a72a21aa398c7310755536e0bb85050aa9530e2f4844ea91b04f4a0bc3a329194ee695986c6a6db079c2d55317896a4ee292bc509262d45c643687d523e91dd63ba8732a2d3167492b85d882a305446698d671a7a45a4a7e8d2aa2d345a40208d3d1ace0d741b7805100fa127c3498d6304de48240948caf265e11dc23492950112081406f516986da0da41b7805105c645ac04d849d0335357e3ac87c682a310a40a88de11ee6357c7ba862d22d23ccc813886522e2479e7b791e3891e46e6a488ecca2e3409c43687d5093a53cc8b551699abe3dd43168f09085245c47b7848f23723dc413791690afa11447b484d124ba3b328dccd5f237145c66af8f75008234ec784805108521274a8b94db1d9a01bc8dc8f7108a245c47b491a1091653d47b651b98d0a3dd26afd369058a357ca818f329abf4da49248173058a127c784805123723dbca9e81031d9a357c9048f6d1ee216bca924d5f8a0a10a409f82991abe53728dcc49f25fa027c9248d3b2372064e76692e91d1d05468f3954b02a2064c8dbc68929fa3d3a0c9d1b702a210a49b68193239b1a247904193a84a09bc8b4845103262014a908463252a04dc8f14193a84a0144904826f239a04a403e92fb05c654bc11c841d0326101406f830d13114db68b5849d23d6121c09b81510852478e34491bd9dc63efc28293e6a36f05445e4512386d6543a652c42d08a52f2634986891f89064e82d841d080a0c345e44151a6d20b140c981510bbe448c6528f1b1e2e3a04317828f007a12ec21a886d10ca1f54438950b04fd448e24f92fd013e4924028807d2342448c8db8465033601041ad81092a92505a8dbc0412a31448e028953d023a4822652c1510bbe064c9b482c52492127c02080512246546ca958595098a46dc26f91bd1d4a3a84751857d09a212dc65251bda7425404a6151b78206043c037861d1151448e0289537241105460a886931e3905469b482c50326492424f815122465484a94945ea2474684aaf849f25fa027c924804100a201f4a9e82ff0212544c9f9948b096a04dc3498fbb1f66478c76f4151a6d605cc214828f0d263eec0a88fb309064a5476f81371abe4db20c9d369058a46dc68c8ebd0c5e0a3c3498f1d03263a0401e84bb086a21b43ea9122a36f127c97e809f2492010421491bd2a72539c0c994fd1a51064e9248193093e4bf404f804100a20dc4a9991b6a9cf177c8d0849f25fa027c92491b91a0e355c28094e6aa73064c028955f23720dc4092806f048a545614786931e96078caa151bda37a177c9b592e929f71a4c76f536b8d263a9a8ded369058a54548de936b2a063a2a9b5c03d09764ba421a94fb1d9146f6924819302e64da4162804100a210a4904812907320e44ab08e750c5e1a54756876f237a54e43e587351d4615cc25b845726d5558601e84bb086a21b4435862f051e1f543ad827f0016053c94c552b8082014403e94db0d621b0c880952b1a51545624f95152abf1a4c6b0554ba3ce552caaed4fd1ba5541e0929506aa97479caa5955b8d12380aaacc1e50441552e8f3954b2aaf177caaac6931bfd552e6e091e7085237dcaa58dfd091215f4268862f1b5a4976282925d0aa5554e08b84f6aa974da416e82df093e333c6e080511b5a4ba46cd91b90139547e000951ea7cb000c7fd93e4a3cf380478f955523ce359402088db08a23f0c24c92fd11c63c7caa5868d1f91552e0208d6500a201f4aa9806f2a2e54347de81091dc2544c974954b1d51479e78f91e72aab3d3401f8ee125d23aa48d08fb52a9b12dc280813f2615479e7d580411e3e0144aa295531f92122c8f3954d1f79479e7e48f1f085245c477091a11f6a160c25b8501027e18c48f355539aca127c924809f25fa040c1b881251d5255469748ee0aa9f3f243468fc2aa9b5384770554ba3424fcca458fb5096a04dc8f155498d821ab42619547868e4fcaa12c36728495516038920908a5550e2da8a32aa830fcc20e4eff8b6a16bc77f553f8a0a285aa9ec49f2a4154ee25b8a60aa731dbc2c587caa39b0d648e652afa55e04a2a9bd2fd2a6b040c0cd51efa3de04ba8b8c49d22d64c1c97d9170aa67127497d930709b954c684b8708aa5f049402080e101aa4a542329360aa5b0cb41988220aa5717342da8a48aa5345aca90823306b609e2a93c50529b95496028804100de120c044820d04d601f497e91152a421074084820b121e06e451a552384124fdaa90d2fd03364452a8fc87113bd54763fd80c689ef00f425d84f6aa370104241951985760222853c483214d545e24e92fb260e5432a8ac45329b5544e0ff82090062119404455118086047405b80eeaa1f0d940cd550d84d6096c1b854f3858a53fa99dc00700024cec13f4bc5857e087a17fd1b929e50bc617f82f11789542e00389deaa13040c1b855078682329aa82c11d016e044aa81d0272a0321b43ea94ff8c5e0a548fa54fda04e00fca7dc5b529f353b443653df896e140409f93dea9ef14040a593e6a9eb1404a6e54f3a8be066a2f1c451119e178c22551b9808a01440c991b8a9c7011413594e2a9e300ac10d51b9a372) (q (ReplayFast.packedGroup 6 0x4b1e7479273807252c25e2c0a1053646dc69e8d3b2a6e3c2402280a100722f1446d84511d9a3dc409d92c6978b46dc69e8d3b2a6e3c24022805101423da4aa28bc51ede15f426892cf1d992f1608e8125236e34f469d95371e12011402880a1007201fc24e809d032a0dc4a868ecd03ca04ec5e280830b5a49ca80bc007202d49ee0a38082a39b1634acb51b7a39a02848db927b1f86564caa7527b814247348db95151ace359493e95471f92127c93d911704ee05cca519594aa8f02848db91cd2a2a3d3414f927d1f7a123c7a684291dc21414ab444a7aa0a136435784a72a8d545693e8fbd1ace359401c95492b3e54dc08a811f1f923aa487b848f09764e847d5886510d61344438875b087e00140ac80c8a5a70504969937ca6d73a9c76f90fb1f7546de8e68051014255cc8db849f20720b149b582a7007210dc436886f0faa1f94041951502b25582a8ad573014200e421b886d0faa473402891b7093e40e4162911726d64d74a5182452b4e177ca8a55a7a9460144836818908a653fcaae51b7a36e4dae153805100720114aa48121023e10dcad3886f013e4d743f2808326d605046838d092b3d569e1538039086e21bc3f286890106056475555738b6a028415391cd24fa55ccabf8d291a563d24ad3849f24f6445c13b817329463b2487d8e8aab4f16d4ad355ab82b2020aad3c6891e9d55ce2d780a1054e47340288039008a5524090811f2b4e027c9ae936b274221bc3f2808302823b7c6838d092ae54dae678936aa1ef0144a9e804524fa10b4a5b94d121ed569e2d785ad01420a9c01c95ab27c221bc3f28083239a552409080a102b23a9cad38eaaab574734aa481210b5e16b405082a70976535c75395a784de4734aa48121008a028403f82bf043e0784ac6d40b1ce9473605091cd2b1a02acad355a99e96177c7a155a79e3e3bec01c94f9204d56368e680a1015650de78f85b51df54736050958d286e02ac8e6558d80a2028401c849f286e0a9cac680ab1a3234743498f1d04de10dc437809f013a40e43f282df01060bfca6a558d814250dc153849f008a014403f85ad0b5e563468c8d1d1e3a09bcad28bc503ca027481c82df05fd569601c8e812742568e43787e529aa020a8b3c4790966459a549c579152556861d18134a2431634890559f80a254f493d559d828e3b32acdc49f29e640e2acccea525a639d29c2c4bd09fe4e12acbc1630a8152462449490ab2b3ef47548f4d1dc20a7c87d55939ace3594028927b2a7a0a347a6959183c64bb2ac7c0511c85561e7a795871d91563605580a0ab0b10c40f38030ab070cb4079557f8b6a16bc7a55561a9fe3a2aaaecd291a561372a1bc0a101563c7a928c6e70b99444e474876297f70e1c1b844558b6628ca0c6c1e503ce17ca0a8d247047e3fba050c0a102a23b8476686891dc505460508151031a3b84766845529fa3b2222ac04908aa444c76d84ff24fa3b720c6cdad0143557402081512aba063447180a1222610a49288bfb1eda3dd47b484b70a02052c39f95211122149a5fdd25102a255740c688e30142444c21494370a02052c5fd54378d123eda928d55d249206360508151031e49440c691b72ac106369288151031e0284aae9113031a3db47998f6f2b1e409a0c6c17302a2557488980a124a20634a1b94a7013e062402882bb010a02240b0910326d733d4ab9936aa86f53f47a3525182a2557492881512aba06240c781730142444c21495830a02529c0a5958520ae50dc02e94b71fde440c1ac90f6a4a3027c24f818d02e6444c02895492a7a04840e18087220648ac6ad94a719e902860a8955d1ee656348898fb52b020b144718429014249247e492511d520584abf8287010956368898fb5096e05cc0c794a71f7a3aa4ac68f4d007e10d4ac7c86b2052052c54d558d9ace3594a9b55878c5a4b4aaaecde11c02556c6f08e012aba127cac39116ab1702e426155898b1a142446355879c0205440c6818f1bfa14146fe84290c5e561c026805d1bee12248ae558799a6333c24f809f2a7a48aaa1bcbfb1eea3da424593e697f702849f34455a2263b6c6838d090c5e1cfc22a8bfb1ce91156214923902ba1154a1b556188523dbc7998f75091e5582ac2ce8f0d123aaaac1c4291eda3ec47db85050c5a123c42388850faa203cab58ea302c20214143935b87464d6aab5c0b1028604c2a8ec0b102860cec098956b10120454a8e52518a0210a491c925110c95606028809aaaff14045ee86312af7002c8ec537f8cee1882901d57b26fe480aab0c5050c5a5582abec17311c555ee28084bd028a148aabcc34101e155de1629502aaeb078c2d98291146555ce7fe84dd00dd55c6229906caadf1c0c37f856aaadb0824078556b828602c40ec81df02e6100c098880d101221543fd83d9019e1cd425a8540aad30b2431881e323b1559e2d982892939559626e8ffd00ed558e8548220aac350dc81345258e7e052c29242e78f6a0b9aaafc0e906921bac2a055538d7a1e1287bc07d085a126492388e3031a43dc9b0823f2a9742f4227554980a254f4022954500de10b424c94b711c6096ca68818d245554f60228127290554e61f8841e99b7336c66c90f6aa6f011402894a30242096c135954521ee238aa99c437116f22dc327552f8e7e1482a95c0b7006154a605881430191) (ReplayFast.packedGroup 6 0x48240e491d0a2e3106c8e84d5f84ea344c320807f19e9344e13a809300a252ac9b3927d0c820b4c8b8958f2412344c20d91d5246a16446af81cb1ffa445c23694d09abf1aa435986ff1abd475602286fd0c2e54b47fe4d13812645c4028920909ee0b4c14d82c5295600e4aa78d131ade3ff28b8c4f705360b1413a864100fe45c420d91d4a2e318bc7a89171204d3d76a7f8f5cab8f057cae355d9a46a4d5c57186ab0f093d66aec8f58abc3144c23f55c1807256f420d957f086e21b434295c0abbf553c684537da5a2057c9be55ddaa9e341aaedc39923c1576681394a9905e4aaa35cc05129564d9c24c94b7248e52a422582d30d723ff227bc4f701264d9cadc55d78a0a051c9f35549a5725524229811f21ed57562da953289ef024c9b384f704d20a6c01c86870e72570c77155d3a3a2072404d44f781264d9c14d8093007249f49ea827529461a1c7a785b5204e219443788710fca020c7df8fad1d5613444ef857b09ee001c05f901eab27564c7a755d18b6a16bc7ac48f7a33e23dc8cb4f578b6a16bc7ab55cf8922208aae4c86b0eb60342adec6850d0e3f1a312c5cd0c49118637792ca855b11848148526824709a402294148127024c01c812305360ab42d7843710de1f94ae48082855b0a6c09182ad2b2b49cc75351f3a3e648e2982d29d09ae113a972c11501a1048eade82ad012600e414d81230b5e10dc43787e50106565434881239f8e1ce401c95cf024604dc04187df10d210d425a812104ce401c982832d068244b489292e51a21048eae7812104ce401c00f805500a6329c196912d1ac6048aae7cfc70d0e3f12ae2d109223d56f615680930072571414d957f086e21bc3f280832b7a57260ac86911d5956f601c829b2afe10dc43787e52b7a020a757c15f1d5d571604982ad00720a6cabf843710de1f940419595055a00e414d957f086e21bc3f280832b8a1a4409b8d631ac24dd2ae2c691055a00e414d957f086e21b4ae0c7d5103e53cc7a555b98d0e1a447e2504d8242010c0ef8415062e4134936511d80865742156c29b05593ac60ac815f1d610ab688e82ad0126190403f95c52b725702ae2d2731d59447615680930c8201fc13a911d2b725712ad8c435204e536288ec739007249cc74585b52b610ab613480932b8a57241348039223a0ab42078321058a553c772511dab9e011401c8163223a12d421a886f0fca020c0a386871dc5573e01c95cf10de1f9404181590d0e3aaaae7c039086a1a1ca6b55c984d200e4022912d2b9221bc3f28083026e05640a38e75024201bc00f8ca7065a0d0468491dcab93572413480390e720114ae28435274212d4ae795d182c64472ae7c26900725736ae592e51ce9572e0a38e74ab9309a489682ad80720ab443787e5010656560a38ee4855b09a40228039086e4e842d6932f1ada3ab409095950559571601c95c10e72566cae255c7828e3b6aae2c0391db6570e0a392e4ab8300e4acd8fb8ab7f048403c52e581061f8c42a954f07460b1497283d6a96300e4a588e20ab77058c076926d06ae0e1c0ef81d70b1a0682adcc043024209d4037801f02c649b416094a4ab6721bc3f295bb010550ae39c953299eb0b0418e4c018dfa1bfc3e548e7a2023ff22b7d59700ed024e47395b32b720a6c01c84292afe10dc67a858f0b22300443687d50c5e15bc049849129fe3d22600c039086e21b43ea881f18023d1a67ac0392afe10dc43787e5010604dc20d952503be076c0908cf52b7e52840a48e7499eb00e4abf843710de1f9404181370c8201fca15874b17c205643e58cf119ea100447291d4ab7f00e421b886f0fca020c09b81df02423a8c0a08edaab7b056475355b9853600e432095b311ce039c21b886f0fca106c04195b90b2256ee0af8e5cab7304dc0ef81212b6f056471055b391ce106c01c826722760c8414382c52b66106c89d826706420b1414380392a9e3b7aad9c5af086e21b443787d50fca020c3178281077e54caacbc05708a55496a9281dea3330b548cc54858072521421b542ba8561502a92c10303b550aea1587cca3a7106cabb91d091cf239c20d82750c8201fc8ea456f90da2194437856f10461f94327851701054696a01886c980318bc8fa9319058a09148d248e784d2106c47395b32b2e106c8e882c504d20114a0a859120ce300401c954f23a6020c97cc1591ce9474e02280390fc61f743ef87d50fce21a497c8435086e0784a9285ad04424e9c965817323a556d643f8a8b0f9156ce134841b11ce106c8e882c52b5a00e4aa78edaa82b1144a0a559784d2106c4739596ab6318bca995597ab2e1644134841b00720c8416294b120ce553c70c50678242419aad7cffd23b9565e134841b11ce106cacb95ad8072566aad3c435290b21bc3f29484ab2f00e48e882c52b2d566e0af91b381061f7c43491b2ab2f553c718559586824772ac9c5b5204e21b440f87d529e753cc1908245263155ce16c87710cf5558601c8e2f2a9f0e8c0a3813526f9551e11e9360a62f017422451e7807214f42a184b5026e52b28dbc4b71d0502868db80a11ee52f16471818921ed0ab601c843727c216b498b40a1978a46dc7998051014210a4813886d10ca1f54acd8f750c5a0ab4784927d23cd0ab679982ad2a8b00e4a9bd02710de1f940a98082978b46dc0508bc50536))) (q (ReplayFast.packedGroup 6 0x57a680a95c3a46e3882ad1c00513bd566e9b0823d06e1533e13485c1299e4f5a99fc3592b854c860528f1ea4f7405491b84a31d5148de14b9272a02b48dc80a904d00720a5cad19237202a49ec2d6843710da207ca9b824504ce4c647a5527ba09a49ec01c959b1f6549ee01c9321096a10d443787e524f63b7a990c1630902048488e80f104ce09c41a386f726424a5a826c0a51e39405691b82970072405499f85ad086e21bc3f28083028e413299fd33f014a579ead68f18aa4309d40219414a67f09d49978275008604840378039209a553c16291d1221256b46ab504dab5a3b6a80ad2372b460a5c01c807f209a16b42dc85bf086e219443787e70fca020c09b9127255a09d40218121223a01bc25f801f003a008c02680ed24da0cb41ae841524c247440eb848720294136ad1904d090209d491b82970072029475e95212a9e0b3c39a933f1e414886330866324420c8c18e8639078e3f9431055c386ae0baaad9c6df0ea9548601c9520a46f568c14b92371cc14cee021951101ea0ccc1b85237a46e00e499d8435096e397299dc0392b6548de13a92ad00724cec91b85ad086e21bc3f2808302a638d291bc481007238bcaf395c3246e3992addc36d05d54cee956827500860484037801f00a656ea826c1630086048413a806f003e03b4196911d097e130424092ad265e4cec938904d0a66197aaf3ce3d1c5e57960f1940aa1bf14240b190deabc700e4a62c15f298a571639d913ea46f18dc91b55c188f21512ad1c2972b2e128cad18fc2ab7b0484ae29374ab4b0fbc19055a384ea010c25180392b8256f405295a3086a219443894151aca359c78f8fab0242401c0b1935322125692ae0c4a30072570421a886f0fca3ed404181491dc1570625184b71f6956f613a8043094600e405295a3086a219443894151aca359c78f8fab0242058c9a993752b4b077c2c68fbcab4709d425a911d09463c7aacbc4a31cc5561e16291f4aac31cec2945545995e3ada224c451089154de090804300ee565c037550f823a4772a0bc2931e014cee037910906454a9e3a186c6a3d31adc26144a38946024c01c829b23d24d9cade815301061f7c43484370b5e55fc13394992b2947a614d84a3007247a40a980830fbe21a421b85af014a39828f4c29b0946024c01c807f1e3a16bc21b886f0fca449c04151bd808601cc9538076a023563c18e832307e2414c9e244a38946024c808805129aa0abc8f492731ce9404680880a50126128c15795a4a023128c15794b08a071744a8744a38a06011413a80390536128c808805102a6020c3ef8869086e16b4a9687dd10e24afc09293670852505c99792bb2612121c8de91e91dba13444ef843d0c5e1f7c43487e30faa19bc99d51e98072020c3ee8ffb0fc61f54aa791e91abd505e95f8125293610a46a792bb2612121c7d395d71db14046251829b20220294a9b50118946029413a90110536128c717803902a6020c3ee8ffb0fc61f546af94172b8605cc72f873910c6399aa9bc03902a6020c3ef8869231a3972a1bd25b0e261b841105011894640440528e64a023128c052829b094609d428180450072054c04187df10d210dc2d687e30d0e54b442a8ce71cce558416283210806104420b91dd023a414c0f28221066a191c1ec44a38a06024c21484a326ce4afca4d81251a32347478b8f212612122c78d95d71d793ade1b894ff0642141e1fa867e894717d414d8eb7286e19ac2818093007210a41768e35091a18bcad690110b5a10dca99886510de1ce439b869f10e2208c3f288c1271a4d4c2518083028e141a808c0931a3a346413a80452a6e0474092954529fe400c808862906420154110905324b554de0498d1d1a32011401c806f004201540298221068253fca9b55458126347468c827500720474092806529fe1784a9bc32120a63c8c39c9521ab863af2a1bc0931e42024c14d8e3500720b3caa78ebc9d6f024c28181231e2d216613a94148a0700e414d88592a6e0a6c28192731d152166281829b012600e4ad180931d6d140eaa29367053609d401c842923920494281815301061f743ef8869204e34ac69493092b0e3d22281d1c9024a526c9b3808f0126190401c842905da3c8477d94371a32347468d8d171e2e18b48139309091654cc05688651e361cdc39e87ef10e254842688503087a175c42c554585365704aa294572b81568ead19026ab830a6c04980392b82409c43787e5010601fc89355c181263beaa7fc2d529fd560e1999582ab7b3c743428f209d6f39f401c93a110de1f9404181411d6d564e38086fd0c4d5266a4d9498ab1f0cb4198821aa9ff0b641b85457814a38f29d8d4570139493e0ba8d5ea46b2dd43238b6ea3ab52d49d851599eba18847f284311fab169423f4f5d92021c4c37185449eb3012ca96802100b2456277ed4a11df92fee1968bfa9deb21a492f4eb580b617826afc3a326de002c0974d138f7a496a27bcae12631024e04980511a26357c92384f71b03099c022949689ef3d6404980511abe026c0b98d1326ce49f427b80392ba235bcade84371b023f5477a886527fe14147fd94a3249e3ad26afcd130126552404982c51a264d9c27b8d5f1eb3106c14d8d1301264d9c01c95c12b25357e01c95d1086e21b43ea8f5d05361a147ac4d1381260144689809b1abe) (q (ReplayFast.packedGroup 6 0xb5c03f807d00de006c68785991a5e11e4285819b02d213641ad8d310a5e4a244544d318902197c2a085bf098d34be240847f0caa479a687c31300a202749b382c5174a12043a68d0f08f2143432f93451a23185c3e34d0fa6ce0b145d2874d0036120401c807f00fa11fc817862b19da020c3ef8869086a12d40b4854499db40c40ac91f51cf932569b38c0d058a0b5c3128d0f058a32545d2c039296a33b404187e30fbe1f544348f2b24722e92687c039245a16b46818436992b0b1401c807f062632542cc816922b612d421a8d0390da21bc3ea87e5010605645d28e7c992b11c42378463192a1d3432f85450b7e185c26395530f8d303614b92470c4a33e4606805120721274a2f8cfd81360c8467dc3f3033530369238625181a33e613a8452981b491c3128c0d08a533b677e8e7c981f0ceca1d4c0da48e014481c849d181a026c01c94d90642303c676835b082e0e4c26f859929aa020c3ef8869086a12d44544ced87e612742388463007210840cd8153021e020c3ef8869086e10d42d684b50cbe0f1c3e088a8981f014404d9039093a0c8418e94d9181e491c9b38ced06b6105c1c9859919f218842f986c10d5a131c6c74cf988de118c01c85ad0cb210dc8f391d499db0fcc24e847108c600e4210819b021e33b432f85ad086e21bc3f294d3010533b61e3874d0f8233ae26288a8992b11c4231803900fe04dc0b880830e9a1f7c77a865e981f0fcc1b5819a981b128cae64ab98a7205ba312c2970c491ae6028809b03920c62312c62515721ae49b38c95207a33ac1888c11181a17f42fb8c1320be303a606cceb062a0c4413886b900a241b4a55927d094600e4214807d181a33b404e81d7026e020c3ef8869086e10d42d6922d1d6533b60c48d10981b26d4033811f2202137c4728c0d1aa213446bb4ceba6ce0914028906d24fa4ae401c842919f233b467593fe99db00e4214949f19da34d468196051a6133e693e936719f233ec9ff4c958c4a2ae435c805120da52ac95c803908524d9c03b8d0f05a617c464a805129560b4c93e936719f233f2688d27d00a24d9c04c8cf919f6455a687cab900ee3406028809b03920c8264acc951ffa1ac43618be11af133f67fe8cfb9aee34446bf960519f533aea4f8ceb1a6634bcb028d0099f3343c67c8d7d2c0a35d264ac6a90d6a1bf46bc4ab9852e2ae2601c11d00e12e969558e86957332541628625257200e4028936700fa521c1228311062a33f44da8c03035a06e40da8ba51572020c03387e3220250bc3ea8d2b255635aaa43d3672572189464a82c529324d3601c92732be9403e7908efb1ddb52a490d4d798b964d32417cfc91e9a52a44174c95852e014481c849d0136491c31292b926ce3bb464a8245207a35e4021810d09be403c7a58f4f1e864a147a4507d89a23262807d49f1f523eec26881e30afa4b3ca5f8a32992b014481c849d0c4a4ae49b3949924e63252776cf1d1e423bec78b8f1b24361344432887124ed35e667e8d791d165324a4e4d79807210a40a680830fba1f7c4348437297a18c46bc921b1e924b4ca5f4d79a92a3eea67ecefb2996527264ac4291d4e3a2c755921b0c6256644324c8b8e9a479a417cf4d24363f0a312d2b9094601449b3900f04ea01dc417927d29564f54093811f290e0b4c83e87850c4a564c8f08ffd0d8a1ac436184c70e263f9420d8623064619643e4859103a233dc5b58c95192219b47764625823e137c3128ffd0d8a1ac467e8d531af2131c25d84d11915521e417827500ee0144ae9482f84ea01dc80792b9094600e49b39607058a0b4c4179593295e12648f095db050e521ca6b95f5a9aa3a2cb008eaaa9af00e40a680830fc61f7c3ea886929ae10d2aedc323078e511aa43d4871d0152be13a959300a201cc00d8077201e4d9c03e809d020657d409493172bb5521ea50959305a60b1401c846308e212648f083992b561f8c3ef87d510d23cac21b9289290d20be41795fd282f3aa401c814d295d20be7808e851e5e505c955882f2741581e13a8077201e5362b02c63125a5580e2ae84daac03020caffd0012555189637e87010d521ad431255fd853642eaafdc5851f6141f6359907cabf3416c58e55f5820604a41c88399064618a4329865b08fe12b42b184daa9b30144afa54d7a9ae4aaca6c55f791ee33c2afac09b0642040caf9c391025157c65b885fd16e538de0af81531c6d57b625f80b901dd57a6041954f07461f8c3ee80910faa3fecacbc12f0266002c990c45f050546ceacb8297202a128c8d99320a72b02448d551b3894600e4ae69395238246cc7da53959ace35942fa81632a6e56f413390670b923d342d99395028e3b82ae6d2731d51569e0a381531d89565625a90dea8fb1604a3e52e584ce46a410e911f066a4b9212cc26504b20dc29cac5f50b22411c7e58707172549ee04190012389405693d9015052e565293dd27b202a57a49ca95cd014a524caf78efb1e320a4ca505493814a3a029cac27524f64054ae695ef292649cc1438323083602041548f4729b23d4491c873b0b024e52a49c03929263a8caf695a6abdf0acca6755ed896e3a8aa49c287299e524aae6d23724f6120495695e904ea405401c95ed1d16572c04187e30fbe1f544349263086e3aac2d686370cbe1cd4ae655eda55a524aaf5c33b1691) (ReplayFast.packedGroup 6 0x375c915406ba726035c9b38e03013209d403580d72726043493e8cc481334e4c06b93671c06201404c916b058a4e4c06b8cd4900b043404c927d2726035c9b388051b46383c6db829103c64e84282814307464c7c4324ab9a2ee20ca402d367021a49f49ea88050132445c8b582d3058a0144a55939301ae10a46608ab9294a0a1c31881e32556476441988691aa214146d64ab9831248ac6618cdb157232fa662c4291bee37fc6fe8dad0c625244432921a99873314661837081334e4c06b93670132380a130c2d31a01026606b939304c2014404c809b058a33561488d7881331264130810d08a601dc04c8d0084c3121c01f8051021a49f49c980d726ce0984169809b23a20c740b981cd038a0a1c66a8da31c1e36dca5385052a3a382a66ac4291b3637f455c8dac84c300fc9c980d726ce33041308da31b6e02c40a193a109760cec9134cc199824cbc14881e31ce10986086848724fa4e4c06b842904c232fc66c8cc3157302c40a1953e84c3014408694ab1ffa2ae404c826095730434238803f2726014404d8ab9058a16b421b886d0faa0a44955410d99aa4e4c06b810d04ce374a086ccd51a6204348b5939301ae517c67f8e8699c310c423284770cca51943314cdd808a563a2aac807113e15522d1c4810e9a05a492b410d821a0a1c6be8cdd2932099ca4c825f04e2014403e846d008644042d182d72562026a66ecd7d021a0a1c13a8e7b06393356148810d9a6233b48b582d700a202749c980432936035c66a949908a6099c0868e8703c6337266ad16b05ae0b149c980d704ea517c67f8e87007e33849558e85106616b4434932f1cfa10d496b84b719a933868b582d726ce338c67092d69d0f45ac16b8ccb19924b5a742c03f25d64aaa73ec48104ea4724092945f22d60b5c021949b00a24d9c03e932f25ae1b0c8808fe508ee1884944865e99db34c46768e7b80a201f4021846d22024e4c06b82d305ae375c6698c8a9baf010c236910104ce09c413a83110b4533b60288d31093a026c6768051013634c4021949b2726035c9b3949908a60914133810d1bae376ca4f8e149baf127426f9367207a099c22980d71cf6375c6e892851ba939ee12280d703c611546ff4e7989a24972676c27528be33b40cd4e7790d210e240ec75b103907e619d81f89af352a46bc4e71867616b480f4d9f896e36726bec0d72726127424c8d748a5f57bc15992b908a614bc9234d79807e10d490d84bb1b4135d66ba8dc099bb091422a8cdd19be23926bacd9b1bee37f42be950a9aa34e846cf4d31a726189606b86249a5f506403b4cf9827a3712676c05105ae026c1f983208c4b36b46e092e91b35035e06b8ced2946526c67c86249a4b0144a5592bf008a563c7fe4ced894633b406b951519da128c75490bb24e533b606b862519da526c68fccf92945343e19d901e9573118c55c922c9a071abc85a4ced852e035c3128d0308a6238c0c490f7248e0b1401c936724e633b401c954f1ce23bb473c48e780d2239a681c2972bde4d9c9398e8b1d56078cac64cedaa9e39ea64ac41b0b22077a606c14702be39da55cc65f0626075c55c81dc81af303414b80d70946505c06b84a324e63a12645d45f25b13036a4d80d7181a0b5c16986250946114c13a945f239204946b28d6706e114be1338cff299e011495f82d308a652dc47181032021035e14b8c0d05ae035c1338cff0a5e127498382b3257e01fc094905b02d20e441c58b1c8a5f035c1338c0d19fe4afc31282b3299e0b5c64a40d781ae3034162862526ce114ca4d934c81af035c028849d260e09d460682d705a600e403f936700fa340c02191c9024a14bc19193c5191605b4a638923010644043ef837110d2497c997452f981a00e4028849d013a0b5c16295dd2bbe4c4206bc2750a5e303416b82d3058a01449b38ced1a1e010ca2f91c9024a035c191819b278a027468ac74d288d343e9b38c0d1a070b149a64ced8072054c04187e30fbe1f54434918d2975035e03e848103360274236846f22020dc435a932f03d2196406f80d70a8914be14b86250a5e01ac67c45a388da48b4a2386e70b961ad42d1952b06e12e96a3986f70cc114be606852f056633b45d28cff85660114ac792bf05ae0b4ca4c945f024a17049978370974b01fca5a8171098a2e92676c52f05664afc60682d719da322ca354ced8a5e4ab495f8c0d05ae189464ac4532a6a238a5d2cc95164914be2978051093a027460682d3058a189401c807f26ce01f46769499174a05a468184810a1210d425a853f0aba114c227842d1faa17b2676c52f093a4c1c60682d7058a4d9c6768ba519fe343c96b4ced8c4a1144297849d181a0b5c9b3807d19da12749838d191a3a4b5a645c5090902162c6454ced8a121204162803900fe05a46818437086a16b425a932f244214fc2a2858b0caa1d1c3a7915908fe0d54547452f8a5e4d9c60682c5201e3c72297cc0d0a5e517c8e4812505ae0b4c021805126ce33b2687d5ad1a4133fead68d1e99db01f40cd809d08da44041b88d151a4a579467f4c95897646da297c62508a2303416b82c5007201449b38ba5192a120404e852f24420c8c2d6843710ca21bc3f2808319da44c4a294ced89021d34332862b19d914be0288c95013a303416b9535181a014464a809d26ce0b145d2862508a2))))) (q (q (q (ReplayFast.packedGroup 6 0x564af544578aa601ac22b8df100d6154c79f814d24fa3a747cc8f851daa238c149817321f5115e2a984571e95205e31881e32361115e215814d24fa154c03584571be23a747cc863105264b4c76a414d902e05349c9806b1f1905360358d011b9e0a440a64d0180d6340479d4d0f80d63cea680c293029933fe8c3889099fb43ec76c45a380de0d64a13414d80d63cec03584571bd63c4474b814d0b46491c16296008b4701ac6f58f111d2e154c40b8f8d08ae3e0c2d1806b00a240e424e8f89029a01ac7c580830fba21c494345a380d63e2c7c18e971bd60b1495588330faa21d43f1919f1f0e1a2c7c8927709a2168c7c44ced852a0a6c6e7481780d6154c40b4ce3935207c44de48178d0a3e2a2a9c05104ea154c020806f102e52ac66dcffd05a6504a40bc2750aa60144020806f102e0a1c0448463222a509c1c88322902f09d40288553008201bc08a939300d6205c74f8f411e2a536431881e3058a09fc41987fb19b6335601d814f19a9336e0588ed6902f154c0208275282a205a66ac33b018d137e08384de902f18b40358f111e763a5c7c1842b0916053c66a806b093a445440b8ed102e620d405883a3101604ba66ace971e223e249128ed0998b078ca1c4817ab0e45aa2a9c55324fa01ac40b8dab1b32373c6f78cc18a0a050c1d1862583c618c41488624902f49f403582971e763a5c7c48ed103c618c40ac8505074618969fe91648aa7154c0358dea8aa701ac22b805104ea01ac7888f3b1d2e0a4c0a6811701061f8c3f087d5102e4aac162903901360c8424e81730806451c7c4445781ae366401d8dce81af00dc01a8e8881a7056419d8ff5010502664558e0280d7026406992bf024a04740289007008601ac21480d72342482c455813708c6440c88a915702e6359c6ad8d091a3a140422b93e681af035c6678cd301a6026495f812500a2401ca4d80d725764c242438df71b8237f46d6857d0261034e04c949b00d64d9c2a991a119aa331406986251e063d6c69a8d331e8a3d4c3178ce304e24c249f18f548c4b00fc06980990aa63354662806b26ce338c12286251eae409c436881f052a4c62312d5751fad034e04c855319aa33149b38f4f19b6026413a855319aa33148d0804300d601449b3807d0b6a189466080d28c4b1b1435886c31ae2440426185cd2a75034e2a98cdb204e21b43ea881f0b6a00fc04c827523920494a2f8cd500860144984915708c611b4043808901a60a1c312809b03360fcca794cdb8132154c66a8cc500d64d9c7e44cd58086528c0b091eb06220212662c55319aa336c66286851e95338ea4c8098998b02640218cc519c61a146b14ce3a04e219404c91a108525264138930919c64b443428fba99c71a147d94cdb99aa02642a9806b00a201f413a8ce319b6468402186c50d621afc8808d2d09861cfc25b875914d5338e13a806b19c6336e6608cda99c7335404c8043198b014403e910108da331266dc09904ea4724092945f0aa6010c02891572612118c236808701a6189467e4cd580d63d3466a809929364d9ca4c903d04e201ac2e485532342010c214805100fa336c6b38fb51f864c2490d951b1f79336e6bd8d53220216cc2e98a9099ab01ac7a6809904ea472409281150aa64684a4d806b007e3eac6b28d671e3e3ed498484b70b0641247de4cc18e021aa435a86fd11431734310462580fa0b5c9b04553a6ce035c701806b01ae1ae403580992936035c2148275239204946e98cd3199e38046fb93090c5a409c6fe8865292236b2098c4d102ee154c282813d113e228440388752b4604c204cc099257e330490588ab08c6303c0e1911484c352ac1308ffc8133026431293671e9d189602886251982335490588ab257e070ca184cd581323a2c03580990c4a49f4660845919aa3d3266cc25f04e2010402894ab06c60dbc9ff922b0622500266ac03d085256c47a3951b1e9133063128cc1257e0144a5580d704c2334c6678ffc84c3099c13092be9983026406b8dd28c4b02643128c0f1df63a2c9748ec8981f482c455848302d5285e14c8d5e905f4654097409980d601449b3803f013220bc50b8fc90b6a409c436881f0faa540c14a82c529e647ac0e2809a942f20bc93e8429142e16d4316902710ca0a546079598942f0264417845924fa01ac2148ea91f7a3ed47708143091e13fc0588a16905f33049b3882f0b6a3aac0f182951a1d3306660882e99971274983482f813201046658cd5058a07ac0359367052220ba66ac051248e026c2299180999709d466595770132010402894d900dd332e0358ea92aa23c7a664c103255d026604c80d726ce380a662d57722d5026604c8cc901ae331204cc09901ae33248e986871c09332603580d71c0133163428dfe9983409c43687d50c5a16d401f81e3052a32fe9b7901f100b0ee4a99409980d6035c04c849d22d60b14a818e00813301ac06b80990d7337fc086c6851c01026606b8dc11bfa366c6ba857d09321144a73931680d7035c028807d27260434a55806b0d72401ca518ccb199209c412f80988d73035c086806b100a4e4c9b38ddb19c64afc13382b31a4a0b4c35c4805900a01ac086939301ae55246e9480580d6043493e939301ae10a4af793d51b2e37446ea863127422194a488da680d70144086806b2936347c8364099a7fe) (q (ReplayFast.packedGroup 6 0x1c22779c3a31de54a9682d83f72b49169e11d85a703d14a2e0c282c724ad226e407889aa513062c0c8950ca1eb43d432f52878086048402b845100e14a164078884a4f30fcc20f5277a22e0ae4916525fa4ce4e0a832c29523890506058803d028241949f0525d89064a52008c04f00213fb616f8feca4af46ac8ca827ca49700fc9bd51419166230a837d39d0d3d41ae11482f504a93f661c486f69d6b3f64ae88fa0986708cc8a04c19865a0e241b84c17841251325d5c3cf077a30ca5d4d06f20d52e9e5d38c171752154460f4ba798322e9c2a58baa983315342a78c1898830ebc1e483c118811c76240871c84bb097475a45e184ba1782922c1c52a81236e19888daa3ef16348fb52278512507a255c5bd09550de636e83789cf3011473c4e7b808639ea06bc03901ad48960c89588a443014ca82520f85664f5a126c385049943f694e90fc91c33004470520588f24b9a8fcc1750b0612dc280918326f24f944484881891222028fbc50926b1475e2e884cd0ede481424d91d6a1a70b1c248818521a64bcc3f48009012947c603b918d24da082407645e380ae178a8f6c2d9081e0c628f4c26f2829475602b8e429aa7414473845e58b72354a255c1e70bca12aa8e9c74d29721c728dbc161241546c60b091f8a3470adc331519388e2197a8c6c01723ed461e0af8456a3030a8cad6517788ce118c9d39397271945662808575229f061485a4d9f90ca21c49c64427897612dc7488d9f014e109a70ccf5705c535ee70c8d7b2a19367e25d8d9ea28f0fc41fe81dc997b1eac65e4c858f221e643c58c84997b1e9465e514187fa51ba847c315071e54e266ac03919aa020a440c4d10aea463444091f090fb277c43b908e8e3b1d3493c444b80ae112c87780728c8b163c8c9459f8b3e191438e887c81ef03dc1ec513189024c6a881c3a3026a213c1ea50f78476169c2f750cf851255a285dc06b202942d624884d1241e4e32824c0bf27d940be30492eea057041c22292b70bde0194034823b006140861c986e1201f1f0c3894ff583aa4f1421183f106390de61bc80c3067d3f5615182a91e61386635491e896ab056470c4b1d95622b2c1db8ac2879b2c741e68b55168a0ebc5a34b5587820ed45aa4cb79faa3fd463e8799196d3fd63cb87af190d3f563d587a90f223202082c103020a0272255c6390b55036e08480db09553e663d886789eb7142490290cf10c53d5e81c83fd01393d5602292a500e912be240874d2695042e257810b01752f0e371871290730c3c17e8bc2901f203c41c91a29ea70a4c0f18039202a16cc0694f4580a20d841af94d105c63cfe23690389dfb011c8d081611df93cae05881e30fa220249fc4f039ff64e5409a4efd8d621b141968333098603d277ac04320413b5e24d914e9d670acc13485c104393a7e12495669d0f121482b433180fa0cc4199842d28393a1631b8481268d39f609084c69cf70484ac14e7986620cb42e092f497e70e8c5f94e7784f201ba738c06b0141349e14682931a4d383e28485449c1719642e64def903607d26ebd01f10da1f546eb4cbfa04e21b43ea82950b6a00fc31781e3197d375e1dc936e9bab01ec6ea4cdd856233720fcc1e3007607e26eac0411b2d37461598cdd84ce33726d3c4812521368e16d849f0c6e19f26cbc331066610b48f64d7d885a0cc4199804323d935ee35886c5098535e65b483b916a935d601c82970106502c3ee800b2a2d35c614b937c9abf1204937874f0cc1354e2df926084c3055c13044f98ba2180427c844e9aa316942f64d358dde1b1a2bccfb90af23f02699c457205614a2698c5bf275134b614891f49a4b11bc2a24c1183c630423fbc8710fed347eae484349a030e2caaf4cd59cee1f7a662c74d0cc115560bb8a7d0a0a1552608c0b107461f444198cc48a5f0a442974c0f867602c41d18cc510a720cc41a87fb1016214ca088cd4952705cc981452f87463312253c385049d098639f8528829b4b444488a9280d73044680806b094e053495f805104c101ae297814d00d6347c6078dea9a3f05340358d3f1bd64aec23188aa98070e8c778452f9806053495c806b1f06526c228852f1a1f3e2c3428f8c9807343c21d8c030bea347a601c14d00d634fc7c58f89093a300c8b58ed11d2e57bc16280351f1a0a6caa74d1fa59a0532687c06b1e2201ac2be84d1259e3b420a6c14d1a0301ac6a04cdb99aa492c9b74c11a6ce01ac7c7414da6ce01ac0a68f8e8fc3056c8cf938b0fc105360a684a780d634fa16bc48b0ebe15ec2688556829b053425382d7182133660a3845698230534a4d806b1f05129e601804329360144a5594a3228223941389245094d300e24e930726120d5c96b4457806e4a2a16bc14d00a20b5c81c849d091618c40358f8900d610ac7888ed10afa39e216bc0432936014416982d7191609d4472845318050536028814d2956115c0208c1119b601ba608c05129563364472445788ae01ac74b445780d63cec0a68457182133f614990fa982301ac6f5863100a249f401d81e30526056404187e30faa09fc162924701363e9c0b98cfc88af115c68745538676316222bc553029a10ec229845700d601446f58c110136340474b4c118ba610ec02894ab26ce0b4c7fe85f100ee0c441498c109a0301440a694ab0312239403b81c32832) (ReplayFast.packedGroup 6 0x2e3a66fcb9d0f522e3265dc2b306392db68b3867e96d72dac5ba851916d9304e6098ec302963c9a601cef32b72300a65ccec31b8a30861d18c2099470e2c133834698cf0e2c1a3826707162a941a3823118ce564c691806b241633a4638c0a519bd319e1c5832d082246f41a44c3181223632611c3a315e705d45794c21852e2c7a609c157027a3ba25efd20b1b4908c62fa944f04612c8e5ba8b57077a2c8a5e7c5e90c6e125c4c6867e97332e6430485fd16252e6658a85ff173128860908da4938b43a44e28a210776253a5e3c24100ae17ba5b8cb0b0c022dc25dfc5450b35270625987330d8d263637f83f517f508c64c68bc7138208c45df831d042a0e2c5f382030426069c5ec8bcf0482304c11a8bdf0691304e304899897bf08c41a186af178e27045df831d042a2f645f380e9194207549b3860917bd2f463048b10979f1c0411885f507162fec207806502522f0606a9585046a10b42f74bbf93822f1c8448313179a2f9c3778aa50c1217f45898bbf07762f3a4e0cbc713822f345f386ef154a2f025e6c3f10e0208fc5fd4bc193820c4c5e385f521120e2c1968bcd17a2308c2ff8bc097a32f442ff8b99077631c25e8cb1507762f425e6c70129fe40da4e0c98d046242241c58c0d18422f34377834901aa270450e8a1f0432019463349c187164224118898d181a30845e686ef0692035461889c11386304c10c4c6f881e3692609c065182530c6606827b07762cfa610cbc7131a08c41018215034e2a545c98bd9197226348448c6f21520efc65d4bcd98de30c413d8c20978f099c118498d8462099c4c64a598bee180c651498d978e26341188bcd04062fac52c8cb980ca08d25f5c5ad0c062faa52cca5919430e2c0944c739c9e31b60528f10979b08c45e6801900964d325e6c2310b5a087c0f28a59179a4f141b49010981b03847f44bd39b6a04f46e34bcd8b5a0cb4829870117cd2f1e2d68bd8976b46a48014aa995522ed46c9814b1b392ed60a190b2955305646064a7587160cb41a486a914ea3ff2541cb0b0c0e2dca53ac1e5225d29961a486af0175296611885ad17ce103c3808bfb047e0c74109824103ca26342fa838b02424dec1a486af0d5a17ac05d89fc931b16b411880e90716007400a802700f611ac23d8997160e087c159831317ce1c044c6834921521aac2a289bb03aa103c20d8a5917f64dec3bf8aa91d6238324c6c701132e11f423d846b08e608c42fa80e907160cb41a18121137614fc2a287c1278a1d4c1b286bb1d6e17b2118c38b28e651344c68be7131a08c4a0c80e1071651cc0d383470d5251341968317174a23941f9840f00da2ed24c6c0e9109a08c4235941901c211ec2a2838b28e6069c23e8473068e1ab4357944d0bea0cb44c683151fe2141c7f1498d81c203a458389bb03aa26343038a8314ca293c271936714e92c1e4a58607123908c61c583470d5a1aa4a0c80e1109a5134a3985f5211208c45fd83f307e2103c65c828717a631cc5838bc718da0eec5c84bc7994218045e6827b178d3286637827b18612f4e1c583470d5a5064070944d28e617d45e98ba500da2ed464fcca10bfa327a5dacef90bee57c40d28bb499730e2ca26947319720c5c03690d097a7018c2f7842d17a532e6a0c838b068e1ab4a2694730bea2f9c639c5ef085a2f642238bd38b4e08d2118d41901ca0e2ca39944d01aa0cb41a386a90d5a32e41188cf517cd17ee5cc85fb16292c1e5e983bd07a62c1c3038b5e97a72f4c1dd8b170c0e2e725e9cc730bf62f4a594cb9516ba0ef45944cf584764f4a65cc36511ca2f9c0178023085a17d411f937b0bd52fae4cf860515292fa682a8cf497cf2f9c5f58be919714f4e1208234a75329e42728aa6a74b24fc49d84e512993486157873f16592e1e5c38cc702ae335a5c3c15f02a63482580cb01170e2e0c2a88b8e970f153c2a68b8696032bec57c854b16010b4e02d82d301354e5e7af93a51bd54e567af938b8d123e3a9bec05b01354dee1218daf0bd2525a9b3c44523854d6639f815d097a2dfa9a6c38b06921bbc8975345843251ca54bc32d11c908d60728a96846308d411849df9536499c4ef4c998876174c26885f109be32628f8c4eb271944ae03b918d225647c299ec63f08fd4c7e83b9348a6371c3c81a86df0cbd4c5e24f8051013e01c40398f57020a508a988c2672a6d4c261048fd8846308c401853078d9a180c384485183c60e8c88183d505ea37bc428472b8e561df297ac62f27f54b4621492d0a5e708cc174502380fa127c81152eb88d24cf2953c3931eb916e62dc92710e9216fc33045b98cc619942df85b9254d4b9e9a99217204d3fde9d38ff704f94b8631892e08263122409852d587463b525d9cbb318fe06b45dd4bb3837e06bc5d94fd198ae0eb463f4f2d8aba4b5245ac6c10d76144a141c62f03c6193c45a82829dff3bfc77c8f2c8a5312dc9e985289de33bc48fc8fd0a5b300fcaea52cf8d564b3a2d4c02f03d21b0435d85a92bc141be36086ad09852fa62ff8be89e2b180c780d06f0e112f9e30485fd0c062f9a77ccef91e0216cc78a52d78bee4afa77cc5af0b623be2967c6bb0b994b3630990c6a57f19b495752bba55e4ae63358fe4a56f19c4304906f205d4ac633892af8ec61a7c352c8c511dd1766337869f118622cc46c85d90d4a))) (q (ReplayFast.packedGroup 6 0x253c340925b05a22d641c5893d0686342c4a08b8b16f22bec2728b830e0631c459c809110751d461688cc3088e253c92d8b8b12960e2c074893d0686342c3cb87a3173e2e741fa82e726921c8c9e28a75249a437c3a84c7181aa039418983f1152d2d660749089088e330c4a7925b05a2254e1d1892596b22d7c2778b5a85a3253c92d8681071603a42238cc3127a0d0c68581eb1806189c11882ed2112075403293c500da0f6c1fa83f105a231c411a483b80d6361485d8e2c85a3252c48e8953124a439c1c2822904ae209441d867105a1253e1c580e9088e330c49e83431a1607ac06a80e51806189c11882ed2112106c036806519ae33e43e08c71006224744a78385049a425c12b4c7181ca080c10381e520224cbc2d58c71197133e649e8cd7071603a42238cc30686342c313841b00ca0354035819d00da08c41968d21046a4d140f2898d20a61c0cab78b0119f1348649c84ef1281335e31380e5071601b40328cd701d2111c66183431a1634846bb4cd7865a1bf4a27861720a618440f28cd7132d35de1c583431a160cb45be894b171608d427181e5170a1c0c8294d218c4e0194661844721121f0c3e0894b16be2e7411a8203077a2caa685c93b286a24fc27284e3129a403c4a1488d911a371267cd32f1aed335e189824294eb0e2c313893d01aa01949a2493d87160d2435780bb0dde1b9435486271986506422380e9065a01b403480650252103c53a8ffd0626080c5e59367274a00c449c894b09ca24f2661c1cf01c205ac0b494191947120c4554c6fa09a37fa2d5c06b1b1a42ec7294447888e04dc61885aa952f0e2c5fd8a972a8e0c722d5c2310b5633e40ea8c6f024233e2637c1371a022aa2633c153028e3aea5dac38b176930c69058bdf810a0394a0c499783ca087a2ddcc3102be051c68545ab84ea04dc313838b0b561bbca3982070c2e17041a485bb06d21acc37f8bdf132e1d643e293c5241630c463380932381319e0af8d4298630db41b48cd70296330a4cbc38b04ea16aca3982070dde0d242dd8bdf01aa265c09b862701d2308c03282189847119423a853e97bf0da44cb81370c4e03a40ea8065278a482c11a87c1170e119423a85448b770e2c13a85ab0dde0d24a3985bb040e111c4cb813701d20cb45ef8837063a0fc45fd823d046a1194547853f0a8a1d147fa4bd3ab4e2f4a5efc38b04ea16ac377834928e604dc0908bde8b57111c1c5832d265e16ac31086e5289a44d492d81e520a516ae6fa8447826e111c0ea8b330b5604846804b33a4160484a0c45ab9666111e2d5846908ca118c18b8997026e189c118838b065a308c6d28c1324165064a398347289a4cbc356862119ea169c75b8235088e17ca611c5ab08ca265c24184811377189c1c58065025208d410182c08b5704dc07485ab180636944dd85449807482c510d055283126ee23a85ab062e265c09b8627046203a41c5832d0a8214240328129252a08d406a8cf904064d14997944d0b32288431045ab826e0e2c37b920b040626ec159821521521bac18b8997046203a41968cf91b4a4cbc29f92eb08ea1c9c41b87530b56288667a9052937742a44cb862700ca1f0411a8681278a11b423a943507ea15c42cc4997826e189c11880e9071601f4239807b08d611ec4cb9445144207540ce89bb19f2151437586f728aa1f0410a82b3278a1664310875307ea15c435e9366944301ec23d846b01d204dc29f8da5024201ec5544997826e42244e280e90c4e11ec235807b2152265c3e0806d1fe9265e09b853f1441189e3138997002a0074844900300e6213418b89c496670484554488d9b1a308c6d9471f88d25702313c231211203a431386c90dd61b943778c312832038459991a118061c7c18b8b228e832c945ac83bd16fd1c7e28a8b0b16e62d5c5ba9235049a1e7438f888d0e81300e2a081d519f209d43144b338c4e30c4a0c80e10d520cb49ba8ca31862506407080e50c4e1bbc37286eb0d5208c4844838b065a2ccc2088c6696674f141b283f51a420c5c3148b3320aa0ad42348c1308c63adc6748c031d6a2d72599d3c507ea31bc6748b331f4134860428c6f1645328e61894190c4e1aa419681d518ce10442cd4b3380d6067467c8c6707e22cca633c8e5237930c6801838b0c4e1aa41a18129081e01545fd4bb59a02075409446278c4e0e2c35ac1210691189e1c5834918ce42245528347046203a4035920b033a189c67c86b506262bcc599c06b16662bd485d8c3095e73b547898e5325aa2bca35ac38b0692319c552834701d2189c6518267176a0e2c1a382670692035407285c70d6a561418e823d2021189e1c58dc704ce34843138df5979a0c726e3c713078e1f0c2a04d2184ce564c1968215237a18a420887129947328c6334cf99a4233e46d94d21828e054c7614cbb8dfa1bfc3e24ca387160d1c159806b04ce0c7480183f1047a4f1425782ea98cf0e2c1a38c67278a0fc46518cbb1a4136d62e086289a432a949e2838b068e482c637925b19460fd41188dc71b6a34847d082150c5136d63ab8db49b8f1d5c55293c507160d1c9058c6f24b6328c1f883f50462371c2cd8ce89b8f496c905831d050e08543148fd32b5a385a690c7571a4236d66918d938e761ce47ca4d23973a1e445d04d218eae3e5c7d18d211be933a666f87a30f16) (q (ReplayFast.packedGroup 6 0x263484480e90716039c375934f0dee07ac94987570eb21e1c3e087bf0e320124577892514ea2bdc59a8b8116fa2c344868229070a0bdc304944111d92bbe5c78b3916f22e2c58786cf0ce2444c54b404987161bdc024934f2612021254bc60912e529d6073934f07161bdc94987570f7e1f042dd90a900260fcc4c6838b0dee1bac9a792930eb21af482a875114e9269e5af8aff150606bc4d34a7589de138c7ef8b8481cf004c2dd83f3012e263403480e901ce108c0ea81cf24b61e3653a878d14cb2e742778b8c8f1b496c3c68b8f16722e2c3c48a648f1b13bc28c8aff173e2a0c3c6854f1cd251ec7e74a7596f22cd45bf8b810f1a299617e8f7681cf223400985bb07e60da404b8069065a44145108a7501ca039c8f58a97123603a457b838b15ea01b45328347289a26ec3578aff282a13949e18af8952f0cb42dd8369220a288404b91eb14ea03a4009806926e62a5c59a8b4115e62bbc58581751d992c2e78c84b71e092bbe0548f19096e3c4254bc013065a16ec1b49105144229d49b9908900d2025c4468a9723d6039482a808508ca2bbc036809116ea2bce731873f1cb92bbe51091eb05762994585809105ea0e8c7154a97a6e60394042892f057629945ab42eb96e22dca073c5f514ea0e2c19685bb06d24414510801307e6025c03491eb289e0baca39827926e6039c59d8afd16220bd4543c0911c8d039e2fa80e71506181c582809115dd2a0e57f8091167d0bae2fa8a75289e0cb42dd8369220a28841c580e900f6004c4c6908915064c041048203138201941754a8394422bca53ac32d0b760da48828ca094cb012403d80650062080c0424a59a83201240434a2181c205aa4ddcf710e3f39840548f1c85d72a0c5b7408d97162e243038b0e8033296464f4013937601a40ea84230f8204dc04b898d01d20e2c4468a6500f62a1c23b84690e3e0234009801905d51c7e07489bb00d2075421187c1026e2a1c38f84690716263404b8a6514ea2882543c38b01d201a44c680971376075421187c114ca04dc54b8b2726022ccc92e8a869667121432f4a97871603a4034898d012e26ec0ea84230f82299454b8b27826e2f7c024808495e703940424a97871603a4034898d012e26ec0ea84230f8229948538a9714eb0e2c98080e9211201a44c680971376075421187c114ca01ec3e185bb06d2080c1048a7500ca27040944a978c820aea532c1371b4a1c7c532867f152e48fc98084810cc929962318d24937704dc04b898d00d203a44dd842314ca36942a092eb22b61d3433f8a9797a62a5c57986891b52054c75c4af39b6e054c7634a97827a051c6e48dbc950f2a1c0ab814b1d892a1e794813d1dd527061a180d501ca0cb411a958508ea11dca1a89c094cb29944dd91a123c929d65ec86291825299665089bb824204dc6808953929e3a8c0a18eda929f05740a58e74927b057c0a58da88ea3118c233856c8b770e2c034841d17f61aa435a4097931a01a484480e907160fc45e6841d17f607540e481cf0e061aa437e956f06921d4417082e3012e24f42dd8b0112a634322ddc5bb26e602846a1814b1a0924f697586788ea30e2c03483f1083a0724313c2e125520b8a223c38b28320d1c11a86ad03d10bae11a8031008a5062168c2972a9d08c60e48cfa833b0fc411e8bfa80d3189c032893d0c4e0b44234846508d6118c1c5823500d20d1c036820303ca263418e83f1179a19e403582ea80d30b442358465127a08d40f0838b111a4d1403484631986111c118908901d20cd419686a90dd61b948ab8541033a0d0c3a8848518620a1c18b85a716661884579894f1e951d4649e83432112330c446838b05a2118c313832d0d52455c0ce86e508d6119411a9345088e08c403681210b4e18843a8488d87160354532419d83920672034c88d08220b44232846b0716189c03281d5025203549a2806900da118c4dd831d152e2f34381932f150d26ee44687c305a21194235838b0c4e01940ea812901aa4d1411a81e12112330c035819d00da111c1188335065a0a1c10183470d52414c67a86211e961d445798483090a253e80f80e71dfe55fc778488d85a21194235838b0c4e0754094806d0b36468424089bb1fe920ee690894a85a72d6c5c683bd164d0b461c582d1068e1abc354893d01d251cc426944d01ca330c60184470c4e08c4844832d05a6106c829806b00da01940ce8751282a18849e18bcd04764e945f4823508fa197a3a8c06b15e642ec446406180c2125ca6142d38d020e2c16883470d5e24f4074884d289a03946618c03088e189c118875105a6023c53a883b129e103c0368b83282a4f0c5ac85991c1e166a5c1cfa12176385a4a7c94f12792d66580856b1c2240547cd4a75927a0fd44a7c121278920ee3ce8d2285a71d44313868107160b441a386ad0d5e1aa449e9473109a51340728cc31806111c118832d05a626345fd840f00d601b42d5883b282a4c3c67485992786126c75b84790ae10b4e340836505a64f140ea883b0f3a337a41dce59202a36423a8c38b05a20d1c354944d127a330c223894d129631c459f844719860b44a26868115fe02448448b5f180608c41d1883a85a3253c53a8cc301d24224223925b05a21d448d6892494eb29d40749089088e330c4a7925b05a2476c4924a7581d208c42238cc31806) (ReplayFast.packedGroup 6 0x1f6e6728d1906be0d8c197832d1a0e065c0ba94f50746355c5d691a1067633c215ec64105791e366428cbd19111d9e0e6809c8e831b2c48687890dab20b446f89728d830114a964333865a0ccc77a46b582ca0afa341cccf01563462326d3af1ce234fa008c42b091a00422fdc2c719c904b6096936e8bf3161478845ed8cfa1dfa169c2d319a517666cd94931c4116ee3998a8e8b43119433285cc8a3b05ccac0451987ea1e020a2cdab1bda05146cc42d385a63472034c04500d1137e0208084888f0fcc1f895808887099c031436d83de3d2a181c0a115ad0bd66e68e39014a3bda024cdfb00923c62169c0ab1a79060623e940e82f3405463940e787e24d82072c28f1751025e1468ba880d3096c4cb4067830a480a031c045235201ca024c0ab1ed9004e1c5806900260d9420e80490242096ca0c4049871601a40098365083a019c02480690716004c1b2841d024201a41c5801306ca10740e781d501d215044a94049871601a40098365083e1e1c20e81cf211203a4024809700c61cd40728b7d161a1b2c4b988dd118a0c3435087410c8e4c045bd40e5871601a40098365083a073c0ea80e900c61cd42a080970092107c3c386d501ca089c5c58b0f152e0c341c290a281cb14642778b15061a3db2031c09700920e2c034801306ca10740e781d5083e0db407480e502f2060437b90a90f6a079403180e7046a067459a8b3909de2cfa0c0c0e90a3905e61c5806900260d9420e81cf01d22f340bc8b4081cb0e2c1b2841d039e075407480e50a3a05e60e781d5215220ec67a80e79276250c277894c81cb0e2c1b2841d083e1e1c0e7822700ce2e7458b8b9b070a0bd42ec4097871601a40098365083a1b9435a406386ca00743b38bca809317d4a278049071601a40098365083a073c0e481d501d203945e6937d00c6019e09090a880c702342a082d302f20602024c38b00d2004c1b2841d0dde1ad2009c0e70bea513c0738049060622340098069012e17d41c5827900ce018c03681ff05ef24d449b803082f3181c5ca8b3b15fa2dec28c809102f10b4e5be8b9d167e2a0c58a851902f30bd472440e581ca17ec5c940e581ca2c442fc8b1281cb18043038b90813711b4341409781ce01241818013012e0e2c04d86ef02f251ca04dc01300920c0c0738b990bea0e2c5ec82d301360d1c35680650bde10b4223409b8026012418180e705a62f645cc85f50b760fcc04b898d0716026c1a48bb50d5a17b42f78497088a19fc23c85710252075420990ff0119026e04d80e70bea22342dd8369012e263484480e900ca0392169cb07034d03961a180e5065a2704ac2802f21ee173c815844316d9026e07380490606004c04b806901d20e2c37586f72152188c0bc82d3011a03a4034801300920c0c073838b0dee42a431180970dd605e404d82d381ca17d40ff806300da006441d8bc08137025c2dd801300920c0c07386eb07161bdc854817917b20fcc8448065013604844d3860317a105e62fa820f1732420c2d085ed179e422a073c38b02f21bac07387bf0e25039e03481790c4642a40248303002616ec1f98369012e2634844832d05ee137c882878701ca0e2c37b86eb01d20b4cac083db137609bca0a80e70c9a3c6c3a8856b23861af436084ad118e14fc2f987590b821882169c2d31fb647a44dd46a58ce24d7a073cb5b01ce2e3a326c1af09de2bda26fc06902f2137c854462383aa1f0421142f7802601241818179215201a45c582f70f0e137e090842285ef004c2dd8049060626345cf908916be1c8404b8b3f02f20f6c95882f705162caa17bcb3f01d24c2417a8b15030313bc5864179830226340bc806905ee137a28eca6516fd137e0c08049060603a40bc8541002616ec1f98097131a01a41c5812908261e3217bc1210f8a108a169c54909be2c020c0c17907160b4c98080490606004c2dd83f306d22634034908901d20cb4372944d0692084c10182090e264414a27941505ee137c580818085ef0fcc1b4896f0ad627049e180650d8212b49e68622830315040c08f251c0e02ac7bc4181830227040328b6a830314744a0417987160b4c98080490606004c2dd83f307b6025c4c68069211203a40ea84230f0e1f0c3268179166a2bc45a18b3f16761b644928b0512e62354870876526a215242a8866b0cda2cdc59e8fdf09be1b0422286290bd905e61c580e907b64c0432682f716ba2bf45cb8b7b17261b540bc8b1100da2dba0bcc3270dea08a41c2897311aa43843ed876526a205e40c082c91d710bde1c580e907b64c0432686d30d4a2e7c4928b1904520e144b982f72145249610482b88d4b191c338909111de231417e869a8c9b2d845d08b4116fe2e545ce87210db219c43b188ed11b225cc58b806d16e90b4e02483030026025c4c68069211227142d6892514b20b4c0ea84230cc21e1c53a86a50c9a0a5c6f346a5965e19c484886470d4a1a6a169c0e90e8224942a082d314ea14646f18c211d9d29d65b0827b16592966844801300920c0c04b82fd12492716024830300264224594838b28e61bbc1a4820701d242240098049060627142dd8369131a27040328b22924b2cc45a083bd16351b5636786d517390c0e0e7830280933034024490d870a08a412940498092120c8d08a5881cf1c845774049802616ec1f983db012e)))) (q (q (ReplayFast.packedGroup 6 0x2741d291ad14153b0e00d92e308453aee19d901c869b1bc41a64eb993e60ee45054eb78a6a038c2624eb59332182454a4eb19d3226c41da89f29d330ebc1d689a89cd339a44d683cf144539a61da83b9138d396600581f496172c2c7c84d6d88da11dc65784310036008c216949720ba431c6b64e17870a30326b6c67d06223382585ce171d5a10b40118b0b0bea55c2585cb0b1c0a35b485d8f769c2f2c2c91b8e049aef11d43558d76961735b47bb84650036444482b88ab25c63ee47568f511f9646b477285b5161535b6232801b1ada38147c891111c2d38466fa8ee490a30e8c0f1885106120be40fa8135103135b66b68d6f1f223844011846d014e399c04e93271eae062477281731f82137428294a320e63ab272bc0a71ccd38467088f9108ca381422c8e17a52a415c7dc8ee5026e378c7564e119f22383c0538d6f1ada3f1c733959f1d3e3d42707cfc70d1a3f32703c3ad144537d60a18de29bcf29746e48a669bc700f45974dd78036008ca104dc9885e10b427a84e9120a4f0c52b4dc78dce171a6e2d26b25b64d4a6e1c4e509e6241a6dec4b7127536ee0538f769b6f24cc50583bf147d36ce24e807d0a224cf2410c2951041084e10182130061365602b80532385112602b8448969f2d3c3ce8b509af335e41d683c516c136460ac84569b1b16348334d7789021af43a391fc826315f40984d4381e2562c0764d298b8237fa692c35906924fd2691c15921923a62639cc7302a6055c0a78d9c9a43275484186789a1b1efc5784c2589763a8a60dcc25183e1e4460d4d0b9ece34161638e56984b1e5c3d48c2499f30d942f7907699eb173c91882208b4b17bc2f885a50ef6126c33f4cdfa89a03ca4ced44f133a03ca66ec5cb0566171a66bc1a70c06293a661c10726cd3286871945296df0e545b74c9f8e461b7c3d88752993b0fac17e92b099130dec9834c73a96a36540ae8dc298e31ca43ac4c5b85363c7a618c9e90f42279a610d4e30056541a609c26b008a01dc804838b04353036a98825690974f444254c0387220fc45418371020e15c25fdc3f1062a10925f9ce8f02c63db25f4c1af17bf024471a412982520d9c2104bd987de2ea25e9c10f2c052f462fb8b98979f196489b4bc18a76264a5dbc2f907be10325dac04322552eb61c78317083d2ea60e7914497430e3c18b841c973f0e1c20e4b9d87e20c4c20e434784120d1a5cdc381081a42849834b998cde22948a0869e972f08ac12a4b95a53a113a5c8c6e315e12e268258ad2970b031406088fe93b343140ac8dbf027236aa08dc11b0025275633c823f0cfd23ee47d89d513b213b44ce89e4970743dc2f7843100612e0631b867896f31614ab04231820608c2595c2c71ec513de01f84f7244d22fe01f8b2a81cb039404bc097117e37625b9c50521a52dc62f2902296df08cc5414b6d8e3a34c49914b6b831236ea5afc35b06ae067a5aec10308023fc2328c6510cae11fa2f2c50b08f611bc2f24b5b883a45145174b59870e0e3c1104b4388ca006c0444b3f8dd2130a59ece2700e92cee3a18749151d2cde8228a28966311dc2328664965f02c428084bd247221944358ffb0eb640a49c44b2d8e4a446a595c5b32631158e2b193d896530384a0c4b2787e6067a591c4ff091e4cc258dc4bd0852148c4488895104621a43159223232d110e1338443201201dc10d86ef15492c6602b845100e92c4e3dc877e961745fc8ba9196961311e494b92c08b3f1b4c2cf4b07856e4cda582c04523d12bfe2d6923e95fb4edc0944af9a3520874510911e95ef50bc04e4af580720524280937895e718dc2ca8ed70b35016681c8059063a458412c4537861a0c3c584452d8a6e14b2578c3930e212bbe1fe920095070ff4a844a758dc6389a532c7b5083d2966372945086971b941c6834a8223044464e4a33862e108a129c6db03e24f1c12949c58e5642c433249c180822162290c45f0aea12dc29049a7934e01540299564934f01c403982631ff9265e32f82b30b9524d629984c2910b18c42458884924b0cbc196829106762fca463c1e30b6a18bc8138dd725b1004669d80111ba23594463806b19ca24d44928cce802334ec00885f5118e01ac69f9015199d004646380111a7601ac69f8ce5199e34a46b0896f859e0a4c77648c79a7e004469d806b19ba4e4c6b28ce51a521b1616795028d870a4ca4f40119a7e1b140088d651ad234ec9c98ccf1ba234a414981e30d861ac41b08355118e35842e587150b6628cc0d3824517ce17bc2168d7d1d0a33c4a508d56918f01ac3edc5f5202900462148d3b00d6004467288c7199e250466e848d0fb634a2463cd3b002201ac4634011926a34ec049806b19ba010477e911119ca25046948d0719e200446ab46c58d8a34ec035896f132e333c69f8d5d19ca34a414989a70b6640524d3c9a719e20ccc73d8137096a33524d3c8d31a0d265e69f86bf1a761ac49c9804122221d64361896f0b9a359477e832d19e234a46ab833b0b6a1cfc62d498da42e4d4a4b7cd3b1ba233746b289359a7634fc0498cce8d8b1b1449a8941999e37546a6493592823462362cd191aba34fc4a0893502fa1b141b1843b09c234ec035835f033e1b0c3588ccf19ba4e4c26885cd1a5235942da8bb69283029449acd3b00d63392492c0a51a31231e68c80a519c9) (q (ReplayFast.packedGroup 6 0x351409490ec9a8b006c01191ba8e23231c4d0847708ca197c3ce87a3133e40844ca409b918e026c3888d4507260e3c7ea89a09a8b231c77c8df11657262447cc7a513411c4604d8b2b1d3a04a47b18d451a8e231c23b84650862006c014846d005a473c203868f1f3e19e4391908d241a23e44c489f314560e54388890291f3006c016838f072226144c788f90e2303cc860409b9656026c4638e9d02523d8c6a28d47080e11b4232843108ee00a48e790b70e2228ec3478eff0f523e7c3918a3119f21e04906855b14563a262728a2c8e233a740948f63118e11dc23695390cfa1a3c7cf409b96563a740948f63118e11dc23287110cca197c77c8f3f06ca3a2404d4f3f8252107a682c0231e7d026e4cd802308da0fc41fa83f31306268c04d80a30ce634127eac79d133d2cae218842d218e17bc11f89831d3a04a4011846d165640e47294fcf86b2413a7d1c431085a28dc86389889f2f10c42168a91218e2662769c55b09b13b1e54f8603152133e623b843108da10b467c4e9d918e04a434b8f5e9d13083413c4df1872e1c426eec6ff1b9f1c8c5474d7781863a22618c0890def3f546ee829d1b9d0e6e61889d083ef1b842e5412985da04a40fb8011085a10c42f588c708ee1194014846d1aee0e6c33192550cbe0acc15a86f71be217dc76385fd20fe2a526f8c2871f3e3d2c7c98df102be19bcaff84568def11dc23282ed025207dc008839b0cc6197c218842d0bd62a447c58ec70c0641fc54f439b88ee1194463812903ee0e6c3328ce11aee10bc9f88f970ded35de6a3868b1a951bde09488c703ee0e6c67086f7005e006c8428d6da10e086a37bc47708ca231c09481f707361994394842d086217ac7948eff132e1bdc5558a250bfa4b5237bc7910dee287c18a827b13cd265e54f879115451bde3c8866d133e17fc7cf439b885a10c42f58cdd0cb21b8477c902b062e40441cd8ec71f3e0b3c729439b93ce1e744f441f78252231c23b846d085a32bc80781f71a8a0e6c37b8d211f2e3be41fa8d6c8def0e6c094900f03ee3514216846d08ee32bc23284310052198c92a924d0cbe0a1c15a86f71e961cd46f88ed308ae1f8c42a8fa306763a744cb85ef06ca21fc7e792d507ad265e463847708da41dc33e867910fe0c4c6bb8fcf0bf31ea451d439b8252403c0fb8d4508da11dc65788c708ca10c4014842d06b217bc33e8679132e40ac7cb91cf0dd6198c926831306223d2c1cd85f90676049474e502b88ee119433283131df1265e23b846508622a3c39189970cc9403e23b846526353e862328431085e51e42e5926e8e2311dc23290b70e221b8432f4ecf86aa1ac438841f788da11dc0fb85d10cfa450c33c8a8b0bfe17f44cf8a1f062242fc4e183af147507de0fb806b1c9d07de216812905da00447c1846d08ee32bc246804f1d9e07dc7cb8d2083ef11b423282ed002210c423b8caf0052473c2168f830cc6493414382b51e7637ac0f180371da607dc22b4ecf918e04a4176801108ee1194218846d085a199432f8ef91d9e34842f783f506b235b66b684209f2f11dc2328431005211b48e78723213d04a66a0801b02524b8c6f54e378c1a01ca6bbc01b005a1c8c545920d1f9e03cc07a8a3103a205b259ec8c71f2e42322fcc8c71f4227ca094c47708ca484479d82ed002211dc2328431005211b46bb8129239e01ac2fc87e308ae31b471b45f9918e35dc236846505da00442188477005204a48e785f90552484442a8b3d289a1b7c547872918ce3e8c7e7859b078e28c259ec275118e35dc236846505da00442188477005204a48e785f90e6a0aa43bc86591da6166c5428a7f132a1eac9df477988ee119421786631e521c8c86145f98bf23e1a094cd7705da004423b8465085e197c2df90c30ef2231c00d802304ea04a477c8617167904a613a801b004601bc1c881288ef3231c23a801b085e008c236842d04ea403c7cd85991df201bc9e193c50d021de42b85011804611b41899038a01f185c46787129f373fc4542879d151135de03f82ed002211dc23288c7003610bc0118f9b0cbe16fc861915f04ea01bc3898121098e35dc0b78d231feb25443ce894c9aef11d4232943d1aed3fc63d187a9154d3f6e52287a314a53e6e236846505da004421884770052473c9089063055200dc76980830fc6215439a8f9b1f463f3c1eb8fd387463b427e7c8c7075a1e643d58a2528b6287a7d1c735118e0f647d0c7990f56281ca2d8a029f37231c846884d1f2f51343918efe9ef327ec3cd8a069e5327243c889c28b0b16145184eff9dfe3c9e3cc87ab15553c963c889ea9e271e643d28aac9dff290c3c88a3a9df33be451f879d14753be63d587a5154d3bde3d58a849deb3bd43ce87a5129a074c51d4ef592a22a9c0e987ab147d3b4e0af81471da53bce95f89be9de3201c4188a169dd70e8cacb4bfb871e2fea774c47508da50d42b84ec78bea10c4774899b0c0a18245488ec7153d3ba621885fd0bfe17dc4cf8ec713313b562fe85ff133d3b3e23b846d0cfa2a7c188860913353b1e3708cdc9d8b08dc2f94b0b8dd60882463c8c71616381479180ab014a3ddc0358e66918f3b147e58f9108ca006c04482871d8e22ac4638f509d8f3b145858f231f223ddc05080a91ccd3b165858f230036008c23692e31d863ddc20280a91cce) (ReplayFast.packedGroup 6 0x24fa139c8c708ea119400d842f005a25442a287a1129a29d492d86e3023703b426340c3918e11d423282730186074c69b83f502363ac42c692a726923fd2758c11b04e6030c0e98d458136231c3ab8d9312a1046e13980c303a600b469b83f508ca006c04381d5118e046c20f838701da35140a2858d2691046e13980c303a6073469b8a8b08ca006c043876703aa026c08d8c310036008c758831700dd3ac64d68959134a04ac0488e2c823709cc061801b03aa008c08d4d3784e6030c0ea809b118e3ac423b801b004611b433f811ba11e01ba061c11b018634dc04d88c70eae364c54487971559046e06182730236058c52c81651a6e026c4638fd91d61030e139811b039e026c4638f9b0eae058c29d90a901862a1448584f314b9030e3d48a031226030c5334d3784e6026c64f839308ca046c0e788c708ea006c0168d37289a2f0c29e80f31b26281448a8a6b0187030c74b4d37a86634dc1348d38823709cc04d88c708ee006c236802d1faa3ac46578f63065a0e1c08d80ef24fe2a3c7ed872317863e6a7edcd37118e026c232846d1d623b2c7b18387083e00b47ea82730236006c936826920ae11dc017842d0cf219fc7ed860b0626087a7b1c8c7013611947588fd504e6415c00d802d01da03d47b1839114ea1ba43a987231fb7026c4638ecb1fb6107a7eac4751faa026c23287570a7e403e374842f098d3f6e23684770cfe0c4c6188c1a9fb311b423b867f211e19e4765809b118e00bc00d842d0726182c20f8221062633b44dc879713913f5646384650036021c7ea4d459a8a3f5623a84650a8605144a887a312853d8e463801b005a03b407a81d514ea3e6a69cc02f00360e4ca1b4b0b805e006c3738b0a99db33b469c4273918e026c7588ecb084634dc21093c504e63c9e00d802300dd3b2e23b846d0a0f0fc42834eb5943e1e745114eb19f1a1a1c7c74e9d8c8e26f26f9c4650036021a6e7c1791bd535163b393969a7337cc1498f409a6f026c67188c69a474f140374ce39f1a1a447c54c31853250325f5cbeb1d6905166918144967b073c0374767804611b43b34779953a1e4454a471194061e44503434f94ce1e44536425780360946011842d292d04a630b8074813704a4186809a825311dc23287790252197a0dec257069e0942094c779025234e469b81bd01360914463847708ca10c4017801b005211b48e78711146a2cf47988221211a1c8c92d8efe967b07ac0f88b3d13e52cc667181ed03de27fa388c1291a6e34e4211846d08ca10c423b8029239e1de44638711083e0fd41f78b308e2300bc00d8393070e2d643888f30966311dc011846d083e54e41f9867f01463f523bcc1291a7234dc74e8f63118e17047988b310cb20a443bc861713692cc646381bd1d3a04a47b1839b18622cc47ed4c3182523a747b188c70c2e3e6c598c09b048a04a4211801b00460754037439b9452185c77c41bd9d3a04a44638403037a0e6c7b18b311df21e9430b8a52966306f423b84650cbd2cae5458a1e8def5134502439b8612026a0dece9d0252231c0de84071ec506f609488c7037a0e6c19686eb0dee2a3c3918f268def101c69c439b8252231c1cd809b048a1bdc0de8129118e11dc2328431005211b461884071a723cc48e787119ec210bc2c08711167e006c217802d085a03cc07a93c303a22a146f388f989ca29ba388cf61098a1c4474641bd8136091409488c708ee1194218801b085e00a4236802d0dfa1b7c480925b037a0d5437b91cf098603cc2038f611d1a3cc4388c4b9067627da37bc02f00361704110439b880e34da04dc8f901362cac480925b06aa0e5c4c286f7075a261a04dcb2b11f20e6c04d88c708ee1194218842d16621c447f386630c42494c98487ab1a0b287c1d68a028e23231c3888efe96631c444638eff11f2026c21786ff0e4634fc8614b2b8e22262447c88c716563ac477f4b2b8e2223e44c4839b118e0ffc9a48b2b1d6228ea595c42f0f5228c42ad8a2d09ca28ac49ac6e9126923e6388809b118e23e46858ef88f1f2aac3c78aa691f31c4459588c687371c44463839b131223e446381290e220e6c4c48b310dfa260c36f879905f6268c69b8dce966326243d5899e8def1bf423b8465086200a42368729239e56ca1cdc711013604a446386f71e7e342c1cd8d051661342e23b84650c32197a598cd0b059e0b2472246f7a0c6403c463812901361c4437b8b311fb204a44638ecb1862101c79887af08ca006c0439057038e35147464ecb93a2282c17e83a31d953ac61cb890099d70c3c4e84b31804611b4051847719d6101c5988ecb0c260e8c33e8a1b139e19bc6854ceb804611b405189d112ce0bf40488e449663101c76583a30f56287a37bc2b90dee33ac59889b113863f643ca89c915163ac44d6500f84de026a7eace451ece3b2c16783a3139d30c620384091e091c4604d812908ee11d4232842f0e220e3c618841f06d20d7c1fa83ef0e66430c32f4f3f88ee1194236867d0c1e197a618c711071e026c0948c31083d33ae23b84650c32198a618c26f06be0da4463812907ea108c2368c31086210b423b84650052473c1b3801b085e0ae40439057078e470c86b81cf19d5351619d89fa986311dc23286630b8218647948465003630c2388cd4513461c444638df18f22351e1e3899e9a8b))) (q (ReplayFast.packedGroup 6 0x28ec46385ff0a7e2aac4a68a8b077e287a2ffc1d31f3514fe463853f0bfd1e2e13d8a1e8dc703bc55445bb88ee11d41b483ef0b751b7621788ac8db320ac83545ff8f221e2c553453f918e14fc2ff839b0dc6496c3c78a050dba412c81086d914a51e3e3c588c68db3411430886d88dc71e2c53546d98136231c3c58a99140a2684550837703e219b445c88b10976210419f45ff8f161e5c544453f8186231c3c58a3e8187231c061875d1e25030e20188c701863be2263c01b004601ca061cd93155a231c218842f085a131c84386e10c1626848388aa101860df4185822b14461be42ff8ed31c4e0c9c1ee8a79122a03ec95144c79b26231c54c80c3073629ac36c8a531bae41142fa86111342496c550837d061608ac502859d03e2093c2db903710490e6e00d842f005a29d43718bc307360e3408d439b885e14d46bb41298de2132205fcb8513ee02fc48240a3912634da04dc09b025204dc232801b010e028c0ac81431b55028e73981471b31026e051809b025204dc00d802d01ea29d407640c38f4a1ebc54440a3a4b6026e094853f013620fc04d80a301860e6c263832d0dd63772061c09b118e1e8404d81290a7e1e5204dc129026e14fc0618db7018628ec051809b118e35246ee86eb1cfd0e6e6338e7e814704a406188c70f1e28ec5218789147e27641cd80a31e7a0512051c0c30f1e0e6c4f98a3b118e290c3c48a3f0d7e04a409b801b005a14cc07a80a28737231c061878f13b228ec5218789147e319c1cd49d993b204a23c7c8c7025214fc7bc8129107e14fe09481370186026c463801b005a2a2c35f853f0f1e1ca41398e5501ea131c6b6453f918e030c54586bf025204dc04d801b005a28ec5218789147e1ca41398e5513e603d429f46bf8d7e3b9a3cac3b114451e3e3c787a10f2a2ab24ecc1371be50e6e06188c7065a1bac6ee8a430f2628c4094842f085a05144ec839b0a6616344818a2b09b2139c5164c67813609cc09480c3118e1d5c19686eb1bba00b409b801b1faa290c3c98a310a6603bc09b846520aa04846338dbf027a36aa7eac32d0dd637747bcc7950762289273fc129026e030c463801b005a10b473f80f501da433479e85330f5628b42748a309e7b04a409b801b005a03d474dc6e9085e130a73fc0c30136131c4f9853f81461d5a1d4c4e5120650d451640a3918e030c094853f14861e4c5188533145603141db8a0b24a61ca4011846d1ce60ea409e8967014639fc70f858d030a3a6a6a4cd49108b1a54008453f876e2a2c50544c7918e10bc3ca853f0dd2131a29fc09b0eae04a409b88c708ea119429f8f3d08120f0c1d88e7f140e27bc2c688449e7b3cf454583b113de03145084f3d94da03145034d6d8786280a41fc3b1143d0e6e37592ca84e71bac86d41298252231c3d5839b025220fc13988c71ada14e43d78a849adb0e6c79e4b2b9df2231a547c43122910e6e094883f04e6026c463839b0a72327c449c7af0f322a321cdc39b0252231c92d879b0f4a3f6a3cdc02f003635b4111439b873651341cd8129107e09cc04d88c71e7a14e437590990d7d0e6e06188c707361e6c77c47ad8f5e3bda3cdc8c702520e6c139883f0a7214ec3cd87ad14061afc1d68b2a8f37297454284f309ca242ca1a8a6e8d7f1afc546879515091afe3d6879b15550e6e1cd86df04e620fc29c81290136231c44986bf0ea5224e36f86fd151e327c3948f79075a28543cd8a2487370e6c7ea8a0514a6224c82289a0912704a41ba809b118e07c47a0904f1e961844550830b0d0e224a827c691118d3f560948d938f4a231a59bc3c513090e6e094883f04e6030c04d88c7166e3be47ea839a966f10c429c8b3724a229fc3d68a94966f3f5453f879b193e2a721cdc7a5153104a6061809b118e10c40948b370b9a1724373839a966f030c51a8129107e09cc061809b118e413c51f8ef90c8e3d0459b898903e251344f94b3781862cda094d08b018604a44638ef92142496c6c950a1805e006ca2e508b907e09cc061809b118e413e29c8a310f2e1ea45218c9f147504a641f82730186026c46381290a721b9c3a98a310e4634de3cb8a428253030c04d88c70862006c0118ef9210e1b8471381290b8d20fe061809b107e34dc3ab8a3ea09b18745144d93918e00bc00d839b14521874110483f8136231c6c9883e9da710bc2168ed2907f026c3ab883f1e793f6621881ed03de281454c8f638dde173279ec8c701863be2758c1030abe067a41fcf631d623f6ca268fdb140a0dd47ec883e99bf1874529483f940a026c7ea8a990db6231c4d081f11e823cf466f839914ea29ac38b84b914a60cfc308883f154240de45786871171337e2178cdf1aef1b8c2614cdf922a006c0168a6b19be35da7eac4311fa93f6e4638431085e3f6c10a86e1140a3c4c703d0711c0d3f6e017801b24b608847ecd04514a53ac67b1809b005e006c4e38eb11fb22a64111821f210a09a418286491ec93f66017801b210e496c10d4fd58dc21732758cf63138e026c7584f6381361d5a758c465003602246764d458862171c2e6861928f109ce1398d449a6f026c6c988c697bf06b45ef4273818624cc46382730f562532139c0c3126609cc04d88c71a6e250c3cd8c9f12a934de061893304e6515447a8533127611d4232842f085a3d741ad91c309ce) (q (ReplayFast.packedGroup 6 0x3d2a0c3c1ef064e2a640c38aa7134207c4a278a0483df17d41e983271532268423b846500360fac4e380890cce07bc3248f41217637621f5c3d3064e2a640c38aa713420fac0f886f687d70f4c1938a99030e2a9c4d084c70dee0bb41f58825104e22bc44586db086210bc3088aa1114a3f8445c89e90d0e19b418988c7155a28fc3858e0687d717d40de43d3830e2a9c017832700360884372838d134207ac10f952d07a61c4c2fa86fd086210bc363871905da11dc23a83eb147e0c842a48607a54a1cca2a4c787086210b47f38a8b0f6e2a845118a8904560f740df908087d71e1c17683130f7227a455683e587d64ac21e9c187154e00bc193801b289e08821b6c02308da0b1433790391f3e46cc70a4327830e2a9c23b846508621b841938cdd06a719942e34327864e061c55380230c2e390a193c187154e1b84218801b0046172c30b8072830f26841768385030e0c9c3c3835313d208a4190831d0c12105c9808a05214640ba1a9c32713420e1438282ed086210b4304835306261f1c7f38aa10456428c4d086090f0e0e1400d80230e124bbc3678a0514d61b740374353934218241938787030e0e14176847708ca10c44e3866506a60db42d086c918190db619389a108ca11dc33289c706a618243c3838505da51e41b68a6b0d9e30321b6c0230dba447a193c1870e0a10c421788c7018614fc51f8aad07ea0c9c1898f9b2056271c1b694790dde48ec83889510776288a1b6c47708624b3c2d090590dda29e42728a6a86a707ac7ec432793d214fc55683d30e5e288c1f28327018628fc1fa8783134208a446383850dea1c147cd8e410ab618244bd8a7901fe1b641a9418793420e1437a870505da2a64303836d13d208a469c88c701860f4c29f8a3f155a0fd43c1872f0a92288c19383e51f3639042ad897b14f2024407f84ed0fea0d4c2728915102220ac5358187094e3adc36e81a503e22d3a69cc9a106da27a41148a990c0e34e21b6c9a11532181c38282ed086210b41b6878712fa23744628d45044e08ac55085f31fce19ac3e3869b062619244e34d4595322684382860706da34e63c3897d11ba20ac1c282ed04a90db654c89a1086200bc00d842d018614fc51f8aad06263f9c31089c7043e0db2069c03b01a534de19995bc96870d8c5a14d2382ba4e122ddc3f50b75028e2b980a29a3f1b846a24d0d89de37225aec39516b932f6145935a921b18244864a6587ea2992442c42b11091936326801097570f245d5488d8f3232f23d0c1170f410406080888c98231f04a36425d85ba0972607c6df1a19158e256856285cf0fd417340c58e6a031217fd4a305fd239e1488c10827304e4607406580ca239a633c299249d2efe01a92d2970b123ca9f4b55807a347a069c2a901a5016e02d8f5896870d6c9824b3184de5572595c46924092c4eac991e094eb12048e94a71827e47e24eccdd11e8922c62c58f5a907f051c6ba47a1807a29c2305c297281507ee14e81fa8bff374482e43d3818a008c0618a3f08ee1194017801b08da10b41e986650cbe0c4c33e8a5326f64e621e9c3d3018a17fc4f480c3147e14fc556809b0c16008c88391b31b1602444bd81cd0abe1662305c0c5018628fc29f8aad07ea006c0118df303a6348a2ffc023220e03140618a3f0626119400d8089018a271c04d91b3053238021e9c0c5018628fc463847708ca2a247f883d3062a0c4c33285ff0dc2131c30b8af08bff271c4d0802f00362a6410f864903de3d321e9c8c7018a2a247f8847708da19f42db8465085a182c32f83d28b6f10c421692cc87a70314216860b1532006c01189a10c0a0f4c308807287a7026c017801b210a3f0c110957e877b07c454e40c587a6231c2db83bd0a7e17fc1fa80c508422a2c1c38a1f0772280a3cfc02308da0e449d8479ba02a38022ffc79d155516de1de8393018a14fc21083f507de496c50383b9144907ce5988999130a07cc4c0459d845208ac4f143bd9656030c1de89f30dae231c5148dd7208a185c2fa8611131228d451b837703e208ac323859d0b6e1a3c8b443bd8a7e030c52188c7086210bc92d8a3b0f3e28c41de85ff20e236da2ffc0c3018a496c51d88c70f3e28c41de847508ca1bc45df43bd818614fc5218129145628ec0e5ced31d1104a621780eb0a6a04a2062c0c3077a231c06287a31461031629f80c3077a290c2ff8ed3145a03141cd8a2b03a21e6a062c3bd018617fc1cd8a2b0a7e290c7698a2d013611d4232801b004611b401689330a8a147c3d0925b17ca072c4f980f50bea027404380c51c46367405390151d211e86515879b89ce240a1dec5ff0a7e11d423283bd0736074c2a281d3005a006c0ea80ef08ca021c5548a5912aa24ac54583b9125d0ef62ff853f077a0d7c1fa83ef0b76289437283b9140d0ef61de85ff0726107a1dec01b00460ef45a18df3062e2cf21dec8c70a7e1e8420785ff07260ef49b28b12877b17fc23b846508da10b41de83130cfa182c32f85ff077a0c5c69c82c0877b1e6c1de47a18f462a323cdc5ff24b61e6a1dec5ff072651341de81cf178611d4232801b005a20fa1dec53f0bfe51343d08a8b077920fe079853d02dd1e864e483cf140d1e5655489228bff17fc1e9c79d118d0ef61de8923077e26b21dec3d3077a24ba3c7c12b01222d546c245ff8186) (ReplayFast.packedGroup 6 0x27a417e846d004640e407c8477084a1c2c553872f8b6e19f455087138cde3dd2385c8c713d20bf43828f9b039a3bd44bd90890122288c0958e2a8def28c44ee8bdf12e113c66f386f709e613c454246f79216343448946738dee241c33989048def1bdc33984eb14b91bde53784f114ad1b6637b86d914de13d453b46f79216244c27489068deb11d4217846d085a13648e1810f0ad91b6e11993da8daf39a44d446cb8dae1b2c50146d989da13ac542467389ce138c4854607955224da2f6caf7207115360548e4e8a9307241698b6e8a7f119400d8ba9010d131e339935e87db0fb40dc81bb14610fb648181bf12150f9e70c82e486db40e47ab917a86a73d7c2da8f728187030c0628a3e8623031429f8aac84af0f1451d424d953228d41e289fe83df11dc232843103de1b84106835282f328041e28a3681f303e40bc842d086217d48638267194a17d452685fd0bee29440f78a4882f303e413a847708ca05e432f80f9048a10c4011846d085a431c12b8287062e0c4481c867d06da3e741268e6b1fae22ac7a5803f059e078c95589e913a220cc1e28dee86db11b423b842d086203e48638257062219f40119039062e05e4232865f06da2a645488a3513c219bc736809112ea0e941d98a1886db10b421880f9218e11943238aa113d219bc7cf836d115655fa12bc17908ee119432f801b01120934129c2531d3a271a129c64b0c922a62126ce1300d646cc7ce417981f211dc232843108da10b40bc87870186031429f8a3f155a0c5c18a83f50cca093486385c70cfa1aac3bf424d88ee11b4134860f259e17b20c3cc6f1cc105e60c380f9086210b482f825302f233743648453085a10c48638a51049a29320bcc47708ca19940bc425384ea03e2126c2ed062e0c4451489d3070219bc384939d0d35061e07c82750c8205e613385c8828b19ac9a840f99e4e061c06281790836051412b85f50f0e0bb423a8431085e11b4a1a80f90dfa1f0c3dc870b0ace00443cf86c70e320f9c1268a8d14de25c41f685510eca23b441480c50f860bb40de81eb289a27ec1bb83cf04aa26e4114831313b90936126825287cf040c593425388ca006c4b6897f0a9632747c4895d202a0c4c0448dfc849b06bc78d854f0a9a29ea07cc179030e031412b80f90f8a1bfc17680110f3e106c20b81450bea006c01184c7150a0f9c12689e70a922fa44bc9427020601cc05e80130c1a280c54a837704a515264f382ed0022106c23b802f004611b433e8a9f048619bc8298f21020606bc4bc424d830e03140bc841b04ae17d423b846500360c4c0448665049a270a1f3c145045208ac1f389e6898f0bb40c382570bea03140a2943501f21f140bc86ff00221e7c263822904560f9c4ee84e913b50f9e0c380c502f2106c12b85f508ee1194218801b085a0c4c7f380890cca26fc126cdcf0c961e6a07cc18702f201ac062841b082203e4081819681f3061c12b814502f203143dd94350bea1e1c17680f906d6089c00984c714ee2aac4bc8a030df61c6c07f83ed0aa20c941bb93ea81f3061c12b814502f201ac062841b0bea008c00d80730f760bb423b846501f2373c12683130cca15243cd424d88ee10c4236842d0cfe09342f9860681f3095c00d8187028a05e4062841b286a11d423687bb0ae2165417685f508ee1194218842d1156021c044816716523adc1898fe9254a19fc07c85f31966167436c84c713ce25e45018a1f21220ddc1f388f0898f0e1426346d9955629ec2728a6c8c0f03143c3869f0c0e27ac333c66f1545181e06287870e36327433689e2849b230c46088d921c209344f39091155515262fa80c50f0e192c3238959139226f41f6871b0c1a3bca28fc1eb0c8217321f5c6fd14cd0f2e1e283b313dd05e60bc8257030e0314216843106421f1c7f381450bea0bb41e58a8b06fa0ecc1f58a1f098f095484b824c87d708ac1f2c3b314350f2e51d8a37070a093411590a2864f2364414824d04aa08ac54f417985da061c062825702f21edc37e8011086210bc38586c708ee11d430341798862061c06282570e1610bc3e49071064e10c40c380c504ae1c2c21790711416008c6db83b902f227ca193c0c50e16008c1d983c5079627bc4978179a89a2a9488f414584ae061c23b84650036008c03783e513120c9c0a2921102f10c9e0c383e513120f2c48f414587ca26240c38257064e008c00d806f00e611940a288ab010e05e65948b36828b50d44c8806b018a05e4090859103a2131448f898f0a3e30940a24179931203142fa842d02f237046fb8e01035a134432389571bfa26642af8d1087cb0c9c00d802304ae01bc0358187018a17d43c3841b0f861eec4cf89a30e360f941f58dcf0f3632743258983062626021f5c0c50f0e119400d88ab010e02245948313130a260c97788e921210f960c38327018a1eec4d1871b04ae17d43c382ed08ee1194332831307ca260a193c01b004601bc12b8073286a26441768011030e11dc2328995064e0fac32f8617098d0faea1a899107d6131e274899e87d7031423b846d0f72185c30889a31332266c33c83d38cda191c7e44327818a11dc2328431085e10b43e68c010f921c2c30b86c70cbe26643b586471f7a13447d541f7930a0f144c4419fa7e6067a0f7c43103ed061e4d0832715320f4c0f781870c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x415c0e9861d0c364a6c26295230f8a32bc3b486f2898f0d1c11980f9071e09e41f8847708ca006c011865f0cca186c038853f057109362328477049a0834332801b011203e42df424d839a1524263847708ca197c0f58347046603e423686cd0bee082412685b720ee1544170424d818a10c421687c71fce0d4c12646d38dfa1bfc3e346cd8aa20b922fbc465003602242dfc55115ad152623b84650cbe0d1c07c8551217d131e23b84650cbe0d1c07c802308da131c1f8853f0a92027456b454987e214fc6b28548898f09bc236802308ee119432f8d65068e131c37e8b6f013a08cc07c82e119f20b92263c47708ca197c6b281cd018a0d1c11980f900461f1c37f83ff16de189a126c24d0da603143c384c7146e28ec4f98fe127823222263cac5098e0f1450144c78da603143c38709078a2374500889d1fc10f9612982090c8e09321e9ca95121e13b453943539d8e17dc2fe8a94839b0d1c1a980f9039a0c3c51f8a5328662a9c1c7806d122a03e4a9c87bb09ea2a221a9c34708da11dc1e9823306a507361e98347046611dc23681cd06a719e42638a52839b294c1a380f91a7611b423b83d3195e19ac2328ca50bea186c30e865f15322a9c36681cd0f0e3dcc1a98f0104a63ccc1bd83e4839b0ffc4638f9b1da60732263c431085a1d920e6c233004600b40618bfb071e07540e6907487a70d1c07c847708ca10c42168fe515420f4c3368aad07fe4bcc263865f0b7e186605093951ec916fe07c86890aa302847c644c7885a294c30d845287a70d1c218842d1fca2a8407c83d303de2a9c2fe8551098e3dfa2a8c3d3068e08cc07c8307061e271c51f820d071e09e4263c61b14a50f4e1a3823301f20f4c18793db147d0f961048a0487a70d1c218842d1fca2a8454c85f708ee119432f80f91ece3e047bf85b504de3ce21a3c0f908ee11b41a3867f0abe0f940f783d313d22a8454c8aad05fa19c42fb8cdf1efd0f4e2368477068e19fc2af83e503de11dc232865f08da19fc011903901f2131c3cf89e307a62782263c46d08ee19fc3bf89ea87cb0d1c188846d08ee19fc2af80f908ca1f1c3e283e50cbe16fc2638aa313d62a7417e866f0c31131e3c3846d004640e426389e313c2154433686471cde3e040548f2e898f1c6c2638a9105fa19c430cc6471f01131e26388ed1166229454a85fd193916fe188878713d22a8454c82fd17a10f962368477068e19fc2af80f90b7e27a41f28aa08b7f0d1c3e2878708da11dc33f855f004640e407c85bf06be0f6c2dd83f30dde186440883e5154520462af83e512ee0bf433887138122393230cc9eb13ce278c4e5866d26a217f447492ee8b7f0e3c2df89eb083a1546232801b085e10b42c7859103a6073426c8087124e25744ed85511b6116fe23684770cfe008c81c85be8a2f393428b8f0e8b7f0e3c2af83e505fa2a8c3388e4d012225dc0e6841c8a2f02946f443e585fa1c4a0f7c61903dd0d1e1a383f501861dc41fd840108da008c81c80f90e5e0f944e889e90766273a1f2c55f0a2e0244726866f15420f9451b451792f6259c1d98962884b3b347ba8e471ede06143e1895c868f03e423b843108da10b421283470cfa08dc2f786150c1e3cfc28b82fd13a5145e7b9864714910d1e21280c50a2e1ee437f85bf0f0a48cc355855f0f3e279c4f189cf0bfa20441c78307068e2692414c0a9014e37021a3c3b9068e272a2dfc55f01f2109406285170f721bfc236802320721dac3cf89e713c617f42df8f751cca0c1c05480a7134a3c844148e028b7f11b4011903901f211dc2328431085e222c6728e471cc21b1c34485bf1cc5222e1c7846d004640e407c88110d120c1c05389a5111620a420e488b88ee1194218842f276637fc87a8ad68b7f16fc32f482988ca415ca91935513960ee44e74811871e03e47b8841d01f234ec23b84650036269c137861b1e66197c1a989e08feb37840528f088f870b3c1648e468f3f11b4011903901f21dfe17e87339eea0b3c723455f886210b47624517884a1cbc28b80f91a7603143998a290ab71bfc011802d085a114c3bf84dd00da157c2ad81128e6710b47b4842f085a136451684d11edd145e399872f0a2e11b4011903901f22f7c69d86ff08da008c81c84771c8e1e7c33e82cf1ee91e7e218801b004610b411b85ef0c2a50b44b4479b846e1d9630a85ee8e671cbc28b846d004640e407c842d13a21d9478381ad037e1e7c399476593a21cbc28b8425018a03e43cd87648f3f25742af89dc8f37274c3bf87b70ab6279c4ed84ed00da23f23bfc42d0f9a1874229476588da008c81c842f085a1ccc78684d109b2276a399c1b9035a23f4986895c8e5f0bf46754517884a11b4011903901f2145a385ce2b1c9237d470e4517818a11dc236842d1ed2391c28b87cd0b6e19f47ba82cf13c6174c7b886191a1627843238f728a2f10b47b4804f1ebe031421785730b1e164426c8f6f1eda13444ef851713b6024485a442588da008c81c80f913d2109438580c313d20bf423b846d1c8e02444bd87330e5e1f32399c42d1ed2163c79687331edd1c2e51f82fd01f22f7c4bd870b1e111cce2688a788e1706e40df89151d622a22212c9e905fa11b4011903901f20e3c21287bb1c8e02444bd841d01f211d4232801b038a254404385431bc2057c7b64425871e) (q (ReplayFast.packedGroup 6 0x9342f587bf085e07dc2638353071e1b9c2e383470b961d0c16993f106be10720fbc02308da26ec7ab841d228a07361c78f26828b0c240df8f0a81f30e1411586010daa0952062c4e51455030e0a280c5039a03e4232801b085e008c03788ad018607dc7b28179010e045419a813701c23a5425d8b5483ef073400d802300de03141c582508187073400d8023018650d403740c38c8207dc06186d3028a031419681cd01f2006c01182c30f8e0bd454785b70eda1dac3b4807300de18341c58641005e008c30c82e504860dc4081842485870314a2785f503ee030c0a281cd0036008c03982c30c220c9c4d08a79147e2a645358aa106fa138c1158a8904aa1edc4128aad115e19b445c4327839a0b0c062944f0036008c0398611065a07dc06186d3086210bc37286c70e3217d40a287870c8e266451a8a7314c22a441be84e3045629fc12a87b7104a2a7487083e3062319b43b142f585ea0c4432393a88623191c53542f5885e2a5453983d309ca22b453042bd842a156a12bca2b036a24ea129c905037228aa0fbc0c5039a07dc062838701f210741b3801307cd094623b84650cbe4c0433241f78036008c037811f002505e61818f64828b073407c801b004607bc2fb830d0b420fc482d8987077e15242a840c5818a0c340e680c50bee05e41dc81ef01f211dc011846d130e16841f7814482f30c344c2414595160e9404e862713aa0b92062c1cd01f2006c01180c5134226140a283d1077216ea0a2c1cd03ee031617a8145154e280c12b82f5028a09441298a510c1a2a7c55380c50f0e280c1bb85f5039a03e423b801b004611b42168179155619e438d866d1ed60c9c476806f0ec250d42688a7682f30bd40a283e5140607b44e1825104a629443068377154e07ac2fa83f501f203143c381cd0036008c19388c300de1a8429f82bc828b09442fa80f905ea094c188864b0d9625cc46e882b070a073400d802304aa08ac0a280730c1a05e20a2c2510bea0e1407c82f504a60c4432586cb12e623744158255044e1b3446a90e1118e073423b846d0f7605143068679079616720a2c351044e10b452a814516251b3612880f905ea094c188864b0d96231c0e6801b00461f343e286ff07ea01bc2fa897311ba20ac1c280f91a76073400d802308da0e4412a822706e2041471b8227070a1674780866b2535192e07c82f504a2094c18883850bea2814529902f0c1a2374550882b172d0c463c38ef91f36031418883f51da629e425384ed1229129e0ea900a87cb094c12885f505ea073407c83e5134228145538a530c1a2a8411584a7104e20b442088df25de1e1c77c8f9b0846075477a904912290f9612885f505ea073406286cb0f0e192c0e680f90036008c1f283d1077207dc2ddc91f130e0fbc2a4cba900dd0f96062878705ea1b2c1f2825304a217d470b8377018a1e1c2fa8a510c1a2a7c115824f105a232434d83b90cda287c5458aaa87cb073417a82510bea0f942a485bb0d960f44325c9851c2e280a2ddc9a1140a2a9c3688e168a931e1c39c83110a9228121f2c2f501f216ec46383e51fe916ee12980f91a7609442fa82f5039a006c01187870c96170c03785bb037a20b446f86cd140a4bbc55346cd8d96385c501894d07720f1450f8bd9147516ee0fb891f0b762ea2358c0392589192e07c8f3284a7073407c847708ca00bc00d865f0442094a2fbc1cd061a26822d0c30d05fa260a2a8c30d123d15261db8a8b1d6907de0fb89a0898f3b544cd8609153d0f9e0e68f2684a3006c0e6825087cb231c06190d71f350d1e21885cb20a2171a17ac1cd05ea0b0e370801b004601cc037861717c1094e1a382c304a607cc79b434781f20734017801b044211dc232865f2a310bd60e6802f0036088423b84650cbe03e415d81cd005e006c110847708ca197c12981f31e99093623b801b0052008c236802d085a27545c1867883df0c341878988839b03e41a38233039a093426382f507ca0fc40f7820d0c8e008c4ff83b914320e9431341ef868e0f941f8838f05ea131c12681cd018a03e4232801b0112094c0f783e70f8a0314016841d0c96074c0ea8591194e1e521f3c64b15161b5a1f2c4c7049a07341f2864b0a910f9617a824d039a08341f243cb804611b41f342f58796131c1268641039a0d1c11980f908ee10c400d802308da154416182530b4207bc2e4861b0d5209dc0388b6f013a0bd41f88ffd08390bd621884770c820b0c12985a10d5203143e382f507fe3ff217ac6410586152415282ab05e91546126864101f2119400d95188797131c1268641039a0d1c11980f908620cbc1aa86b104f2173412982c30796119400d808706be0d541b1842f004610b420e853f03a601c48e1861d0db1131e12684c70aa1156e2188f628aa311dc2188253041e1bbc2d044c7865a0934320834701f2119400d80230412548c60b82c320ae46840438a2100e2131c1f88b9e898f073406283470f8e1f341ff855b0b29093623b8465049a197c33284c707124c02263c46508ee09340e680c5098e197c0f785508b6f10c4217832d1a6915463e38a8b079515264d883c51351093612680f9057617da1e5c3cb1d71131e12681cd018a0d1c11980f908ee1194218801b085e008c236838f07e209e42638d650b7e021c044853f248a1074038809d2222) (ReplayFast.packedGroup 6 0xef63da93c886ef0d4412780c301320ef41e88391269e2e741bb87870f6a1efc13d85a107a629b213dc0e304f50f4e4c789f713ae4adc533437787a2030c127835101321a049e283f502da14ec1bb8a6c87a3030c12783511e4e0ef6519831717420e161b4835f06db2cec15f4351818610bc1b691a1167e15cc061809906a10dde3ae857308ea11b41bb436d8ae60264061827b06a30d441b683798f7e379a1bbc96b0ada06bc2a78f1a86db1e5c4634351849e030c04c8a6d0f6a231c76187a9193e299a127c24f018509ee37480f884a325ac3cb854f118e37f472f841b014e3dba127c1cf03a610bc1e384f1049b1ba429d84c284531e4c0f6c3c714cd03e6217853b0991039608e80128133030c1e380988137030c3e081d30a72304476181708133026c2fa80e5061a030c04c87c1002207b407c824d14060ddc11481bd04a2244a0dec379108606f2114c431085a0d941ed83f11d960fcc1fa89e70be625e411483d301225224127424d81ca030c04c8245096a006c01181f706ce004c03741f7a1521f0400d802d247640b40ea80ee81f3030c04c87c1118e1e443e080f907ea4d8c1288dc283db1f04463843103d621340fb824d0dce17346ee86590e2207b479441f783d610c450181f103da2a544e186e71c15026e072830d018602643e08011118e303c04d81eb109a07dc373824d140607c454a424d83d621343e088c70f2209349b1827b03e21394539427b89ca27e2126c3bd0e2107de0f584311bba172c38881f10ef1026e06180e5048a0c3404c87c10022303c11588c703ee026a115c431085e131c5f5870105e61b9c83d409b81861f046078011118e11947a58b0b1bba2aac12682f3132e19b47bf88ab1c2a030c6ee824d1afe1f0404d802308da128c80a8fd71eae1d9c808902d1f4107de12286090f223d2c5858ddd01f313cc48b84e5286a29ea04cc0e5061a030c0088347013218241c286cf03ee09ec60680c301ca0c340088347013207dc11582f304f61b3c21881eb109a519418680f9152207c4500422b813213bc07280990d9e030c1868011068e07dc13d8a9711ba231441588d521c20e14304824508622a341a8836d07a20f94540822b0cda093c28f869a87cb10c4217842d0e023f9436389dd0e3232721e8c66b0d3d0db6218842f085a4cbc31086c70e321ca43528a1513ba0fa44a28fe486a3039404c86cf01860c34008834703ee09ec1c286090dce1bac53f89fb064f07c4606427b8f221ea454641f78c12091425a842f0f6a377446386e70dd62c2c3d48a7f13f607c45228f4b0c4213c42728cc314dd02661a380e5061a004412280c3004602643da82e71bba1b9c3758b0b17d62a5450181f11e963ccc9bf910713ce38f404889790d023c9a04cc347150a03941868011048a030c218842f15561e5c46380990e020bcc2fa827b03ee409431442f3886210b412685ea84f703941868011068e2a145558797118e030c12280990e0210c421785f50c1a2a540fb86c70e961bac5858a0303e23d1c25b8f3a83ef10c421687190e52327450f89e707d24aea04ccaab0022030c23b8465086211b433c84c7153e19b47ba8d6b1f8a3e3c59d86211f921b9c25180990b99039623b843108da10b4072878703ee09ec17983150cfa09d486342f39d9644f213dc78701860b9c2af832706a21b6c79283d3096a1e1c19383510e0a119400d827b010e435c21181cf09e109ee2368023058a40e4382855f01860b9c13d8f29057e19641a982b904de3f1213dc2f31c9a37a428b94750122020413d8963038a24ba1a8c70501860b9c18b83151e5251d4792827b0f222892193c0c308ca006c193831701120f44a3a83150abe0b9c1a889e713d6278c83f866d04d20db21a8c55f05ce0d441e9c6710ccd0f464e1907f0c3a26d21a8c36d04d20d421b6c2970522376a1a8cc0f0f150d1e1e380c2864f157c06182e7071e008c2369539083e40e41f983c7153e2aac4f389790cda0bf43894255804641b20fbc0e503ee265406187a91a8d07de0fb89a307ea03943c3801b004601bc128c1d5278907de0728df10185039606188c70f821efc0fb80e5132a13bc4cf40e58186231c3e087b508ee11b41c7827501ca1c0411b855f1d9619fc20e838f096a006c011846d05c2027491581c9038a560c69f8c2319ed039612880c3118e1efc3e084b5004611b4072809d039213c2072c26f118e094420980c30f6a11b423b867904ea17d43e0846500364bcc12a808910fe0c9c07289c9134a26b43908c9c864f4ecc979847508ca10bc23685b906de442c9da81a108490956061826f082609d43df87c1096a0ae429f84f084a3030c46387b508da11dc33c8275071e09441378263253609545d0836906be0bd659d82ba84ab030c3e084650036022416993b31676039420e89b9134a0fcc5f4895884a3008c236836c83ef030c46387bf0f6a1194218801b004611b4216824d0bd607dc20d841104a22e8418a80892072061c133835319c2371a128c42d086209342f589a3098e266c3368fc483ef030c46387bf0f6a006c011842d03ee104ca4b842d086209342f588c704a20d4c12a8f7117923f0a12ac0c31ac6358459d4251818610c437385c7068e172c1288b3b04aa0b0e9da8d3c84ab008c236917b207109464ec93b283ef10b421880c30f6a))) (q (ReplayFast.packedGroup 6 0x34fc6ab9181199d025e04b82bf02f1025e04c81b3118e300406180971676088e1878d3a8137030c37386df0dd627fc501830f1735025e15f80990366231c60080c3061e34ec59d80970dd631c404d90eb1359026e14b8de0812f0c3c04c81b3118e30040618d3b1676026c0d1802f00363a6412686df1a3e31c41118097135909361878099118e30040618d3b1d322cec017801b0f9637743738223049a025c4de830907c22e6a04bc3c1012e19244ff4309935a4d0c4ac430184f60302152c6cf13ed09561f183dd144903ae07580f8836702640d981cc849b280c1e089c2839b1eb42fc8a3083671e1c04c80c30dbe41e4051409b8366026c04c80c3039a3774051c0a3112628c20e6cd3b1a32355c20585848137026c0d981cd118e093404c80c318020a9459d825502f20c3c0df8f0882f302644d88307053205e2152c6831a75095604c88c718020db406142518cd619b4127cfe5146d093604c80c30862006c217802314622a1437e830f1a761b1c3948a15075a0ebc4fd89b9269e4c2403741cd8366051446381cd1a32026438280c31bba1f2a118c2a51e3d051638287a902890736061809b01320fb413d8705018107261d68a14836f13c4060cde7286a03020d9c0c30dd61b7c374809b003600b40b880f31bce50d406081a5950a138c53b40c189de23e204dc0c30136030437486df09e103060d9809901360fb40ef8d190186377406088f50dea13ac49f40c18182026404d83ed03be346406182d3086210bc0d241b38182026404d83ed03be34640618431085e250c5c381a583661b1a060c09901360fb40ef8d190186231c0608a31034a377444941a5928602640ef801b005a49fc63940c1918e1ebc04c809b03be0fb40618e9b120624cc00d802d01de28ac28d80c11d05051604c8ef7146104ae37e86ff0d7d02fe516854b1485026e061809b024250d474d8aa9127e24ec27189428137026c0368099018636944998943123e0c240df81451e0a3a6c6de409b805e006c011802d0136369417b409b805e006c011802d02422aa417b4099818611dc2328431005e006c014846d0136021c0d280bf06ce0da41af83f3036e04ac15c82bf0cb2473c04c81d900260884090806d0c0d0266014843108ee02fc1b4835f08da1194061801b0136021c0d2812b057e473c04c8623039104ae05f81b70826231c04d83f500460694232801b010e0264061812b0c4601c40379045039214cc1a741c99d36006c01686e3127504ae05f81b707de0fcc011846d1eae0d9c0d284650036026c0438099018610bc0ec801302561ba473e41b7813611d405f83ef07ea0fcc236835f06d20d9c0d284650036021c061842f085a108c3e08385167615b42df84e1053226b44918ba7137206dc760412b805a006c49d896b01ea28444db878f025602044eb8da9217e0c044c740bf834a006c0618023017e1f042538a2f083d02fe0d2801b00462d6c232801b0136021c04c80c3004611b40e68a5d1276308c1188a6d017e0724774809d04a102fe00d802d01de42a405f8ea302be366a118c09b039a308c04c893b034a030c3da841f049a254a0e6c1cd04620952126c01b005a44ca118c0c30036026c011802d085a0484076806f109a09bc22941cda01e030a0d9c7451b49069606181cd0822106c3df84650036026c04381a5174240440d98e351b8231b48d990bb0cb22faa0d9c4650036026c04380c3039a1ed43e087bf083610440d28ba120220c4c0d981b7049906ce23684770cfe2a34542899513ba18243388dcf2176380a0d2c2ed018607343e0801108361ed4232801b0136021c04c847508da10b4127894314ba26e43748081068e06cc0d2890b046225c21a3c431085e331c1dd86c70e522852127c2ed01860734008841b08ca006c04d8087224e248c1de824d8132026c49d81cd01861f043da847508da10b40dd81af11ea246c118d0cd0ace08c20e6c1cd118e09341a387970f222a12126c1cd05da0044061824d0dd237744638a8d0f520f1c555424d839a0bb400888c70132030c52e87970f5229b453381f78dbe37720e6c09b0132030c0e6822914da24ec1fa81f713ee51d41db8a108453030c0f6c42f126907364638791018607b40e6875683db0264061853303d9073617680110132030c23b8465086200a423681cd0a660fac8e741cd88ca006c04d80870132030c01681cd14ce24eca2a86e2839b3a6c061409b8186006c217802d049e093417682290022073429c8c1101363b0c1e9923b278a2cfc07941cd849a0bb41148011039a093c06180990036008c52e853b04f61d5c76183d3145e1082114c1cd018602642178228849b073412780c3013210bc21182298f82093452e41cd849e030c1bb83790452073421187b5122e27240dd83071e110736176801107a207341148379049e030c3da8b3b122e06ec68e41cd8186093c1a882ed00220f441e98379039a10821e9c47708ca10c4014846d06d2473c0b643d18452030c04c83d307a210441fa87570a7629b21e9c37903990f46114824f0186026421784210f6a09345364229818610bc12680c301320f4411488c687a302641bc890503760ddc4db8351049e030c68c83bd9a3a370459d8c5a86f315cc12780c3013209ec1de837914da15cc23a846d0d024f142b6896b07de06bc2a78ec11421) (q (ReplayFast.packedGroup 6 0xeb43ec8a1b081a4d0c0d68976812f00b401480c30f6610c42fa86030c120bcc7cb899b0dce171c2e58659041e26fc1e08a00805b02643c380c300521ecc521802d0f7a28ec0518431085e026c3638745012e13cc1d4409b813200a406187b314861ef451d87870dce1bac51a89f31912235445790e10136282c0608a37114a494c4e840c18f0e026401480c30f7a28ec37589f30dce28d41bd86030d9203040f783271311030606180290f6602643c38a430f7a28ec37589f30dce28d464488d521c2026c505847708da157c929867e81470cb419789f314160dec368809b11da236454b87090bea17f47d1409b8e420fa4218842d0d4a1d8c12889d0805b026401480c30f66290c23b846d0e0232bc51b866d1a9600b46b98099018612dc04bce9b145500b604c802901861c0c51687bd147614cc06240298186025c01688c70e8a1d2c01480990862006c2178c010d8e34fc00882ed0c9a02848888ce501523462016c029036621146b24029805a025c04c80c308ee1194218802908da1d344638145025628ec8e78ecf002241340f7402d805a101c00881b2805b025c0618431085e231c3a587450136028c363802d0a761bf438180c101d60f0c4fc84e9140503ae4a684e9127d03064fd83c3128500b6463802d0dfa1c0c06081a51bcd00b601680eb0e065182075c0c3012e1d143a58431085e1b1c051c30f002100b604d809701861d2c00d842f005a14ec08d409b8186025c3a2874b086210bc19686c70e060d7437e8a690db211d4232934f2135025e06184650036025c043809b065a1bac9a78ddd03ed026e061801b012e026404d80a314861bfc05f80eb01f24b8c0e688c716761dbc1b08d3b07961cba07cc0990136030c00d8465012e021c0518a43017e28ec39181b681d710bc21684d90132026c00d8465012e030c04380a314861c8c07c80eb146103e604c809b13e6030c00d8465012e02240518a43017e28ec1bd8723179e28d432081cd118e180c983817911ba0d7c46287850cd61a6205fc7230dbe48ba051c099013628c4061847508da1d740e480a3118e1d2437a8567017e03e20e4c75d0132026c518801b08ca025c043847508da1bd42b380bf01d61aac07cc0990186006c2328097010e072407c827b20ae0fb478d41c98132089c51840eb818602645e082268137026c07589fa836f2f040db40eb839203ac463824d018602643948301229903ae061801b012e1e1c3ab81b325c6088a04dc7af037e030c463824d01d61c8c3ac809b06020eb4061801b08ca025c04388c7049a1c8c5e087b1036e287a180c09907f656d204dc0c301360f841ee895f268627ba075c0c301d607da127c2330795067e1d68a1e81d7231c126819f01d5093600d809725c6088c0bc419f8186025c0df807f086210b438c872904aa067c1ba83ad061e2894206885b21c21a943b189cf0cd619b47f28a1a833f06fc503830f057a23bc3f880ae81d7030c3ac86df01d6280c1d69063143d03ae06186df08ca006c04b8301010d025e04b82ed0132030c00881b3118e05e40cf914d0e5203ac1268a31142a0eb44fd83b1128605b49a781dc849b030c04b82ed002206cc463809902f2067c8a687290132030c37a8e9b0ce6093411383b1075a093c27189f7269e24ea127c93f269e27e2113ca2d09c628aa075c0c3012e0bb400881b3118e02640bc8431033e453439487190f961b7c21680eb1486282c1f482270bea327495792bf13a219ac1274227948610c417985c7146e4b5c51a40eb812e067c17680110366231c04c81790186453439480eb044e093637a8e9b1426138c508422787620eb41d78097033e0bb400881b3118e02640bc80c3229a1c6439480eb037e0954113892b049a23fc1bf840d10b6438419cca07057b10c421686a50ec6272c335866d1fca2802126c1c31e22579c6e04227812e067c17680110366231c04c8179018630048a6872901d606fc12a87cb071a51340f5824d269e248c98482bd123e0c844a38a830c0a089c840424d833e030c0fbc6f51d3619ca075c0c305da00440d988c701321f2c36f8a31142a0eb44fd83b112864d3c07586f50ce5067e04b82ed002206cc46380990186008c23687b11bba1b9c37581f7033e2a144fd8a7f0702322446a88df115e1f641d68a1524a640e419089dd176e22940d183ed15022d7437b419f83ee030c04b82ed0022377437381b3118e05e439189930f6206fc126819f14ce29845cd83df07ba275c9298a10849b07dc0df824d013205b4184c1dd024205ba126c1f70186025c17680111bba1bac37381b3118e02640bc872313261ec400d802d01ea076c6398a8b1d7a25344a3892f07422e6a0cfc0c3012e0bb40088ddd0dd61b9c36481b3118e05e439189930f62006c011802d080209343c2866b220e067c07a830918e617644a6894712560ce478a43098046030c39184010f0a441c04c95250341067e00d802d0612067c0b8424d83ee030c04b82ed0022377437581b3118e05e439189930f62006c0168565049a4d0c1a3817101e603046824347803600b4184c1c32395093600d802d01ea2aa44a684e5127d07de061809705da00440d988c7013205e439189930f6228c451d84ef145506ce04c80c3014607dc0e641798132030c6008b3a812f026406181b3118e300404b8b3b1a76) (ReplayFast.packedGroup 6 0x3d8425d8e90819712dc25c8e8c8007034400180ca818b135c2f140c3818a2aec08d80c328ea2b2a061c11b076a2b0c1c38a65078e0c1c0618aea82372b3483183af159503160628acd20c62b2c1d883ad15622b0c9848ab306163ddc3cc87ab08122bac5738a59017e058c8b740c58846046c09487570dd609cc85487531596058c0624129a8ea046c3ab84230d6a2c7208dc01b1212195432e83c715ce046c7bb879115d60b9c1fa93490e46126c742847f241a158456d411b861a0bf4559908f157903fe1c4820f28e503e607c80ff014e3c440508e3481ff3c2407cc0a50156391c075ce711ebd03161ce8ab107620efc1dd8b1d159a2ba455d884d26120e1c98087230e8e07ac5598ae515d6031415f8313157a03ac1e38ae681d71e44486909712f903168d090a881872b9c3c88f768183006c11d82410061028e00d83ff2b35026e01a95aa813310ac27f915c812f06142bd90b4805f0154121402d814a391a014c35b22f9008e1ae8369083d006e00d802f0bea00b44638099018610c421686971dfe00446ee822b0dce431c1a9401b805e17d401680290186006c01194551bae01c2017c02f005a00a404c80c3014603044f98a3501360e6ca2a8a2b120628a482281ef012e262204dc099018200b446380291dfe28ec04d81cb14550306051802f005a231c01480c30f560c3c00880c11fe6377436f8a0312f20c941ba83e114a23b4c53b86fb01fe03140758a9f01f2279c929819e81f308b4337883c81d710c4216879a818b00b446387ab018600a401780a301823fcc18780111bba1b7c4bc8a95140611b4011809d013210c42168b0b133e07c47a586211fce279c19080911c710306187802d118e1e64014809901863bfc54e8a07073651545368a55122e411404b89a2814700b446380290132030c00d80230dce028c0088ddd1dfe5154843806e8147030c3738099086207bc187830713620834705409b845200a204bc1f1037900be06186eb065a377401688c7005202646898efe805b030c01487bd005e026c375811b01f200b404b83810f0e028c1f180c1081a06d40dc80eb018a1b3c3368f008237174421885f51daa0d4c10785ca8183216c870885f11b200b41f18097070200bc3c387090d460c42051c09b005a025c1c0802901861ecc3c3830f0146030446f87d9081a06d40dc8955269e245a060c097005e00a406187b30bfa00b41c087870e121b3c0f68a6c8147030c01680290f660f7c12a925313d5026e04b802f005a00a406187b30f0e026c50385fd061e0eb451280c107c2028a060d2ef11be1f641d68a25070210340d680a3a68625fa04dc0c30052026c04c81ef05da11b423b87b3005e174433c824f0e5d026e01683e30136028c04b86d1005a0e0401787870cda17f478040a3805a025c1c0802f0052030c3d9878713de17f405183390d461c2446f87d9081a06b49a1895e81470e0447688f111b21f64384840d0d9e06d40dc89f712563adc47f409b805a0f8c04b802f00521e1c39083ad057a0e0447688f111b21f641d6840d076206e42fe892b11fe1c2475b82a4812f00b401480c30f7a025c501819f005a00a406187bd005e0c3c2e88787086210bc197872924a6279c04d86c70dce0d4c5cc8a94812f00a406187b30f7a2aac017866d005a0c3c3c38431085e0cb43758097143e1ca4363809b86d20e9a04bc3e30e421d8c47887d901460df44cf9309075e270a017c02d0052030c3d987bd0f0e10c4216802f15562a7c18783e305e6026c38c8729143e0eb45288a030c2a267c1be8097014710341d881b9129a4d3c489409b8052030c3de802f153e1c04218842f0136280c19686eb0d8d026e01480c30f7a00bc54f8701005a10c421783ad143e0cbc3639253005e00a406187bd0dce2a54016830f153e1ecc555809908ee11b433f89e70abe19c45858321133e07c479c409790b64384a3487632572279a017c02d0052030c3d98787012e028c04d80c101f2046c0178a07130a0f8c09489ff12fa2e6c46a81ad21c2257c19c93430e4227ba094c01b004638da017c701023603e4016838101861e1c218842f0da20eb401786e700222cec36385cd0e5207ac6068986805f1e1c97788d71082046c06080f9005a00a4061809908ca00bc00d82210252022419181f327da3cc46e683c10786528449185391e6904a607c802d0f0e0eb43688381018604a49298987064e2862094c02f0036088438080c301320c8469d82f48237030401480c30f6611dc236855f0c2a19fc01680c324a627d41d68a0e81f30c3c01640c1805a0c3c01480c30f6600b438086eb086210bc19686c70e5209541c087870182235446f90e10fb2103438086eb086210bc19686c70e52095438c842d036a06e40d680f9269e245c3528763257223f207cc71912aa23d448d86a50716040c80c892681d704a436e88f4818b02640618257269e094a060c0c30e021bac218842f065a1b1c3a2802d07021e1c00d8023260e1c24367904314c2183430780728137025c01683810052030c3d9878715460c3c1f1809b14020304206885f11b21c2436781ed14c5028e04b802d070200a406187b30f0e0bcc551830f07c6026c50086eb0146237c3ec840d018306d40dc8949269e2442051c78708624c1c3848a910d9e171c531874d1d35026e1c092ef11be)))) (q (q (ReplayFast.packedGroup 6 0x23c9cb802d009e12342fc849b0c1e37ec6e98dad096e00fc280814b086a4de4432858110e238141c484408c2b37d46d645f9805a023c2fc93968c1f029c303860dab5a3db22fcc04f0bf237ec6fe8dad0296277a2fcc04f014e3db47b7893d13bd084e0ae84070e7644fc42b8212805b023c9d985f9105237840168f088bf3023c9d982c30c1a17e40b18b6d012f025c053860e812f3dbc76680971eed1836240808f27660b0c31b849b064a48942c680150572269c25786630c1a185c2928fcf148236ec70245f98bd6023c9cb85f9050e12bc303860f8bee37f2303c0a705523cca2fcc5f924e637f22fcc03d24e6374c6d6833b0162050c25d93530fee033a2fbcdad1c0a025e28280968bd7366c0538e8e839714141f641ad839606b22f3c5f50bcd10362158dd31b36362c01d80b10746078c148840c8bcf362c2f2d0151c9d178e6d68ccf19a610ec31b8481064a437c0b19225098212fc878905b0e8e0e8c50686c72076114a2edc14b1b5917363b487c48b97333c669959f1b164d4c6fe43a186520e822ddce3d1c9e16e601f85b7896e4c2a2d4c6370622152c393872d0cbe183c33c45a18f522d9a113c04108b201ec0288329044d167e22c948d1e1116760ac95ca8b0b34fc12b43dda4b2095a016cd3d07ba3ccc92c802c87bb01fc0f5825700590e061ee83808adb12f48948867232e16b4599873502ba149a2b3c485097a00f494a81370a3638f4717833b01621596067928d27f1146e242851b068d158631b8e211b3601f424f84850a360c422afcec922b23d222adcd3703ad154692f93528a9f40547c54549a8e215222a5c5130b5212c40184549916a144c35785ca8a7f02e4289452d8e461ecc3aa45258cfa41dc17045118a2245ca0dac327036a1d5202dc1e7009601f402d9585044208d406c80dd07c9080e468849f195e012c03e805b0a4a080c1a0801b046a036405c80b701ba0f9436392c30bce2f2a292c2210a4643dc7cc4523844243dc5f3451f9622180c58a451b893e01f40289369222a010494a82dd02d649f40c485a9006212c405d451785163db2288c365210641da281c28b1c8d13ce143828b1ee63784278c485245113be84a913a89d704849b844e98566099c02285ff292e0d7494044e582b23aba271d59f0d66567c1a3927d0d6e144a21ec1210879138626092c0899312dc2d78432898f0acc31b85ff04ce1aa43598caf263a1d54a2343d389020f4a261d39f0e920e32253c5010a4911fe31c936c88e3164491f83e908e2070c88b40c181822e0a23bc4011fd911d60588143019d11b60b18d371b19119615c84ae887b06f443181632bda062c8e143898ede0e22218c7430f8d10be31b8ed6885b1dec33f44259efa414479a440d809e0fb4205c7d308be4fea1fdc041090a4bda1f6c1430162078c1d187d1101245921f5c175074604f4acb43e98e9a32ec5b643e7824255b464b43e5aaf24c4a1f1c4cf0b3d0f7624d83dc839b052c0e642ef85de30b21f0c40126290f7e1e58b64833b0084029819d04350f76288863f06210da61b78369032e443a12bc49f0c6e072c657825687b3201c418959687a718dc91e41b78c6e06dc24f8cae87a30b2488143cb880a10247bb4359808201ec97d849d234201448b582e322f60d6411c835100dd0f1e72592271cd90f0e88a916b25fa50940cd43bd8a12127418843bb888e2e821d8c03b11cd0ea671d806b1e610e8626e8c8a873b1cfc88c439b8df21bec21e438d89360c9c1c043898ba22e021c2c04100a240349b44381893632bc80d831084270a7419d873b07b1006e00d821286fb006c6d9437b803619421bcc01b16590dde00d852c86db006c8ff435380362bba088c01b02210d4600d8afc81cf006c073434f80364eda11ac01b04690d1e00d90228673006c74240658036019210cc01b04310cbe00d94d08657006c930432980364402193c01b0e490c9600d93468643006c7f54311803611fa06fc01b01bd082e00d820a8063006c018430b8ede1652180c2450d850bd616282d085e70b4475e42bf9eae066c04e42bd84ce0acc02285c11d66533407291dc80d3099c03582b30b824cb418e806920090a960ac825284f721b43ea827385224712136d3f71a5d095e00d84812046179415c934084ab006c13a863700863a1424d801d004e01bc08e812529fe36bcaa242538b660aa435842518b665212127d03110e247d42818546849b4e04219411b807e0a5408d424384ce2be2120c505229d08ee25e8522846f140422d957a845b20bc9b7422b8746078c92b4229816247ba113c01b093e4bf402880412492027c03d90511d0a066c1ad836f020a06dc73b422388b653da0fbc03b03ed07e601f81f7867621420f9c33b03e3050c42841ef89624fc20f6c7fb000506de00d8637090a408c24f807b1d0a06dc2f285db166648fc98f8b80839b18c428083a3101e22120e5c637093e368c65785db036d072614881f8835b06b490741bd8a124ce20dcc15f04d906de00d8637093e01f42408b7124a906d6357851283670cec6e941ad893e18dc75982db056609a433f831b0e461ed484641a586520cac3e7419f86ea10320bcc2370c1e420a0a2c7fb29d504b623c8afe82571bc484a41298dda46fa08dc62f03c6409c43688650faa208c09687ce81a304f463340cb8196) (q (ReplayFast.packedGroup 6 0x13cc2428041252a415c0448137050e07ca0fccf331d1e091c76641f780760cec0fd881d019d07ce22c81f703e61c2c72241f383f2110430681f31c52564471641f39bea07cc71d460d9c36564470f44419e9638cc0f98e2483f307e472841f7809e10ac220860d1d1e07dc766460d885611043038e9f1d9207dc74546079e963a9c0f98ede8bcf3d1c7b68ea303e63b6a2ddcdfd22b236b2279c4f3272d158619a80ed08a64632279c02d09e615846f085859ba6159e74f8dfe8ac3140c7308e471c7a397415182508a07029c3038f331eda09447b844f3805a18dc240843b0572198c27980430242058c2298077231a03fc07644f3a72e17e401c84f31cc2391c71e8e2104920a742d98eba89e7029c30385eb1e663dc40ac840b8b661ac21f6c65d064e42321c8c29311ed0dce0f180d283e30a7419d803b03e107de6fa82471e8d07ce14481f681ef38f47108503007638f47238e2f03e63882016c0f70b8209bc73c932f005a0accaf7932d063a0b6415e402d81ee09bc2e0932f1cf241440f5802d0bea0fb412b849f013e49640289039241202747ab8a8305fe0dcc1cc83910716131463981710a6e032c5be8b4b16c62c3436887ab18190fb607b826f005a39e42e0932f2b3e41449cb83ed1d7e4ef48d48335050e362c01c82f99c8e38bc1d182d1028e0be4a2543ed81ee09bc0168e790b824cbcacf9051272e362c7238e2107430a34939433d87464c8460540f781ee01ac9c9802d0bcd0cde028804307410cce25e833b1cb2033a13ecebd015636b20c8c0ab051a3c6c87d8e8081ef18dc0c8807b090a010407b849f044e445428d809f00a24bf46578329191609dc95e85a881ef03dc0c88485008202241439295026e00b471e8e2f1c6a393c723803f10a20cec71091a11cba14042dd419181ee00b40c88257093e014481c8f57058a0ae46d2816d04fa3ccc7668f5f1bc200fc168427d85160c3c1868b21160609dc20e4257a316391a0c8c0f7032201f424f825700a20d8c1af809d0672066a0c8c02d1c8e46240c841f99c4638fc0fc8e3081ef03dc016807f090a415c22c851b0ac2393c2b38e5c81ef00b431b827d066e393c016863704fa0cdc6c580f706650cde021807d093e014488b8caf06522daca5143339c8e460472e40f7824200b431b84810322058c19982571c8e339c71e8e4f1c5e0a7c5b6803f028e33643588e670fc61f7c2d6840710aa21a432f84350e6a12d407b427d805a09f4554833d066e393a19ecaa902de18dc320849f26ba445c65782b903120cf41f6829709e50fb62628b03164a0c34065433d89ba2cc4683892519e10cde6c58e3d1c5e388472e80d708ae0cec05884bd215509f6016827d0b0a393a13ec02d03221674240863705720a5c33185ad0d61064666782571b1500b601685c104de39e49978191056657bc996831d07e20af20c8c02d20a2023c9cb826f071217049978e79207618dc13e8ebf003a4ef48d4805500a60cd41a18341050e0dc419b833d1bc236b46fd82c722b2052c8818dfd080e0e040c88e0508ce233219ec0a70c190cde31b848107a60c9404b427d805a414404793970bd600f413e8aa9246e36b45978dfa84fb00b4828826f008a170431b848107a6197c04b874f064a093e00e802724124b2c11042478076078c1d1829107da02c4205422f931a4e820e5c98d0869060e6cf93a08167010ca87402d805a4e4c127802d0bee02cc788817f81523d7a059c6370856013c2428041039602241439295026e02cc7b68f091d9a14041d18f031122460a059c03f009e123421580a90ada346c68b8f191d7a0cf419b81e3058e14041d195a123b23fdc13e928b109e18d4319817f030620cc78d845d0fa2126c79180b30ede223c5c087d70ba2091c11741cb808202241439295026e01ec8d08325039615422fbcf3301523bea0e5c03f0676072c2b6c0a910a23af22a8ce8f01523a02127c02d272600b4027842b049e121482b845908833a5c79d803b0bed093e0168459090a415c1278e8b04ab3b246fa8f46849f00b4242804101120a1c82b845912a601ec31b803f049e0cec12a84bd0882126c18884fd0ada21cc5aa91f126f1110601f804f0856523c1f685511db909567b688511db5093e016848500820224143905712a601ec21d86371d1e3a8c73a83a3058e078c7818ff72516213c0b98ea508ba126c75683110ede163c903850f0ad6169c08891c283973dbc0e58ecc805b013c0168255088218646e98dc11bf637ac01f829102ae12dc2db89df086a117c6fe886510d6093c814876f16f2381230cc5f50c3231b2220c4411bd6110412a8627852e3e1c79d8ed11fa6057c22b8f030fb917de7c38f3b1d2e3cac7684441805a11040d182ed0bea190433580af0fe6232434e4441888200b212ac5f704aa183e6368dea84ab17dc01682ed002217d4307861919a6370412a8dfd0c4704c46d64619811e40522fbc02d05da0044047861902c617dc6a0827504aa010c0908d37225a477487981d68bef00b430c808f0bea405466985f708da37f230ec3a31b5917de176801102c6023c2fa901519a62db42fb4619805a183c6f584810c6e1864192922520b6005400e915f1e763a5c7e98345067627b230ccf891d2e3714768460f805a023c22085f9881a36b2220c08f0fb50e2641487f4805b) (ReplayFast.packedGroup 6 0x3b7c7e3833b080e440c1638e60859b3a3c13ecdf51d9907ee7278fd31ebe3e447c38ed1058e07ea128c63722c6177c24b805704a2143c2c7842f0ede08fc8068b810386330c2b542518c6e458c24b85490cbe1d0c2a58513095a018211dc05f090a4a5409b905708b200b47a18ed91f4a3a8419d80b1007612e42b241a5a32e225c11d41919eee3db4af18f6e81a73ecc7e395e31f75017e06981a50bbe017c23293970322094413e8e3c84a309447b8825f814e3982128c2a90816051c71780a71d9906466ff8de10d2e381202fc0d3034a177c17680110322017c128825f0b3a0a5c18082cd1cc10c0601c80830fbe21a49d0840b1d150b367dd8edf030a4daa12fcdd31bfe11046cd42519bd63b4474b8f89052e4e8c87d41a581a6177c0d28d8b1c7a398472e8e4f03e70aa412841a581a6177c02b81a503e6140c12f427d814e3cca12fc0d300ae177c0d2939683e7374c6ff8de11bf637ac01f85b304920a7425b8437203a1154432886b00163fec8148dad029614049c3921e834b0ea46e98dff1bd616cc0f1829108aa407c122833b1d7e366a02fc49700ae18dc19c9225004a005401381a5023e062c02f41a5a2be32bc472954529fe4dea0c8c4970c6e32bc02b80430242058c75f915f04be49b4012802b016e16aa069c02d016a00b40c8802d1e8637dc7d48f830b66078c0698ea1060213aa0c8c5f51bee42ec7c140d7a10619ea05ad1551ed101666578058805b064482880b5093e035c016843b008a01ac197805105a60b320c8c1a5016a00b421d8385016a127c028809d02e63d5c0d2809f00fa035c01682d30722120419c8347033613f41ad836304f202cc0c881f3015609f46e98dff1bd6366c86a824905124eac45f41f383e63cca0c8cdc11e12064475e439187220e7c0558584873f3ccc7b88de11eda3d7c1cdc29302aa102a1c8cefb1e3a3c2474f8f10870b114c1c242cd88a617b2125c0511eae0d6c082827923b9069603580b581ae00b421d80b520a2095c1598267063a0c8c07e8d1d19a6029467340fd84ce01140ce8d80816b035c21580fd090202d412b8041252a02248d08137050e03dc02785f70aa207e419d803b0ad902d606b802d2726061c0bd8291016a38d46c581530816393a05ac0d7272605ec0168291030e183c2d981a51b82092c05e80b4854b013c0be887c8497035c9c9802d02f60a4430781870b6617e40d2d1270d6103f606b802d01fa26ec12b84850082022414381a51c7a391c74f8e4e834b17dc0f181a501523d7c2d9901f067602d20d2cf0925da3c4207ec0d7005a4e4c0c38391017a05ec07e8d8b0b96393a07ec0d701fa183a0bdc2a51ba503f606b802d030e172c6e080b5a436219443885470baa4e34246839b007e013c21581a51ff621b43ea829103c60fac22a87cf0496129407e80b5059a0e7c0bd8ff68b970aa4a63840a8723176463985cb1c7a39746c58e4f0b660e422e5c60f0b9637ec1298f468b9748e4436886f103e1f942e580a51ba616cc0e445cb9df636446e0456187464a2a17cc0a91ed9095e1c48256854b38f40528efa81af035c82882a5093e0cbc028959f207235046848cd3058a18a2152c5eb054a178c72380d720a24e5c2e58039008a00b421d82a324e6388409081630ac20be22f1c5cb014e035c82882a5272e00e476681470c4d172e06b90510b96366c6c585eb054a37841638045005a10ec6d683a3028602c47fc8dfd0672489400e905b292e273412d82e08b97035c8288d8b0bd60a946f082c7009e12346d685e31bfa172c0c288790fda02522f5c0d720a2131c9cb86331cba391c8c085ea8c67035c82884c7272e17ac06b84c7014e3db40af80391d9a189e14b95e88bd7035c8288d8b098e37841638dfb0bd6381430ccdad0c0f0e8c0fd45eb81ae131c8288de11b164e5c6fd86070bd60a2c09082c71b5a0e8c0a586191bfa08fe2c7823e8c333fe4005928a8c0f035c82886148b77127c22eccaf2b3d103614b95ac854b035c016843b09d2099c275423f893618dc76b876f170208fc8a382e084e312f49bb41fb8516052c22e95a1109d07ce6f08ecd1ede33f474740d783e6035c242845920ae146a06bc1f3093e014481c82c504e200b421d855f0b0a10342ce80d70c0e07ec16882a48b0b16146f5455f9ebe37843148ecc881b114ca3f433d828e102a138c06b03e700b431b81f3272609c419e43a9852e189c85d95c70072102caf48ec884e3048402182ed002210ec229906d00ee4634029824504e210341d4926d02c6186488494ff063e0a1c2af85bb1bf5157e2af8f471db600dc0a395e88abf057c2af803708ae1f7443893532bd23b72314c03905a1103624d8caf04be239424d82d9081916ae09080431a6e075c1a983e1248510362d29076828b0cec6c880d3028a1f7a1d4cd8b1c9e39843618e3c867b10340f99393005a16ac19e8d871b0611046c4433d85da035cadb833d075248dc70d433d8526102c0418e1f1c5a1f8c0f187d5067918666698d2b0c1b35043618d6289e737fc85d8f8a881b07cc9c9840d0b3a17e2206c1f327261032220c5b306760a44a1d4091ab420244acb440d809e00b421581fb08820a94206829709e50a966d68ec9054a3b42279c04f0856103493982471e7511067a582471dbd07ee7538e8b1d2e094c6cd41f3805a))) (q (ReplayFast.packedGroup 6 0x17c24b8637195e0d04017802b253a3afa017c341065a4a741a1804b03fe5434104811d2a22198c23580b706da0f82015c27900be0cb4015944f0682125c31b8caf01660dc40c385e917cd00ae02f8279065a0d0424b8637195e0b7401580b706e24b0ca8685e9005d0b7603e805f04f20d0419684970c6e32bc94e804b006227f416e81ff05fd09e624b8637020609e41ab83eb087609e431b849707d6040c02b8fed04ad09e602f84970c6e32bc220825b04d64cec6bd8057009609e2220c04b2a5a088401581e501da541c94f443b8242075c217c4132a720fd498a4403aa7219fa1fec39b030d0fae20083fd0cfd0ea61f583a91c190fae0af81471ddd0e5e6bc8b4716a20ecc5a24279816e46bc08e948b022508aeae385db1bf506962a78dfe8207017c263816d04560694081422b892e07a20d2c1a500be0acc13c822b0cc109e653490a9279d040e0d28c73092e18dc65782ed0022017c15984ab04f21714022805704ce349410d83e507d60dc42018103020e113c262831d0cee416c1cb8595160237f47c492371d49100e8a5805e87d7017c1338057008a46ea1f2c05f066f099c995427980be0acc133821c834b125c0f4805f0096125c31b8caf05da00441598337034a0f941a0912720b64a7410c9449125a24841d78931205a1ed484e89d504f10f9602f82b305da004424b8637195e0cdc02580ed18424fd494f41a580be0acc1768011092e18dc657833700964934a66846b224e01ac94e82dd13fa00c40cc8197020606941f28b4329162b740ff839b09e50f86a598112879f009c10d43c98ede163c3e543a9829636e21d3c2d9262a1dc4430439b8736147a1cfcb8b0f222e3a1cdc6090c0a2e4a1cbc4970c6e32bc01580270702119c32b8775277106a6479894b123224744988609035232e21c8c4970cf211142b843378096007c01580b704b2086c1a0837129fe45b216ec04b13fa09e20f4c05f056607a213cc371235e48820fbc1f717f22eac62583b518c9094e642878d111a1e74643424b8496094c62b83c118fd094e1e783c9188d092e5fb8c1d078a3012115c2b30b8a083c84a8322844f4f2c9f9913883ef100c6208bf883d30b6498a83f5063d069624b8637195e069416c83e0834b51bc94e904082f712dc126415582ba069209dca8b28c60e9a07bc63711a245e206dc15d04e10016002809480bf00b402f806b01ee01fc2428227252a48a49248941068e146c0b0828702e6055406d8efb1e8e3b249ef8f3a81b7127c97e936905ba01ac162924902e6058409b807f12820104028807d027652dc645824b0ac62dbc13c83970ab2326c0f4803101b622a209dced904563e9207bc0f704a602ac129805f00d63ccc14980f700be01ac766825302763ccc0bd85df1ee2102c0fb425384a605ec02f807d067203dc0d194b70bbe333c19b8d9b0086092e028806b093e027c12582be866f36b403e83391bfa05dc6d38deb09fa435417ac8090ff61e82129c25301ee02ac0fb825301ee05ec2ef805f00d63dc4799839b1ed9094e0fb80f71ba610bc6fd41f781ee37ac055805f03e701ac7af40f783e605ec02f807d067201ac24f802d222e03dc0b989411a4e341c6be8d5d21f633c20f9c05f00d607cc77d8f331ba63d1c93e8ec91e920a3479d81490072094a0f9c17b0bbe017c0f981f70ace0a7c17a95911e390bd614f803f0bbe49f474f8fb31dbe3eec0a48253a902020a0fbc05f1bd600dc028849f20720bd476841f38bbe01ac7b88de11eda3b347af814904a505ee0168f4300be37dc01b8051093e40e417a8ed881ef01f4a5b805100d6127c07b911682ab4da416e806b044e146c24f92fd00821214028807d0c6e32bc6458337199616a207bcda70ac6120431b8c9b239e0ae49a5405f80be05ec9c9843b072205ec0aa807b067207cc0fb85df00be0e7c9c989bb234216cc07b80a90aa23dbc2cf93ab03910e7e9c98e2f01523b321c8c17b27260e7c0f9417b80be449c0bd41b19bfe1c1c702417b872207cc0fb81550bbe017c1d4817b03620a5c1f5840b1cc10fae22b87dd1ff61f8c3ea840b07d63b7a0d8c3391bfe362c6d685b302ea069ca38833907560e8c14889ab12c21964872930128b206c40de8ca0875307cc1d494571ba50ea61c881f70752362c2ef82531cc10ea602f81f703e60e442ef8187014a36b46fe948d101221a490d41f383ee177c02f8f1d1c6a3bec75e81f327263c24124829d1e2200fc2d981e326320b1c1d193bb103107ce02f912700be370478881f71df6177c1298f1c82ab07cc0aa939307520be472e43a982aa4e4c02f83a9087717dc71e43a983e605540ab848503ee18dc03d916309fa16e41d4415583e60f7c1d481f30876055401c80a51c5e14042db443b875207cc6e9842f9b5a00fcaa643df9cba02946fd43a983e60e449c9839f8a9a3d7a1c8c05f070b183c72741f380be3c440f9805f27263c2477d81f70bbe3a7c78e41f380be370478c8f1103ee177c78e81f31df50b362d3844e84a32d7ca2941f783ee017c0168e5b1ed202a478b423b884616641ef41fb805a02d20fbd39300be00b472d8df7014a3c5a02fc05f090a01040448287252a04dc82b8459272601ec11d85df04a207ec0fb8f471d16378c76441f7859a3ecc76d8ea31eda16cc05884bb03ed0b361668e9f1d4e) (q (ReplayFast.packedGroup 6 0x5c402b805f008a125c31b806f04d6083408483210216113c1c180b68227081432d86590b9a044a0dac4c51075044e24b8057009601146cb803103de4a42084c4c5155224844988939060a032a079c011128234fc6ab828b2bed039602b805f008a006c079810901ca083c037410981e6017c00d8103092e015c02285c50c6e141c08381212a7a350c92281c4820f011420e9145290503ce02b805f008a006c08180f3041e081c0378ebf046a01f412b40f380be006c0838045092e05b409081090cae044c84f832720860094079411380be011424b80570096041c00d816d04f2040c75f81090cae1cd482f8121026e16b41e487430226009429f92908227011407984b5272e044c6fd948f0499044e14b8cd48213015c083863700be006c0848497067e07da084c20d1d7e05b2083c05f0036125c02285c51a86048408386370055041e31b8659067e04066d2839681b31f3418587c6805f1354089401781b2005ca78402b867e0f3200dc02b02de015c015805f00361984017813b14d100be00d805f020600bc24b863705ee09ac19f83cd06ea108a00dc05700be01140158637020e04ec1048a6900de040400d410780be015c022802f0056040c24b863705ee09ac08383b315520cfc0848929125a0eb449841098cba017c0fe849704164a4425881b50176332c084834f03ae095a17bc49700ae012c02f8045005e00ac081806f06a62f9413c839a82770114135838b00dd041e211842f175900be081849700be18dc657802f008a015c1df825b00da410446d8107078204ec9d99104827700bc081802b00be01141df839500da015c82083c1078a1d245348be1079242f40b78637092e1d0c02f80450276015c55483cd03fa0bda1e2c6370cbe1984322846b217a082a1e0c8db04ad0efe02f8045005e125c31b8caf0056040c3608353023e0efc88280132ab10efe015816f00be011424b8637195e040c015802f06a609e41df874917c20e6e554839b04bd0efe02b86c1092e18dc65786450766296400d87c7217a1dc40308ffc876718dc24b83af95520cfc1cb435398e605c41a98537072300a4af94353898a032c5bd8b0d0c0a3dc2017c4970c6e32bc015810300be0d4c3a4804500ae01bc135825b072209e40b7802f075e432c3da9314875f1d2431b802f03be432c3d99314872318dc24b835300be011402b806f04d632bc08183910f6a0ebc20e439184ae096c1358057092e02749238f57065e4af4a868c330b2a3f7433b935686a7125c31b8caf0056040c02f939f0cbe1984235804500ae01bc038826b04b6082c1a982790a4a0e0c1c8816f03b10e4631b805f04d6096c2928383072205bc0eb43918f7642fc33f438387d640fa1a9c05f03fa015c10580451b2e096c13584970c6e0d4c1c1839117421ee41d7c3f10cfd0e4631b8caf00be1f243b882572a1a042404e43838f9a1f143b88ba086a7125c31b8caf15e616541a9876f07210dd6217841e86af13946d0815d1c110cc61988de085ff0bfc6348c35077e313219fca8b28c6416a196c32d196a1eac63f433183223d7a196c7a50f461e7463e42ff96ea2d5c1dc8b4885bb076493c81de811b2c3c5c68b8b171e02343a08b38838f46b40c58b1e833f43fc06e418b85163dda0c3c0392959034e7728fb915ea381205bc8e304ad012e3818ad48057017c02586370056015c0c38ebf01a6036405b40d3830e18dc24b818b07d604840818357085e077402b8ebf0056068c0e3832d033e164c3bd867f058a034c2af419f8c6e125c83b844507b60d7c65780bd00be12ac0f587870ee219fc16283f705ba2b8c1c186df0d92067c17f8331077231dc56884e718f50cc65608c4309ce311217fcc5d1592139c62f419f861e067c17f83b318aa31442738ac6833f0dd40cf885d067d0bfe55f8c3909ce30da16ec2dd0172069c10582ff06620ebc3018acf09da31e21d7cc49076a318a198c3c1075e30fc3018c3c85ff157c1878c070c0630220d3c1a705fe43ac18786031471034e34b80d2865b18dc24b818b07d6040c02b8fed04bf3dc412f8dfe85bb10c492087c6838f015c836816c8317015c02f802b0c6e012c0c580d901c202dc037418b80be040c31b8187031607160258497195e09e402b8ebf20da096c2928445244254346bd8e7a8317017c02584970c6e32bc0c382790056416c0908057026e040c0b981c7038a3afca9e906d04b60b842929315207e1114079899d096a35ec821818b0f021f3439a939705ba0cb4105833121d60d0e183830f05fa2fb2198c3310a2e523c2938891112a3fec434813327c236b2198cbfd156e13d45ff432d834e0bfc875860305fa279217fc60314390b7616e803103c23eec7b88edf1f663984145856085bb3dc473082c711f509e6198959e830f05b401540dd81ba3f4463540dd81ba0f141dc8c6081bb30ec1d98c4681ab30ac61783b91851006e32f866108d6006a069cee51f2218a4702409f813e48aa059cdff01a63e2a015c4970c6e32bc02f84ab04f20cb41a1802b06ce41dc1f594ef030e02e406e80d50d8e1ddc33f83f103ae015c1a180b3254208243348445268215c42ca8d8e830f017c13c84970c6e015c01583eb29de012c05b8ebf0167369405940b783fe0824018846b0cc502cea2783fc805f07640eb87c10a5a100a015c279065a) (ReplayFast.packedGroup 6 0x35e016801b1a9a018410587470212146406b81fb1f9e420c170867a83f700b400d8d4d00c2082c3a381090a32017c0d081fb09d613a2105c05f005a006c6a681090416016602c820f893e18dc657959f0845016624f863705660b6c02c420b805a006c05a820b0936042400d805f0c6e0acc2838caf008a099c263802f205a19f487b821a82f318dc2de85c50cae0e0452786090bfa262c0bc8a4a841700b400d80b50212017c31b82b304ce131c0fd922d043a141c81641fb80be099c02282b3021200b400d8d4d00c2035c9a4902d043643dc33d8d4f005d06860bc83150cf5042602f9051021200b400d805f03420ce47d7942908a6289c3d58a4e834304240d0802d00363534030805f03f60114107807d24fa014410594e51f5208d466582d32a1908d624d8be70a4643dc1f6821e841f00b400d81fb0169082e842907f0dbe08743aa865d06f907ee0d0802d0036017c159806b04ce44bc10e90f7210a2f9c012410980be4144016801b1a9a0184084907f0c6e083c0fd807d093e0ddc1058fae841f00b400d8d4d00c2042483f805f0c6e07ec24f8faf041611742cb420b840e32da0fdc02d003602d4084826700bd069e17882ef17a904260d0802d00363534030805f0c6e07a40d3810900fa127c0fd8faf040e275433c85ef0d5a1aec3aa8377196d081e9a4840107fe40ca0fdc49f00be00b400d8d4d00c2421485b93bd06b60afa084c63700be06840f4810883df011484290b7277a0e6403741e9890a468a0d3c02d0036353402f86370b760426084932b00bd0686016801b1a9a018402f86370b7a171432b81a109360e0403e81a702f219f411982670a49069e31b802d00363534030865700be16f42e281a1070201f40d381e90169068602f801b005a353403081ef0cae068431b849f068e144469041ef805a006c6a6806100be196489d41e9803600b46a6927500c106a69de953c820305b408040e581ca02d20d3c63700f612141c041a1a0a202d20ccc045262d035e1b283f507e2035a04fc507195e106404f40c1818243dc05c9268820b014404e8f5700fa01141ad836f020a0db40fe91dc83174214229904717ca3d52030c05f20a201820b4c49f0c6e1172030c05f008a006c01680611a9e114c98b406180c2042600d81fa81fb0a2c14b8dde81cb414402f40b78b2643fc12540618036017c31b82b3288e198465785bd008a099c191802f0cfa43dc2f78bc704360dac2298013254100be02f82b3003603f2012cdf9202a3e1200dc5df005a006c017833900fa009400893ad1281009600d802f0672017c072874d092e418c3a3874f00f6009403e850900ae012c25586c709a64acc29d8533097e15a403090e3194229a41e682b304ad018631b8497005e015c025801b01ca1d1c3a7805f09561b1c2698509067200949598533016e15a403080451ffa4a2403740e5803600bc19c807d0902017c8ef807b04ae006c240805f23be00bc19c807d00ae43c4a9e80e5047e070c43140e5a44a1634240805f23be0ce403d807d2852107c3d381c4805f017c022802f01ca0d8c1af836100220cbc6cb8d5d1a0e33942fd81a105c2256a072c0e5005e015c24b805f0c6e042428381068213039424b80570096017c022801b095604241e984af0b8a083441b8b3d0e39042602f849700ae0394017953d06e90396017816900fa01ec12b849700ae012c00d80e50e9e017c25587470d8e05a4831874d08f6009c012802f008a120431b953d28520424331818b0a7214cc1f384b314d21354110950d20ee111466b81a903d23f1a0c5ca41034e3f1a084c01b0e9a017ca149063004e015c32c8199041e062c0848a4083173ddc0c5830f135d07a6857840713e20edc50441a980f63ddc7498de502b242ba072c16900f601f40178257003606a402f83d30b8a01142c880e4835305a403d807d005e06a40e2cf770357395c70241a980be50a451e4199aa7a011475f926882d3125c02b804b00be006c24084ab0c6e473c8b181138a1a142c9f8865e805f125c02b804b00be011400d8481095618dc159939300d6099c6e885ff249a477c08981e9067e12bc18d81990b8a1d1c8e793490b324c6c3638025004e132c0b494ff24d204740174169808a009c10d94e3071605a40d581a91d7a051c6e541b596b2108c912841e8227120424b8637056649346578507095e1714210826509560d541c388371b4e00541e741098a720f32039d085208e0872032c07300ca57ec78d4103977a2eec3c48bb881e7047c00993f51ff9039608487cc816f0fac3bd857080e715e479140658afe15dc78c402b80561ebc2d0402b97161eac5b2401b80be414424b801b00be1714022810901ca015c02585ad020600b431b802b212a141c083953d083e02dc0e7811f03aa0194079950c80cb01142e2810900ae01cc0328aa90369019624b80570096019408993f4816f017c02b8107008a125c02582790b8a42542d6802d00de083410080f32a1a05bc55480b7211224848498928816f13140889397084e2abc5be84ed16ed00ae00d805f0b8a011408480e5005602da084cbe100ae417c037402b82de017c2e280572a7a0d2424b86370056125c31b8659075d02de072805f008a006c0818c7302e202dc0e2826b041a08040848350838b131429b80cb16fa2c343048f70816f))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c00a8481288e1984a5c86650b7a48c431d808d0252015c227408d8a7a074c2a2405b8062105402d845305660114133900909d649a202dc2b30062511c2078057223e012c0794031866e071400d8481002a016c1298a3d0dfe1e0c395877d138a0d9c32f86bd0d561aec10b820d040a0cac250805700623afc05d405b811a005402d401ba0a2006c0e280f7050e02da07bc0150cc201cc69480b305463dc206cd1a72a7903567018025814e399200dc01b004a0acc33085c515e20694229801505661984a03826717b502fe133802a804b414401282b3050e071405bc0b30d2e0cc2046d035031501ce34586971ee9009600a913b004a519c1a1806d802a017e399855e804b44ec03982531eee005417283428037414400a801b2a26412c02b802505660b9402f953d21fe164c20f83ef07e601b410480d5011a1f0c7e6408d82060bf4543406d808a07ac0378ebf039e254c046405f80360094159804500ae083410a90ff0b2654f40378ebf083e073c1f78953169900960228057002a006c82594470cc2012c2e2844b0b26017c13390ef01fe01b4012844f217a52cc8e5405f808a0054a89806f039e03cc1f7840f00be0ea40e3405f845633a200dc01b0dfa1bfc1298d6e8037006c02f82090b26067c82d83f90612076a02fc01500b60acc17290ff0b260cb47bb830d1071016e81a802d208e421402280570442173c3878717089e1abc1ad84da805b118c8c9401b802a19842e2801b005a03fc05b402d8e1e43fc2c9832d1eee0b940d38c0505f62fba00dc6610b7a511c00a9449064603fc00d81f707ee0c7a015c0f323b9006e10082651fc6096410881111729005631b805f0036005401685c12076353402d807d093e0974657809f017e00ac06c8749071a19746658371044a46a409d821c81b300b400d801500be170481d8d4d00b6027c01580d9035a127c3b78b810c6e3b5c05f8caf27ae03dc0148bcd17424ef408340f78ede09748da8ccb06e103663b7807d0c6e163c0c788cb0ea2130a015c09f002a016c00d802d1a9a18dc24f8caf036e017c0d6807d20764fa407e80d91e2e108c1e5859b01ee3ebc31b816d1b4a2c84015865d0dbe0e0207bc01500be006c0168d4d00b606b406c84230c6e027c05f849f195e06dc12e93e919960dc4028813b20b6040206cc05b24fa027a05fc49f05be10b204fc01500b6006c0168d4d0c6e127c657805f035a40ec2e080bf0a0e036407b87490e861f043df86c7013e10748a2838f070e087432e8347095212b445440f7802a017c00d802d1a9a016c0d685c101b218dc24f80bf0a0e32bc0db93d7013e10745d08b9f07264ef42ca819901ed027e31b80d9003600b46a6805b093e027c05f40d9802a016c05f805f003600b46a681ad041d02fe00a805b003600b46a68637093e32bc0db805f0b820364028826f02d202fc0ccd37f207105a600a805b003600b46a68637093e32bc0db805f02d207a42ca804517021f2c308931682d3036400a805b003600b46a68637093e32bc0db805f035a097403e93e90b82011413781e900ca3c5c2cb8207262a0b7c07e83cb180a19741f6832704424834113817118e608ea06cc05f002a016c24f8637003600b46a68caf036e09749eb819911a205a406c870d020a0dc20ccc05f002a4f5c31b805b093e32bc12e801b005a35342e0819900a20114137806f020a11dc81c837107324dfa0ccc01b005a06641298fae8333016c00a849f1702017c31b801b005a353465786110331016e00d802d00b618dc00a805f090248449f480b480b7005402f93e9005a006c02d80b483ff1cc419f41b7836e0f72039d03500e504a6381812883f7014490441e9865e567a0dac5bd08fd06863358c9882f301142214139851e2dca084c2910271039621491f281af0d942d240c1852a0a0a04ec49325c1016e02d805f002a1704159920f1d6648b41d3801500be3acc2e08269265e483c854802d0036353415e40618fc23a8202dc01500be4fa4016801b07ca02d202cc1d100ed00be6fb90151f050056016801b00b60054016801b1a9a018402c87b5005e017c31b849f11a232bc690867921ee0114acf8b590839016e01780e480b3005431b8059093e32bc02f805b005a006c6a688d12b3e5434028807d00c203040f4802f01fa01143a6809d020a0db40b681ff2bf1016e060805b00b2017c00a8637005a006c6a680610e861d247d48051008a2f9c29190f7043e080c965806e80b70304016801b1a9a018400a805f0c6e1bf43d8804500b2127c46889d50cf243dc2f7822100b6296202cc02d003618dc02f80c103d20162060c05f20a218dc00d8015005a353403086570cb2017c3a1874d018201f424f88d1068e01442718caf10fe4fc40b684b104320f32060c01b005a016605a802f80be0acc016801b1a9a018400a87490c6e0f943da8417005e48b433c931521ee0c5489a402f87ca00b400d8d4f002a00b400d8d4d00c21ed431b8d2108e6068402f8045082e1044159874327e200bc89280c10cf5005602f905100290096211838f00da0b7200ac01b005a353400a805f00b2042200ac02d00363534030820b09020424607805f01ae0ce400a8027004a49340da4025867200b400d8d4d00c2017c32c845302f226cc01280fc81af00b400d820b0902017c06b924d0169) (q (ReplayFast.packedGroup 6 0x15fc00a8f8f0ebe123c01882b5266e3a5c2aa8ed08063006c0184065805e15fc00d8787002a165c2048065084603640ab873b2b8a31fc44890b11ff632043af948d1dc503667db868f1ed902ee8c78f7480cb4e4c032408b82fa09445de406580ca00bc045806b07bd022e045842902ae1cec0a6408b802a3edc05d8e0280cb00bc00d87870b2e15fc00a8f8f01161d7c0188485056a019445582911e75022e7af868f1f1d016e70180a500d63992018c06b070900be00d80151e4200c400d8f11005e022c2bd8787002a3c8424082b5138a1d7c02d80b38f0e166202dc2b5266e12044558e8100b63bea045c0151e421a2c035808a80b7016c2a9408ba02a3702032c9c5183d00be00a8f21005e00c63478f08805f3c6427f878700ca0054790848f005e0ad424292e30116011c09b8b1b1d0100be00a8f211e3210a46e080391ae1006e00d8f8900623dbc76e802f1bfa3a1c8288ea503e23d22017cedd002a3efc7b780390546051c04187e30faa32f2016c147052e0e8c1688083058a1f8c3ee95810faa3fec0b995968037006c347802d006202cc018801b005e3d7a05fd48f0a0a3b6a059c4591bc100be214848f0c620a5c01791b90fb900be01c959d010500b60598429003600b405f806b1bc23db47438ecd1d1e253c01740bf816600b43c3806b052e0642059c1f30059006e016801501663e3c20380bf1e9e0a7400d8e031d0e3b8c755850502860cec1d19165011b466c1ea401b853a00541768787003635ac6b480d91d56058ca5181211dc6051c205808d1f89036601f81591b220cec3ef87fb1dc602c497840bf8166005401690511c060a8c00a8f8f20a2380c01c8ee30a0a0b440a383a3058a020c3ee8ffb0a3a04ca059c02d002a01ac7ba408d84ee2dacac0953903ad00c6035802d805a00c472f8f6f014e37f422c8f6f002a3efc72f8fb10596181c76e4031811a1a3c0468031005a3d7c22c87870022004c79984291c8e01d47b6408d806200b43c380151ad23dd40098f4f08b200542428fb70426415c755403180621a3c018875f005a1e1c0088de100263ccc04684810526005415c82e50f8627145f8408d805a1e1c00880131e6637847af84290062123c7b684ff00b31f0c40b4031805a005406a8f74805b4e4c016402f81622e12016c015006200b47018cd3005e016406c402f805a37f400a8e030ebe37ac6c5878705da00440098dd30062366c19d80f30bea02cc05f8451005e013c04640bf897615ec3c3807904da049c05f8c5918a62f0c0ea825281e7005470180d98d1637fa05fc57b097631642998c52811b366c6f58429048e36b202dc345289a0e1c65b405984ea04840b18d371d7e47440eb823d12c900b601687db005a016402d868b0349016e15480151f8a102c0a38ee280b300543c382ed0022004c7a7868b1e9500b600a878705da00440098f3b1f12393c7c782a90ebe00b42fa857b01660164228802f26a621cc41891c480b309d479d80792b7e506474b833b02b2316402c8b52805b00540164031806237ac2148dfd002a380c6fd84ff1b161e1c1768011002601cc6e940318f0e0bb4008801300623e247d88f4921fe1cec0af84b71a6500c63c382ed0022004c046805b0fb61e1c345803081770a5caf1405b811a1e1c1768011002600547db805b1e9d02363c382ed0022004c7c3808d1e7502cea89946723a1023601b82a9298901d627f80738926078c31882cf0522476200dc01b1f6d016e15495e2806302cc7a582a91bfd006603980751ee1004e8288031038a011401880130032048402d87470e9e058caf682c30d8e4fc40f38d5f07ce14cc8338b5905b9016e00c8121002602ec018805b017e340c04683410b26107c1b382dd2886363a046c121011a025e13793bd2411006600980bb008a0054858801909021d3c05f80d904de188499794150942025c32a80f306ee495465b81e72ac503ce1378045049d0366018808d802a023200cc0130062005405f801904de03640398fb31d4e3eec3f08dfe81b30c1c0398f70803302ec0228015216203643109415003242a40c6822081b302ec0228015216243fc2c9801921524ef4110806f0b9e073c5f38357073d02fe01880150b82023202dc01300b602ee05d80bf04de240492d81a8817f41fc0f740bb808a170432c9087216e421406c40979a4a198c31c85f2811b01cc12f40758d1e3f1202dc01521620062018c2b3008a005419b840f04ce00c4add831c8063103c20a80be805b3e2c3458f8e8033164c65b4013802a004c2e080310902197c395863908f24f5c15b802d241e0714137801900b618841298fcf0be5016e022925b277a54f40378bc3287a3d72018c01327ae005490782b7050e071419880238d1e035200dd5e31f7d006622880570892011413780751b6a049c9328fde8027006c00981652525004e00d8481002a00c402d8fcf002612842f88023016e02345c880bb01e6114c00c80b5012e3982079c045041a194ca4b801d062102ee018801b0902016c01180b7011a3f3c00a80130be206d433086650b8a18ec3989271025212fc229812b05fe074c0e78b88816f120423c8112802700c402d8015003602dc7e7848100ae0114a9e841f06ce02ec03781cf03aa004c2a0854319ea4184237844e817708340fe802d0cbe06046a8954a816f) (ReplayFast.packedGroup 6 0x4824228861b24ee05cc5b58d5b1102353a02cc00700b201843468fba80c3001c012805900c201c4003809f020e1644059859d054603aa059c5910e9a32ec028807d00860484a3f91c902c6419c19484530e3a4c8c0ec8413083212642b190ef17290186003805900c201c63468f8a80c3001c012805900c243fc7dc84b701a50186028809f016602dc0228bc5292e114c12d806100e102de07a829f1e8e02dc76440f5824e0c040ac8ea31cea02de25b857515e902ce028807d00860484a3f91c90652114ca5b8499248e238c7ab82330312306488295d927de03c407a906f1fc6113a030c2a3024e06840304059813e3f347df8f8f00b23edc2c88ee30546051c07540599f1e12dc2ba8af51dc5009600381c5013e00947af8f751ede03f476680b30a0a3db43a68ecd1c8e124c2148d3d1a7641cc5f9871d016e016479940fd81fa3d7a012c09f022200942c8874d1976029c7278ce51cca397c717842916da04dc0b18e2109760a8c66a8bbf0b5a18ac91f4111804a1644240874d1976029c7278ce51cc2044405b828d23cd04467278e2f1c7a0a7c19e4025813e00940538e5d1c9e397c07ec4b727c24b4443240b584c6137488280fd218602d43634107813e383a075c74d0902479c09686b0818f485c8a940bb8546061a059ce47030a3b32003c0071ee6031c05d8007016603ac7848f5f1eda46847478ecd05ea29f2075c00701d602cc00380c7022213fc7af8e47085212dc2488057020e3dc42ef84511eea390c3168f332b9e219490e4107896e10a42d78106822303ac27f8f091ed20a9472340c78166001c06380ba820f18bc42540f382c204845da84de818f3d7c0508e4708b23db425b873f029a044404c8f33112a3da4582886909923dc205dc0071ebe001c05084290166378472384912bae3b32003c0071f1a001c08380b31a7e02ec72781331e22031c09a848301e63b44a708f8e818f001c05981070176393c0998f111e7604d424191a1252a3b4474b8137007629f4058880906761fec08b80c6826b001c08380bb1c9e04cc07c8dea8267350409981e9271504ce22c8deb1e7600dc0168ed08177001c099808f000e041c22c9396800f02840038e63027a001c08384590605001e00381070166028421480bb1c6a38bc28294dd29c21a4c2448e651376177c72d40bb814202a412b8ebd0082120c0438137027102d62ee861e800f028408384590356041c22c80a1016604d432682c3000e01141379415016a014c05d8d9b045e362a05dc2a7014e52c2029c59120ce014c75f400788b2001c6c58dd325ce02d42ef955a800f116405d80a71c7a001c2ef81038d123992003c0a7016a1224081902710ca21c421f8007061a550a09ac10708b2028409a810708b2029caaa41359b16398415385af238e1ac2083c1071f1a041c7da80a1020e398c09a813d81523c7a09ac0b30142041c731813d09fe15d40be84df050e0b1c770814b074604d40b6417d826e05841388ea882db224454d4155896e072a09ec0a1020e2b5a095cd23112e48e2083c0b3020e04aa099c0a91e2104ae09581330bbe4e2a099c6931f1504ae7c38f830aea3b44a808891094d041e05980a1020e39740b4849108523e949a98873017e4bfa083c0a1027a041c0958b050d261c7a095c13d014202cc0958e5b1c6a18bc9f1412b815204ac78b4107827a02cc050813309fe124408385f6827b0284059813d02aa2c140b686931cc1055605081551c7a00fc2da84b729f248720aac05702fa11442ef906d0d1205520bec49109fe1a4c0838f4a827b02cc27f80a10e7e05b409e8e5a82db13fc214862f2b9e224425b811082d31a4c3448fb30bbe3eda0aac4ff1e9e3aac2da857502a9053625b921d112e0442083c5b5007e10a408341458f9a0fd43e2413d896e15d408893dd2a3e2242099d4fd1c790266027848926a60264933852082571244027862f0131041621594f681eb42f408280f482533d1c19d8ea280c337dc0308fa4824f3ecc3f08ea68227111c5d4411189fe15d4a9741078c5e53b44234105a0c203b2081c4d11cb504060ac814480a70154029910480e3014403840fd8eda1f2a05dc2a1054e374a059cf6f01663e240508e5f01763e240508fbd1ede03f43448fbe81fb3ec472f8f890852177c7d3848d01f903fe7528df51db903f6a7b8edc81ef129c96e852681b3033c40085268177036422c80ba81b3028472f80d91edd03ce24f924924524bf4082819a816702cc7b740d9814e37f205dc0a91e3502ce7de86931f7500c615c8660805f005401780311f7e1a3c7b7408b806200bc00d8f1b1bfa02ac7b74065852e3baa018d393005e00c46fe80a500d6397a018c01b1e3600be01780650062022c2bf801501660a1c15b80bb0ebe123c3478ecd21d604f40bb94db07b2227a05dcf751dc63d3c0f891a11d5502ce2409228811700c4017857f0036022c3af868f1bc202943c383cb0846391c059801519021e0ca3384012b01022e00a80ba80634e4c035803080b752348ca852e8063005401780650062006c02d868b0f0e166400a805b091e1d7c2bf808b050e0acc80a8d8b1bfe374c0be81e30c6209cc16791fb106a20c4026804f114622f46fb85570cea114426685d10899022e00a805b0ebe1024240857f0f0e271464090150116362a018c065005e))) (q (ReplayFast.packedGroup 6 0xc342838bad162d027e0758c24813716fc04bc695000d01c62a391d7271900b614d809a800f001c016845900e23ddc7b68097002a12148288f7520ae3b344a78f3321d614bc74780b1232a487a04bc09f08b23db4747827d1ebd01c60168007012e121494a813720a2415c00a845924fa01640388fb680b30a2c05a8059016e02c45ee80b2816f00f41458e2f1dc63b2416592ab10660c343fd881b0665016602c8f8e816b39d47108eab0926009204bc02d012e3e4405a8ead08b238447dc40b588b23ee47e581611dca1d5c39f814b05fa0c3c1868b4116d2423c58b4097800e163c0168459013e131405a8fb51f0e02dc0b484591d4612ec01e927d1cba3e9476d848d009e4e84058814310ca21ac438875b271a4ca406480cf099a323408a8335025222a430b8096816f3ed43498fb2816b027c2c7804124fa02d46ea8057092a012c05b8451282a269ca0487730826184c3e540b7929e03ac07e8f8d1c9e3b4439f85010a4e22643ea80b681fb03f40818df529f5040e6fa8ee081fb3aa473a8ea70e7e140407e40b5813e03ac22c84c524fa02d47c68e4f1da23e0c080c48d020902d64a780b50e6a04042c7927d020637d491c8ee11c5e2194435868910e240a4771938d266a149a081c4291d5239d4710848d29ed02d605a81019db237d475040b5929e163c93e80b5020237d477093590d12073c3228ee2820337d491c8ee11c5e219439f8871195647c456f40b59d5239d4710873f0a02123407b86430499027e2c7804120ae04840b08efd08c6119c88681df03b202149c7841923ba4a2415d402d800e49f404f806d013e001c0808e05005a04dc11585090e3900b600381011c0a027c0168dad0a121c740b18d9b002a380c93e8d8b059637ac14580f4805b001c0808e05013e37ec00a8e0324fa362c1658deb096e040c01684c502de0b9459a402d892a015c2c78cd3199e010c090802d08a2112458c88cf2812135c26990fd0c2602d43a48144820737ec6f581030c2a366a081cdeb1bee12dc2c780151c0649f46c584930596334c6668cd1199e010c090802d1b5a17d408193a702e607742098419224a477490484dd1ba6488401f84cd1b3e10d2081c501096e10a43f487eb2252219c42488750a4e10d4219938d007e0f8a016c0150059040604f8007002a49f405393971cca38bc01c87c305a103ae25c84b71d2d02fe249848b1cb5027e04f8de12b3a02fa062c1491d9902fe003809f1eee37847b980bf01d614247ba8f770536040424a938f0206125469e8d3b0d0a03147b84101853649f4723810102073a3c04d87df10d24e847af41019ed23ddc2c78f5f0072061c3588083096a1f7486f87e710e245dc5e8854681d703ac7b940f7885212dc15640eb9eda0a6cad68f5e81a71cfc21585011092208c439889101ed02fe6f08f7301d6034c7b68ecd1bc23dcc93e8e47017e3a3c14d80352bd1034e6f08f7301a603ae2ef8f711ebe0a6c06d40d3a4fa391c7b4848d08563b34a7b8f72813f001c04f8e0501d63804aab80d281ff1cfc280817a81fb12dc2d7824c81a7034c075c0eb1c0503d69d095a110c903ae3448e0081a737dc93e8d8b01a637ec0de80bf099a366c0c18dea81a736b493e8d8b1bee123421594f71c01027e003927d1cae001c93e8ad7013e034c00340c5818a1122069d27d014e040a04fc00724fa2b5c003809f01a6177c153927d014e38bc730814701b6393a069c2a724fa034c0538e5d1c5e218c0b980bf1c42026c3f187dd0faa3fec50b40db8b5e1ac2069c59d045602fe021843c813f027c00340b79fa62b6204fd27d15ae029c153927d1c5e05247278031896e061a012c631059208dc5ee4007800e00942429295026e116482b9051013e00c47ba8f6f1e663b3474790eb017e1892059ceab00c33b8c0f88f4e806300c4038948f00c203fc7c440719f0e3b6c7518f47025200f425d922701622ae2030c57500c212e49bb805980b23b42030ce9724963a2a02cc0b117b900c67df8f8f1f6e3aac05f857501b500960128de100b20094003809f199e38146fe8deb1c06334c0308b6d0e9a04dc0b18d9b1b5a00f425d80b100e2362c01880b71ba500c601e81eb067600c406785ad0eb621ac21c407181620b2c7fc90d91bee202422887fb23aa06cc06740619bd610a404f8e031bfa37ec27f857500c201c406d8d9a80e337f4247812103f601c2030cdfb1bd613fc701848f0852362c0308d9b007a05546fb8b0500e3433c6e940619bf636b48ac92871bed01660128de1004a001c04f802d9bfe1a347014025804a01647af8039005a3b3202cc007004a01640308071016634fc7c885910e9a02dc74b80351a8234fc2408f3b006216b4698853d096a0402059c00700e202cc1d08eac816702cc19780b78b8211c40fd40b38b2212043a68cbb006216b4151859d19aa12d425d853d19e234c2038c05100fa010c090947f2392058caf6832908a2186c26c93231ade2dac0eb9221088e1372030c0611f1246047d8406180b20094003809f00c23e1c7c784ff091e01c474b83070fc101c6028812128fe48242288f3b1f0610ac867406180b2009400380bf00c202cc0fd811500e23a8c76d84bb028102ce05f80711d463d1c0ac84bb053e061a038c039096e15d457a92f926f10186028807d00860484a3f91c90652) (q (ReplayFast.packedGroup 6 0x3c7c82881f11df5033606380cd1eda37ec9c98185833e3eca066c0cd090611647848e811c6a3c744558efb030a3c7c0b5818a830b120c4558efb020f16c408340d59ee21a147b940cd8d72362c6ff8dc11bc2366c00880571bd612ec06a8dfd1b5a00f40588505030a55ac40487fb10d210e42d685b31ba6099c159911f043a045406640d599a637ac02b84811bfe362c6cd866b092a14242c68dad028605ac6e9804504ce0acc88f80d50266025c68081b121e2252c0ccc37b043904ce13382b3223e073c0e181331ffa0c641ff9120818f0664063819d05da4684065419983323c640cc80c71bf63ecc0d0ce87033f1a147da41998332031a0bec16302f906668d0866b1b8237846ff8df70ba6114c8d08df702c6334c275804308da0484836903d2bda37f46ca907c818f031c0cc819d85da066e0038f1883330664346818e83330bb4065419185da001a0c7c2ed08b226ea065c0071b81031e063819103323e940cc86411bf64e4c7248e911ef6032c2129153007a063a0ccc19903363da49998f16833737dc0ccc199272606220cccde11bfe06566c58d9b22a612ec01e887310ce10e42d685b31ba60acc662868b1c09064606381911bda4e4c7b04191818e37ac7af818ba6663c42063c0c71f4a031c7d9818b018e19ac2e98190831f21cc2d9818e832313147da8453013e16bc64794071921031e063818a831f219c21c40c7818e11640c140c79b16366c6ff8df7018e4e820c6c04f0761062e0c58f950d0a3e4a0c5cdeb08b23c420c4c0071e11060e78f86851e3906069c9800682fb34dc833417985664544941416f83a6313a0b6c27b086903fe16780fe82d716cc08341698086048423681631d7e0d7400f926c82ab1ff423a41498126001a0a2c1632a0d050615584bd02ba01b209cd12d214a04d4229411f8ade3afa010c8ab08c60ac49058267008201ec8db8021223e028c0e8910c8043099c01091a90436170c277410b856205e490540a388ce457c176801100de047c0e881cf03860c643a885690216028a071c49500ae012c02082ed002204e206fc26705da0044035836902d6090c00b8323063a0fc40ce911f01be086407181e5044d04f619d85010162036206bc2d901ae55ca09cc12102c24e442ad413580ae0bb4008804504ce54f48cc95ae82670794897846127e904b60158267008a0bb4008841522120c4c2f095ae8057099c02282ed002244eca52802a824f09d4896841b22e2163c60083c905aa1c34ad740919ff640c4048411380a24c0c24e8195207245ec2d182e2820f041c13941118a5e041e57081c8804b0a2c01241038a12126c1b4858b037a218c3b784d709a6065ca0d8102820b0a5c0c3410387e61f22075c48302ca43c48fb858d0a1201ec24d910b06f203ac45840ff85223bb204dc62f013503f602e849911c60afc08782cd06d903ae241807b064a18f424b816523ee16348788b2b06f2134c0de40cf819e336206dc33b15690356159874d083633143e688e10636171499f8714819f400429740c98b222db420d8c00818b1d3c29e409b827e140414c809a818705242808631052e0e8c22d9284817f021475e40098c5a0b3c14a81e323b200248fd40b783da20ca04dc09b073902d628086310a5e0a443ea845b108d026e1d1889a810b0a64111407380a20eec089806e80db1cfc2da921d00be21b422f94de80bf4e0490e40599cca38f42d9824909ed008e24e805100fa121497d916b252a0fec171917b239208e406f401ba002467a00cc04302422c62003c059010a0054003801b24fa006422c805e80330214003801b24fa016400a801920a23d7c7ba8e471eda3b3479984290a0201ca00cc023010a001c02c8015003201b45828f3280db01647af8de100720214003801b1eda031493e8e47002a3dd4030c29324f50166003868f010a001c00d8059010a0054828806080b3021400a8007003649f40368459090a4a5482b8fb7026e0162036c01500c349f406a4023810a01848288007003649f4011806c80c30214003801b24fa008c7af8f331ed2391c214803f009e01846f080b509020a4cace80830fbe21a4939809b27c102d60118f5f1bc210347b6409bab2a3a3a030c085090a415c0fc4023810a018422c8007003649f400a802280c30214003801b24fa01848289397013649f472e808520a2362c00a80d5016720fc717409b800e021400a801b24fa018482880d5014e0b2c6fd808520a218640034061810a001c00d927d00c24e5c93e8085002a035405f809b1b1638f472e8e2f053e0524018409b810a005406a8429014e374c6fd8dad0a02433a030c085000e006c93e8015090a4a5482b828b026e179c05a868f00c1025e5f2925b208e40d49cd4085812e02147af8e711c8e3dcc00386870d223dd47b885df1ed2013c24684591eda3d7c766814b01a6190c07f4097810a37847b9829b010a3d7c6f092c7024202147af8de1007239c47238f73000e1e1c14d8739012e3b340a380830fba036c43886871ee23dd42ef8f69091a013c9a98187271a3dbc25a92dd09ce163406191cc812f3d7c7b6858129823b32042c09b08b2025c7da8f8d010a3aa425e80070f0e1d5c203815d0e7613142c08b7f1956074c63b4085800e42e40208161010a415c234846308b23ed43c38757080e1cec770814b16d2) (ReplayFast.packedGroup 6 0xb3c01a82d11da1006e0c8801a809b18b424980e48037001400c801b160a015c6f580071bfe12dc133818b223e366c08a93a110d622243428e0105664c7470281b10b0213ea00dc011000a006400d84930cd6001c0348e01003b02146d6401b800a011428a866b19a637ac00384531bee37fc85284b704ce174c1b280770be204842628c908033006c00c82568037001c00cc01d009a006404e91868033013400e801b00323e1c0308fa5008621647d982a90456102a030c04f242a4052026c005003a124c05a8dac803b00646e98f470926030c764401b803a370400c8f191d02006c77d401d800e013400c801d1d160274045401d809a007406a801b0032007402685f5202a3e1a026c01d0032032c0028d9b0972374c13a804d1c022aa46f584c50676018414391c5106621a491c4061a63a52941918ba51c0a2d2c2c0816e809b018c6cd401d80320074026806101923a5c25b91a527c1032600d806081172aa422b401b8526006c93140619d463e1c8d293a0809b3a2c12a8f3a806737d4764401d9b36374c6ff816b1bd5006600e803304ae3c442fa8515202a0062019c007003a018428a801905da00440b185f50066032480a8d411f2211b4045403381aa058c2fa827502423afc80a804d1a8234dc01981d6803b145400c801d019e3bea00ec061000e145400c82ed002203fc0b1866b024232540788109021a19ac00e854f005e015c75f824502c6048464a86c31f21007624081630242325407880432bda114c27584a109b241b48c6824515a60074077852b06221834584410d8902058c0908c950b1a3634236816921e20b9c18b8d6f0552306a084c0b923661a2c7c840f1a10a297c07840ff82c6145400c8d2b1e76048423691b3192a00bc7a8409da8061f8a030c0610312001c4144061813a17d428a801900c2405474b406181fe145400c803702b20182019c17319da00ca07fc09d0a2a006406ac5f5202a3cea067cf1d12de3c4204ec09d0a2a006401b80cf1dbe3e2c7538d9109760cec3ef87fb08e9033e154859d0816033c76840b99f16024c7e1409d8a2a006474592371e750166029800500b202e40bf80a91e66468404e8e8e81734e4c4e091a101723e347a68ea91f5603fc77040b98c5a035405c8cef19e63a2c0708ea081eb031c9d040d59e763a5c0848ed080b3016406a8ca31cc2391c34990511cc5035624188ab01523d7c06a929302ce064a05bd1a10325016605b80f50cd601647a58e53234238cc71287a10ffe1f541e340598cd6391c71e8e4f053a0162083c5b301d103d605b80f481ff10a40c640f5834626ec0548f331ebe16cc07491a11d1d03a601f8117029e0cec25d84390ffa000a05bd393016e46847308e631c5e388471e85b10221036e08b80da81a32ec41dc8bae816f468405b80d11e9632fc7e140d18d0a3d340b58ea8816f3e2c74b8f3b020e3e32002c0051bf5027608b80b6800b014c0d1825700a600146c5809d01d2039c9568e01059e4e9c3f48807106203446d640e9960a37da05cc11727420b3c063409d80a600146c58dd30172010c42c8d8b01ce37dc02781e305220272073c1751b590386155862d0852124c02792e7204e4b64432873d0e6e1f9c4388823271a151c26785d70cde1a9c04a817510f502e66e98d9b022e37ac05bc4bb00f3053c19d80b704e5018e6f58fff10da1f5483240058346095c03c8d8b0346018c35c8057008a099c6f58493199e334c88f811501c2047409282cf017238142c38409034636b489381750746070440a8813100e1f9c002812e81730acc3a68cc51a2a512418e83230b8a16f419580b901cd03866cd803d0976015c88f8115056601141338dff0cd6053c31882cf018e10e42d6912f198a087497285cf1c0a06c404b813b14d203a43fc858728ee32b45f1888709f1031e0a784bb10da21ac3ea875b2532000c005827f076a0a12031cdff1bd619ac6fb84530d720654159804504ce400c03b900900aa17c40318c130436171438a80e1224e0baa03ccdd31bd6362c07f8dfe80a7031c00c805300f227040cd40799e32397403c819b1d0e46dc7da8f470d8a3e1a03cc0071d463e947c3809f007a4e84432886b10e21d6c9a98fb1004204a423a8eda80a737ec00cc0c70032370402989c108a238d478482cb0cd6015c02091a123aa505487c8e811df609b4131836706760ba461340539b8238d478b842b009e014c027842b00f1033665f8efa80f3328c77d91a11d7a091c740405380f246848288052810f468474040799c6a3c241658f110462010424191a1010e3af4740813701e9014e7408ebd048e3bea00cc019018d00ce0f1809c803311640038d8b04ea014c2289415003201e40198d9b1b5a37ac08a84bb086a21ac3ad952880a7001c13a8459199e334c6fb80cd02c6048423680531a6e075c6fe8e0502e64d4c43b82d6819b11640038d9b1bd612ec01e80cd1ba657bc700843510da1f543168459059e0a6430e8280819b11646f5803d097610d4435875b067611d46d640c7819a031c0868dfb1f66068478c410da342032c6e08d8b021a374c0c5c057200d04368d08dff1bd604340b1818b14ea3814669846d005d062e2d9803f050e18c41678d2d1066206c43488bf0872091425a911c821b468408640cd819a0bb40ce80cb031e11647408ebd0d0a)))) (q (q (ReplayFast.packedGroup 6 0x171ca7f83710d560c641f983ab174501967da8059997e3d1a029d1e51db6010403d84290bea014c246804f02623ec408d93e709363d1c27e82b101be482a005cfb51d4600f408b809f274221b443587d50eb6053c9648b55001604a415892e50b5a18bc14c880526dd013603c8001009a01947e4858300020162032c06514e23b82032c4b70b06098444a88690992220c448887102ae01b439f8a710a5216b476f858304ea177c03f86210ba2151c032407f80821c1427d811500de3b2415891a8809b01e4052804c80f33e1c7c6858300cf026c768405981363b8a02ac0a51bd5014e7d985df1f4900260f18e8a800300240008059011e015402980a71e11015602a80590012124c0128ebc80ab015402cc0a90002023c04080591d1e1f0c08b863101e90166045800100f2019c17c807f011e0162033c001010212dc2c180a90926019c766409588524b7c8c140678c62019a045c0a900023dcc0458001011e02043168e8f022e1f0c07a408b80f24684040862d0002124c7b685831d9a12dc0334081800205fa03cc00100120e2202ccb0700b1015600080091e11000600080a500a901d680a8f8c80d346cc7c640558002002478882cf003300e4179401389723a5a002c5151d7a479406940018032004c002800100aa160c28a82b100124e4c905813714e23b84121873f0b5a14a202ac00909264e4c05f8f1e8003001400c8013011e014c9c982b10012124c651920b1f6a04dc76d824302ea3bc416782990b5a1fa4ad0809510ca000421b4005811e00140048dc1002601365388dac803300640098009009a01a425b8075138201540ab939309263d347a1862d009e034c76440759df64e4c78f862d0e7e0032034c04d0032004c047805300b235546ac8f47272627047da80e11f49013603480128033004c0048069272600648d08185096e060c2c1815700ea01347a64075aafe1cfc294401980d24e4c03a8079016a1a1475480191e9901e69c980091d023bec0a08f1e80eb023c02980591d463ecc0838f4680d3023c0028dd300ab12dc026c03f02d9004e00984931bd601549c9804d1f19019e09f817519fe53a2009c0130012124c6f58f1127263e343168157011627047c1804f01a63b42032cfab01363b6202acca31f0d006608b84b900f1004e04780591f0d002600380130346023c02a807f00320024335801b80d2018a009c66b0036002400980550346023c03f80190a2a131403284ff0aea019c25b803905661454133931d0b263054040937880cf004c335801b0012068c047805500fe006428a84c500ca15d424982b31d2e099c31884b902b64c74992859314b5019615985151d4a099c03484b9263a3eec032859321fe484c7e04055800e004c28a80090036068c047866b00aa12dc9c980191bfa0acc2ba826700d24c740d880650b2632a403184c480ab00249c98dea8027068c047805300fe0064004801b000e37441598267263a004a004c009011e068c02a807f00a6006c0038075241646dc09b948f012e3ef47708ea90aea019a04bc4930c5a1cfc07b407580aa023c0d1807f00a60024214801b012e3ef403a8f4c812f12dc214862d0e7e00347a48575164500362da921d055622da004c08f0346015403f80530036124c0038f891f1a18b40048f3b241646dc09b8ed11d2e4e0c9d18cfe8013001c04781a300fe014c39f862d00363e2427f8d41001a3a5c09081611a6e075c0b98008801b15d427f84b902ba00ec19d8b23001a036202ac19100aa10a40d1808f0036025c6fe80531c0215d425b862d0e7e2c8a04bd1b3000d01567af81a3011e3e343168deb00363e2400c80551f0e15d427f82af03721f844488e97148e062c7c140558346023c00c8deb00363e2402a8d4102fa062c768857304823e0a02acf8d055e3a5c4698ed0809b0214768401b811e068c00d804d0043010403d8007115646dc08580210562482c133846308a6015c02580a2809b025c04781a30036010422c866b000e4e4c02680e302420584079845304ea325c75f906f003e01542f980ed24fe5134450404d8346023c00d8007272601fc029894f013a12dc0368e8b009a3b2205acea71e9605047e1409d9dc237d47544097811e068c00d807f00a60104249800727263e34316809710b23e0c768804f0296034a04bc1a3011e006c003808ba726343a03bc07d01f90026249800880474e4c011406d855601b2032c045012d01860a38064806b16441f4402797ca03c200dc01b014e006c00c8027006a018428a84930cd6001c09180691f063e34027862d1da208ac0694035806a01862fa9015000d00d60038d411f0e11b401a40278032006c0138061096e00e428a866b000e018c13384c500ee015c88f8115202a46cc21a82b3263a21ac43788890fca51f47568297233d01de0038267008a153c229949723662f5c02a82b3263a17c404b8c910c02324a030c515008a001c7c5806304ce3a5c26284b902b6018402b911f0d0a3e34159931d012e3e442c08707280901867c5866b08a63e0ca4b85d300aa17c464840278022006c00c8061000e099c0318077092a015c025901523660acc98e80270d163ee2013c2b3008a457c88f82670a121634240813324d243c46808027033101de031800704ce011422981792365018e988800680c3001c98880359d2e) (q (ReplayFast.packedGroup 6 0x2ac6e9401b815637aa009c0130036160c05080671f19006e0508f108027006c0098de11e123dd401190511ede3ccc02d8ecc8027006c00f8583080a0084012848524520104011929500e616542628c75013e004a012c40502ae05c46cd84b9022e1314557839116c5008600f80430042008c82883c300ee121c0128fbf1dc604c47d6402582ae0094013cf8929c23b42012d48f0c620252010c01b1bd6006c701801f051600846fb81cd1b590086471817327be36b200fc01b1b823c840118f1b1d7a123c012401b8036007c0558f10803f0a8ca638030803b02847c3401b881a3d7a00bc0151f190046768873f1fa64674042400f901e22ec327400b87460302002c62f00990006000800b001e00140088eab000e4e4c7018f8f00363d3c00b8fb7096e057c1548186802f001c0908d6b08da058c64a802f1f99004600580011f1e12ec0078005000e4e4c70181591f1e001c9c981051c05003e00580011f1e003c0038004801f002c0008fc9001e002c0028001002246dc65f8f4e802300440078005001600047db8eab028204ac7a780211f7d004600b800f801600140008fc91f1e0524701400b802a003c00e8fb51f1a12dc6b3800b000a001c0088161236e048469b91b11e9a075c143803f02e610d443688650faa3fec770814b1dd500460078f8d003a02747da400f800a0644002800b000e0044007849b005603ac016804702c2009c2fa81ff003e1cfc01980371da23f4c093814b0eae2d82019cec9020256a2013c01f0e7e00cc01b8f8b1fa6009c06040378e7e12dc317800c80671cfc79d8ec92afe12dc280814b049900b600880eb005a1cfc4a78033006e3a5c768803b097204f201bc09f00d900ce79d80331d1500b67c38ea302523d1c76d809f007e05547ff402b80420012013d57f0b623cea007c00b003a003c2fa8005000e09d4896802b291e00b425b803708c611a46578027008a32fc7a440458e7e053404c95a8806f001c39f929520ae22ac09b805f1e9204ac745402b800e356c00f8027856200aa007c01d00160014003800f021600dc229400f801e523c013802c806f125c02b804b0562099c8f68134804f1cfc013814b197e3b22007c00b000a001c7d88edb000a007c8db800f1d4500b67c48ed109220212013d57f02f5007e02c8f86803b002c00bc4590009003e1d1850505321244058814321b24f9c406800f25e9002e0028007002e023c002800b23663e346a0812100860bb4008801d0172548413a8f831d7e44b4246801f2212477419182c1028a3b440428f86803b3e3409085f500c63cec2d8801d1f0e047c01b82450e7e208200ec5f50242058c64a8ce31f21002e047800b000a02e403a80931d2e007479d85df1f06013c21582471da100760498d4104ea44b40968c3123a200b40ac82c50fba5684768400b800a023c2fa91b31d2e002c79d808f00d216c41b9400b9a820bb4008800a802f00147008007004e37ec00b8d9b008a37fca908df7091a0072022ce011bf6005c6cd80051bd617d40318044802f00146f580171bfe177c6fb848d0c5e03946d64017802e37aa013c005000e38046678cd31bd6014c021812108da058c0be8dfd192a57b469b8e0503ae2f4c0138dff2a4209d46fb8ebf225a4b9c00f9125028a374a013c121017a001c17681a30bea16bc3838063004e17245768c83196202bc1bf80fb0fde200c08c4053800a001c6f58e010852334c6cd93a110ca1f9c43880531bfe09d42ef8df7225a12340279353087e37f4266906902e636b49d3811b058a374c09691d080a737ac7008005002f005c022ccbf1ba5005e2fa8007199e334c005c04504ce04e2002c00b00023c8400580531e32005c2ef8f17009e005478f862f091a001200bc00b002a3c7c78e80170d263c2200bc00b002e014c00a8f1f1e323c4465f8efb1e3a005478f8f11099221ac8148889096e347468c82b11156482c133810b08c6119c234813708a62a6c02b8f1b223e0454a3e8f230ede3b5c19189d51805014e000800b1e42014c8d0805300f6120c03283250c560ce40058f111d0201540c48231274221b43ea916f11d50196032800b1e22014c0058f1b1e3a177c78b822f010d015602a8f1e80cb014c00580151e223c7c02a86930311015665180cc80a700040058f21002f002c04780151e2237048d982568017002c029939300aa02a400b405380a6015600a800b8152002a00bc0011ee9002e02a800b002e02dc7af4055a1ba005e005801700aa120c00080411946468404482871f923d3c7558ee30746078c08b80b119b5015600b8053814a000470140178016005c0298ca32342019402a8ea880cb015465f8e8a80ab4ba47708ec90b6a03a2029c00b014a039c7008011011e014c02a80651c0a36b489384090e720e8c14c83d70122213a032c5df1bee162c0388dad10e6449c77840559bfe380402a86911c09015624d81bd10c6043c0cb83eb01ae11f4234810280a7005c0528e011bfa124421495271b59013614c942a802f002c02a91a100160154241804119464a540448137050e3a5c7c68f3b1da23f4c0f18175016208b2005c00b1eda01e40058a711d99002e03c8011014a00040268fb71bf6002c76d81751ab63ed4020807b00a6019413382b12416042c121801708a60a641d1805713fa447cac2811d024a) (ReplayFast.packedGroup 6 0x4a3c99981371d460074abe91aa801b01740a8844e801701ac00240038006068c002801b0046002c00681a3001e0002006c017000a01ac006400f8056005c01084b50022366c01e80151c06009c31882c9022e003a015c027002e008425a81a3000200ac6698153017500ae0d180210002120400a8027002e001419784b500d6138400f800d002200ac7014029a96e353a013c017000a01ac6f081a30002054c01084b5001a061a011ce710001002e002805100d63ccc145800b2342120c7458ec9232248a41d180b1057600547a782c90c6253848f78a931e91002e002806b0015006e0d18013800a00040098e70802f00140d18d530001003614b828b1bc1000e0d1800d004a001400a8002801b07ac0d18005004201ac00691a124ba010424185350a760224039801706b2005415d401783d600841a680050346005c06e81bf0376006c011833b19922b02011c57d1d49006e06e81af037e03445d94017874a50fcac0400d834600340008017080a006c8938005034600840008e7100d6120425f84c100a201f4021832919a649c400f8dfd0afa008c24c83110a6214ac6d68b6502ee00a467d8afa804700140d18021000239c424084bf0982014403e80430652334c938801f1bfa188c6fb401f80fa0ef200dc1a3000202ac00bc00500d60a4401084b51bc200460a98186801b07ac010834d000a01ac14884b503460ae40068153030e0002001ce710005003614881a31b36378419d80db080a0e445fa4001801a00940018f3b002237ac0068f8f1e22000424188ab003e3d7a008c0011e2201ac0558f5e801b000c79d8011001a37aa008c00100d6005407c4003800207cc0018e97003600448d08f8680230a7400d85151e2210140008011002e3e347c78023004d00467688157002206bc04d40039e22008425a81170676053c14e840500061ffc42a8fd307a900060008e4e804300140358019002a39c47af8021000e006a00cc00500d600640168f6f1eea18c40108de11ebe00e42148189052e054c04191e30fb900b6002806b00323d7c0108de100720624028849d052e054c04187e30fba1f547fd8ecd05a24ad40304019800a01ac003802d230a00b405582c9000a01ac0038f11003200b2015c02b1bf900b60128005004237ac7388e03005a37f4898868f1c0900b6010800500d6001c6e0802ba9c236b2010c001000a01ac0168021005600b40178f4f000a01ac79980071df600cc76494e11e9100be002802d00d6001c0188f75005e46840198e8f1d9a33047b7403180020014035802d004200140188e7100d6001c01680371e4210142429295026e13c414391a100663aac7718fbf06760e8c046948c806f0014018802d00d6001c0f1922710661fec40d802f234200cc01b8e811cea53847524037807e00147388485252a04dc27882870082014419d81f5048a01bc08a84bb000500ce0358358806300b4015800500d6001c7888f5f1e763e3c018802f24ba468409b8e971da20cec20283d0806300140358f5f050e0a842788f8c805f0004002806b004200b6015800500d6001c00a92491ce205cc7888f8d1ebe3cec14482bb080a48a426f8483026e00447c3401f8082007a015c00500d6354c7af80071e2201040068f8f004a007e8d08113004d0036002806b1aa63d7c8288f8d051e18bc9b482c5249205cc0038f11001a3e1c8d08ed123223f4c1148e96801b00140358d531ebe001c788840520a23e34147924902e6055c008400b803e3cca002c005000e095c000800b1cba4684006400f818e10d2006c0011c9e388400280071c6a4ba4717400b800200140038e350a2a160c00680151cc6026c71740058002002c6c58e4f202a0004727800f1c7a002c6c58005243621bc3f2815308ad003e0008e4f0016362c14b80010016362c015803901061f7c434800f1cc60acc00a8e65215a16b489781e10c1638ba015c0010016362c0a98004801f00040058d8b0946393a005c001001e38f49c98e630056388401680012342397439f800b1c5d00b600085b51c9d00ae000800f1c7a4e4c73182ab000a0cec0a78e2f01620e8c0f1885326dd003e000920b026e328c72e82b12726398c00281a30e7e38bc121862f053214041d185ad001d00160008e35000a38f40168d8b08b246dc72e802b1c9d00b6000802d000a38f471a8e4f00c6570a016c0010bea1792002c0011c6a00b40008e67000a398c00093931b16004c727802f0002339c2368f531c4100160008e670002393c01f85b5000900b60008e35006e11646c58033000238d4018802d1c4100de00080311c4239740098e630282393a018c00119ce00c472e80370b1e003472f80151cc600040a68e4e806f000467380310242106c0ef81611b16004c019ce630126393a018c59102f900b60008e3508361e1c00a8e6503d60bb405e80130a2a16443a687c90f9a2a2c1a58e2f01ba33042c480ad0fe2229a012c0010019004e0008015001b009401080131cca3974727800d005738846fa8e2e801b393c25b93931cc618b439f800d1c7a46dc71a8e2f0b06026a012c0131cca362c72780b31cb900860098e2f0026393c0038e5d1c6a160c25b94e911321f547238cbd1cc9007675581cd1d41004e0358007002601247b6801d1e323edc0118fb129c23b6a009c0070025006e00d8f10803f))) (q (ReplayFast.packedGroup 3 0xe49f08f1b10da13443ea901724310016005800d0009009e0148004803f007c002402380160622007c00f1af9007673880048037002c7f780048033002c784401789320012008c8e30009003e03e8004800f002c0034009a0a200540018009030200047908ebd1df600f4297833b10661fec23a84b50031002600180151d023a5c75580091cea3a2c2978291106620d440d880b001e3a3c8098ea700223a8400b81cd1d45005e14880151d5639d429788351016003c7478cf102ca00d43478eac80230a4400a8eab1cea14bc41a880b001e3a3c0028499001a238c2b1868f004a3ab40b2871c801f39d41d18005002a) (q (ReplayFast.packedGroup 2 0x1c000400f800a3a02005c003004500160058005000e0062002c00f000e0044000801d0026120400a80170016009c00d80052246158c00f855d09a6138406292708027001c009401980063c5a006c28d1b81002e00380030002008425a801d002a3c8424580191a3a34640128481234213846e0801f051a) (ReplayFast.packedGroup 1 0x440028009000e000c0068001001649cc0074011803a0002006c0031b81002e006800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41662 : (runProg 6 (evenMask 217) (s41662,get4 s41662 0) p41662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h56 h68 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,Z4452,Z913,Z913⟩,⟨(R u91 Z1598 91),Z5452,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2656,(R (R Z7013 u40 40) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z261 8),Z3666,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4656,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1939 101),Z5737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2857 u120 120),(R (R Z7194 u40 40) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4078,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1213 8),Z5072,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2285 37),(R Z6238 u77 77),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7408,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z737,Z4256,Z737,Z737⟩,⟨(R u27 Z1401 27),Z5164,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2447 44),Z6710,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3260,Z7685,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4506,Z933,Z933⟩,⟨(R Z1655 u94 94),Z5496,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2695 u120 120),(R (R Z7045 u40 40) u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z350 u72 72),Z3753,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1108,Z4704,Z1108,Z1108⟩,⟨(R Z2009 u104 104),(R Z5776 u36 36),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u56 (R Z2885 u40 40) 56),(R (R Z7257 u40 40) u104 104),(R u56 (R Z2885 u40 40) 56),(R u56 (R Z2885 u40 40) 56)⟩⟩,⟨⟨(R u68 Z602 68),Z4130,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5091,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2350 u38 38),Z6328,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7466 u40 40) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z776 u77 77),Z4308,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1450 30),Z5192,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2516 121),Z6913,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3277,(R Z7765 u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3564,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z982 91),Z4550,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1788 u36 36),Z5596,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z7091,Z2753,Z2753⟩⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,⟨(R (R Z1146 u85 85) u94 94),Z4980,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨(R u121 Z2942 121),(R Z7302 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z676,Z4162,Z676,Z676⟩,⟨Z1347,Z5113,Z1347,Z1347⟩,⟨Z2378,(R (R (R Z6540 u40 40) u98 98) u104 104),Z2378,Z2378⟩,⟨Z3179,(R Z7528 u98 98),Z3179,Z3179⟩⟩,⟨⟨Z800,Z4358,Z800,Z800⟩,⟨(R u30 Z1511 30),Z5324,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2580,(R (R Z6938 u40 40) u104 104),Z2580,Z2580⟩,⟨Z3306,(R (R Z7811 u40 40) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,Z4600,Z1022,Z1022⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5656,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2801 u120 120),(R (R Z7148 u40 40) u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z497,Z3866,Z497,Z497⟩,⟨(R Z1195 u85 85),Z5029,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2222,Z6094,Z2222,Z2222⟩,⟨(R u121 Z2974 121),(R (R (R Z7374 u40 40) u77 77) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z708,Z4206,Z708,Z708⟩,⟨(R u91 Z1384 91),Z5136,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,(R (R Z6614 u40 40) u104 104),Z2420,Z2420⟩,⟨Z3232,(R Z7646 u98 98),Z3232,Z3232⟩⟩,⟨⟨Z830,Z4400,Z830,Z830⟩,⟨(R u27 Z1559 27),Z5383,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,(R (R Z6974 u40 40) u104 104),Z2627,Z2627⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z920,Z4470,Z920,Z920⟩,⟨(R u30 Z1622 30),Z5461,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u56 Z2665 56),Z7023,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3727,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1096 21),Z4668,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1969 37),Z5752,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2863 56),(R Z7205 u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4094,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1218 8),Z5077,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2304 101),(R (R (R Z6264 u40 40) u77 77) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3074,(R (R Z7426 u40 40) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z755,Z4272,Z755,Z755⟩,⟨(R u91 Z1422 91),Z5172,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2459 u40 40),(R Z6891 u98 98),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3265,(R (R (R Z7743 u40 40) u98 98) u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),(R Z4516 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5514,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2699 u120 120),(R Z7054 u77 77),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3763,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u30 Z1112 30),Z4726,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u121 Z2096 121),Z5799,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),(R (R Z7269 u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4138,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5096,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2355 u38 38),(R (R Z6370 u40 40) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),Z7476,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4320,Z783,Z783⟩,⟨(R (R Z1496 u77 77) u94 94),Z5215,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u121 Z2532 121),(R Z6920 u77 77),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3281 56),(R (R Z7772 u40 40) u104 104),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R Z4568 u36 36),Z1002,Z1002⟩,⟨Z1813,Z5605,Z1813,Z1813⟩,⟨(R u56 Z2766 56),Z7112,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z481,Z3832,Z481,Z481⟩,⟨(R u21 Z1152 21),Z4991,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2168 u98 98),Z6046,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2946,(R (R (R Z7312 u40 40) u77 77) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z680,Z4172,Z680,Z680⟩,⟨(R Z1356 u94 94),(R Z5117 u36 36),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2382,(R Z6558 u98 98),Z2382,Z2382⟩,⟨Z3195,(R (R Z7541 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z809,Z4368,Z809,Z809⟩,⟨(R u30 Z1515 30),Z5341,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2590 u98 98),Z6944,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3314 u120 120),(R (R Z7815 u40 40) u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3635,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1028,Z4614,Z1028,Z1028⟩,⟨(R u101 Z1892 101),(R Z5670 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2805 u120 120),Z7162,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1199,Z5040,Z1199,Z1199⟩,⟨(R u44 Z2229 44),Z6156,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2978 121),(R Z7384 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),(R Z4216 u36 36),(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u91 Z1389 91),Z5146,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2430,(R (R Z6622 u40 40) u104 104),Z2430,Z2430⟩,⟨Z3239,(R (R Z7652 u40 40) u104 104),Z3239,Z3239⟩⟩,⟨⟨(R Z878 u85 85),Z4416,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1566 27),Z5405,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z6980,Z2639,Z2639⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3463,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4480,Z925,Z925⟩,⟨Z1641,(R Z5468 u36 36),Z1641,Z1641⟩,⟨Z2681,Z7030,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z308 8),Z3742,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4676,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1973 37),(R Z5756 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2870 56),Z7232,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4104,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1228,Z5082,Z1228,Z1228⟩,⟨(R u101 Z2316 101),(R Z6280 u77 77),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,(R (R (R Z7445 u40 40) u98 98) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z760,Z4284,Z760,Z760⟩,⟨(R u91 Z1426 91),Z5178,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2477,Z6900,Z2477,Z2477⟩,⟨(R u56 Z3269 56),(R (R (R Z7747 u40 40) u98 98) u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),Z4528,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5574,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7062 u77 77),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u1 Z411 1),Z3786,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1133,Z4914,Z1133,Z1133⟩,⟨(R u121 Z2109 121),Z5825,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),Z7282,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4146,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5103,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,Z6384,Z2362,Z2362⟩,⟨(R u121 Z3149 121),(R Z7502 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z787,Z4328,Z787,Z787⟩,⟨(R u30 Z1503 30),Z5247,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2554,(R Z6927 u77 77),Z2554,Z2554⟩,⟨Z3291,(R (R Z7803 u40 40) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3601,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1012 u4 4),(R Z4580 u36 36),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u68 Z1854 68),Z5623,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2784,(R Z7131 u98 98),Z2784,Z2784⟩⟩,⟨⟨Z485,Z3840,Z485,Z485⟩,⟨Z1173,Z5010,Z1173,Z1173⟩,⟨(R u44 Z2175 44),(R (R Z6071 u40 40) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7354 u40 40) u77 77) u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z684,Z4184,Z684,Z684⟩,⟨(R u27 Z1371 27),Z5125,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨Z3205,(R (R Z7545 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z816,Z4380,Z816,Z816⟩,⟨(R u30 Z1519 30),Z5360,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2594,Z6950,Z2594,Z2594⟩,⟨Z3321,Z7837,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3642,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u68 Z1032 68),Z4626,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1896 101),Z5699,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2815 56),(R Z7174 u77 77),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z508,Z3886,Z508,Z508⟩,⟨Z1203,Z5059,Z1203,Z1203⟩,⟨(R u44 Z2236 44),(R (R Z6202 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2982 121),(R Z7392 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4228,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1393 91),(R Z5152 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,Z6666,Z2434,Z2434⟩,⟨Z3246,(R (R Z7663 u40 40) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z898,Z4426,Z898,Z898⟩,⟨(R u91 Z1584 91),Z5430,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2645,(R Z6997 u98 98),Z2645,Z2645⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4492,Z929,Z929⟩,⟨Z1651,Z5487,Z1651,Z1651⟩,⟨Z2688,(R Z7037 u77 77),Z2688,Z2688⟩⟩,⟨⟨Z346,Z3747,Z346,Z346⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4688,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u101 Z1997 101),(R Z5763 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R Z2880 u40 40) 56),(R Z7251 u98 98),(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩⟩,⟨⟨(R Z586 u4 4),Z4122,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1248 u72 72),Z5087,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2341,(R (R Z6318 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3105,(R (R Z7462 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z772 u77 77),Z4292,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u91 Z1430 91),Z5184,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6907 u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3273 56),(R Z7759 u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4542,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z5590,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2732 101),Z7083,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z4956 u36 36),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u44 Z2130 44),Z5854,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2938 121),(R Z7295 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z672,Z4154,Z672,Z672⟩,⟨(R u30 Z1319 30),Z5108,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2371,(R Z6456 u98 98),Z2371,Z2371⟩,⟨(R u30 Z3173 30),Z7510,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u8 Z794 8),Z4344,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1507 30),Z5295,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2568,(R Z6931 u77 77),Z2568,Z2568⟩,⟨Z3297,(R (R Z7807 u40 40) u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,Z4594,Z1016,Z1016⟩,⟨(R u37 Z1880 37),Z5637,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,(R Z7136 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z491,Z3860,Z491,Z491⟩,⟨Z1183,Z5021,Z1183,Z1183⟩,⟨(R Z2217 u108 108),Z6082,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7362 u40 40) u77 77) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u30 Z688 30),Z4196,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1380 91),Z5129,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2412,(R (R Z6607 u40 40) u104 104),Z2412,Z2412⟩,⟨(R Z3209 u94 94),Z7563,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z825 u72 72),Z4390,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1526 30),(R Z5376 u36 36),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2616,Z6956,Z2616,Z2616⟩,⟨Z3339,Z7850,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3651,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1037,Z4644,Z1037,Z1037⟩,⟨(R u101 Z1901 101),Z5726,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),(R Z7184 u77 77),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,⟨(R u8 Z1209 8),Z5065,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6218,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7401 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z731,Z4244,Z731,Z731⟩,⟨(R u27 Z1397 27),Z5158,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,Z6678,Z2439,Z2439⟩,⟨Z3253,Z7673,Z3253,Z3253⟩⟩,⟨⟨Z908,Z4440,Z908,Z908⟩,⟨(R u91 Z1591 91),Z5441,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2649,Z7005,Z2649,Z2649⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z914,Z4460,Z914,Z914⟩,⟨Z1606,(R Z5454 u36 36),Z1606,Z1606⟩,⟨(R u56 Z2658 56),(R (R Z7014 u40 40) u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3668,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4662,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1940 101),Z5740,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2858,Z7196,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1215 8),Z5073,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2287 37),(R Z6240 u77 77),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7409,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z738,Z4260,Z738,Z738⟩,⟨(R u27 Z1402 27),Z5165,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2448 44),Z6884,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3262,(R (R (R Z7733 u40 40) u98 98) u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z4508,Z934,Z934⟩,⟨(R Z1656 u94 94),Z5500,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2696 u120 120),Z7047,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z352,Z3754,Z352,Z352⟩,⟨(R u30 Z1109 30),Z4708,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u57 Z2076 57),(R Z5780 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2915 57),(R (R Z7266 u40 40) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z603,Z4132,Z603,Z603⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5092 u36 36),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2351 u38 38),Z6336,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7467 u40 40) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5210,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u121 Z2523 121),Z6915,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3278 56),(R Z7767 u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3568,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z985,Z4552,Z985,Z985⟩,⟨Z1797,Z5599,Z1797,Z1797⟩,⟨(R u56 Z2754 56),Z7092,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z475,Z3828,Z475,Z475⟩,⟨(R Z1147 u94 94),Z4984,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6038 u77 77),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),(R Z7303 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4164,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1353,Z5114,Z1353,Z1353⟩,⟨Z2379,(R Z6548 u98 98),Z2379,Z2379⟩,⟨Z3186,(R (R Z7531 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z804,Z4360,Z804,Z804⟩,⟨(R u30 Z1512 30),Z5329,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2582,Z6940,Z2582,Z2582⟩,⟨Z3309,(R (R Z7812 u40 40) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3620,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z1025 68),Z4604,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1889 101),Z5660,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2802 u120 120),(R (R Z7149 u40 40) u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z498,Z3868,Z498,Z498⟩,⟨(R Z1196 u85 85),Z5033,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2224 44),Z6096,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2975 121),(R (R (R Z7375 u40 40) u77 77) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z710,Z4208,Z710,Z710⟩,⟨(R u91 Z1385 91),Z5139,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2421,(R (R Z6616 u40 40) u104 104),Z2421,Z2421⟩,⟨Z3233,(R Z7648 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4404,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1560 27),Z5387,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,Z6976,Z2630,Z2630⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z4472,Z921,Z921⟩,⟨Z1626,Z5462,Z1626,Z1626⟩,⟨Z2675,Z7025,Z2675,Z2675⟩⟩,⟨⟨(R Z297 u72 72),Z3729,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4670,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1970 37),(R Z5753 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2864 56),(R (R Z7207 u40 40) u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4096,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1219 56),(R Z5078 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2307 101),(R Z6272 u77 77),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3089,Z7428,Z3089,Z3089⟩⟩,⟨⟨Z757,(R Z4274 u36 36),Z757,Z757⟩,⟨(R u91 Z1423 91),Z5175,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2464,(R (R Z6893 u40 40) u104 104),Z2464,Z2464⟩,⟨(R u56 Z3266 56),(R (R (R Z7744 u40 40) u98 98) u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5525,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,(R Z7056 u77 77),Z2700,Z2700⟩⟩,⟨⟨(R u8 Z367 8),Z3776,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u30 Z1113 30),Z4728,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u121 Z2100 121),Z5800,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R (R Z7270 u40 40) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z621,Z4140,Z621,Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5099,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2356,(R (R Z6372 u40 40) u104 104),Z2356,Z2356⟩,⟨(R u121 Z3142 121),Z7477,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4322,Z784,Z784⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5221,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2537,(R (R Z6922 u77 77) u98 98),Z2537,Z2537⟩,⟨(R u56 Z3282 56),(R (R Z7773 u40 40) u104 104),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R Z4570 u36 36),Z1004,Z1004⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨(R u56 Z2768 56),Z7114,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z482,Z3835,Z482,Z482⟩,⟨Z1158,Z4995,Z1158,Z1158⟩,⟨(R (R Z2169 u98 98) u108 108),Z6048,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7333 u77 77) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4178,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1357,Z5118,Z1357,Z1357⟩,⟨Z2388,(R Z6564 u98 98),Z2388,Z2388⟩,⟨Z3196,(R (R Z7542 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z810,Z4372,Z810,Z810⟩,⟨(R u30 Z1516 30),Z5352,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2591 u98 98),Z6945,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R Z3315 u120 120),(R (R Z7816 u40 40) u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3637,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u68 Z1029 68),Z4616,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1893 101),Z5691,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2806,Z7167,Z2806,Z2806⟩⟩,⟨⟨Z504,Z3881,Z504,Z504⟩,⟨(R Z1200 u85 85),Z5041,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2230 44),Z6178,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2979 121),(R Z7385 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4220,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u91 Z1390 91),(R Z5148 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2431,(R (R Z6624 u40 40) u104 104),Z2431,Z2431⟩,⟨Z3240,Z7658,Z3240,Z3240⟩⟩,⟨⟨Z883,Z4420,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5409,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2641,(R (R (R Z6993 u40 40) u98 98) u104 104),Z2641,Z2641⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z4484,Z926,Z926⟩,⟨Z1642,(R Z5470 u36 36),Z1642,Z1642⟩,⟨Z2682,Z7031,Z2682,Z2682⟩⟩,⟨⟨(R u8 Z310 8),Z3743,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u21 Z1101 21),Z4682,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1974 37),(R Z5758 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2872 56),Z7234,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,⟨Z1229,Z5083,Z1229,Z1229⟩,⟨(R Z2325 u77 77),(R Z6290 u77 77),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R Z3101 u108 108),(R Z7449 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z768,Z4286,Z768,Z768⟩,⟨(R u91 Z1427 91),Z5180,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6901 u77 77),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3270,(R Z7755 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨(R u91 Z967 91),Z4530,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5587,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7064 u77 77),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3787,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1134,Z4945,Z1134,Z1134⟩,⟨Z2112,Z5829,Z2112,Z2112⟩,⟨(R u121 Z2935 121),Z7287,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4148,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5105 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,Z6394,Z2367,Z2367⟩,⟨Z3155,(R (R Z7504 u40 40) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z788 8),(R Z4330 u36 36),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1504 30),Z5266,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2557,(R Z6928 u77 77),Z2557,Z2557⟩,⟨Z3293,(R (R Z7804 u40 40) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3602,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1013 u4 4),(R Z4584 u36 36),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5624,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2786,(R Z7133 u98 98),Z2786,Z2786⟩⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,⟨Z1180,(R Z5013 u36 36),Z1180,Z1180⟩,⟨Z2207,(R (R Z6072 u40 40) u104 104),Z2207,Z2207⟩,⟨(R u57 Z2951 57),(R (R Z7356 u77 77) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4186,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1377 27),Z5126,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,Z6590,Z2404,Z2404⟩,⟨(R Z3206 u94 94),Z7555,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z819,(R Z4384 u36 36),Z819,Z819⟩,⟨(R u30 Z1520 30),Z5361,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2600,(R (R Z6951 u40 40) u104 104),Z2600,Z2600⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3644,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1033,Z4628,Z1033,Z1033⟩,⟨(R u101 Z1897 101),Z5700,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R (R Z7178 u77 77) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z509,Z4050,Z509,Z509⟩,⟨(R u8 Z1204 8),Z5061,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2239 44),(R (R Z6203 u40 40) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2998,(R Z7394 u77 77),Z2998,Z2998⟩⟩,⟨⟨Z724,Z4230,Z724,Z724⟩,⟨Z1394,(R Z5154 u36 36),Z1394,Z1394⟩,⟨Z2435,Z6668,Z2435,Z2435⟩,⟨Z3247,(R (R Z7664 u40 40) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z901,Z4428,Z901,Z901⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,(R Z6998 u98 98),Z2646,Z2646⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,Z4496,Z930,Z930⟩,⟨Z1652,Z5491,Z1652,Z1652⟩,⟨Z2689,Z7039,Z2689,Z2689⟩⟩,⟨⟨(R Z347 u72 72),Z3749,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1105 21),Z4690,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),(R Z5765 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2881 56),(R Z7252 u98 98),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z592,Z4124,Z592,Z592⟩,⟨(R Z1249 u120 120),Z5088,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2342,(R (R Z6319 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u57 Z3106 57),(R (R Z7463 u40 40) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z773 u77 77),Z4296,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1446,Z5185,Z1446,Z1446⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6909 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3274,(R Z7762 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4544,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z5591,Z1765,Z1765⟩,⟨(R u101 Z2734 101),(R Z7085 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z455 u77 77),Z3817,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4959,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 Z2132 44),Z5860,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u121 Z2939 121),(R (R Z7297 u77 77) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,Z4156,Z673,Z673⟩,⟨(R u30 Z1324 30),Z5109,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2374,(R (R Z6462 u40 40) u104 104),Z2374,Z2374⟩,⟨(R u30 Z3174 30),(R (R (R Z7523 u40 40) u98 98) u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u8 Z795 8),Z4346,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1508 30),Z5296,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2571,Z6932,Z2571,Z2571⟩,⟨Z3300,(R (R Z7808 u40 40) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u68 Z1018 68),Z4595,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1882 37),Z5641,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2798,(R (R Z7137 u40 40) u104 104),Z2798,Z2798⟩⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,⟨Z1184,Z5022,Z1184,Z1184⟩,⟨(R Z2219 u108 108),Z6084,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2955 57),(R (R (R Z7371 u40 40) u77 77) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z689,Z4198,Z689,Z689⟩,⟨(R u91 Z1381 91),Z5131,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,(R (R Z6608 u40 40) u104 104),Z2414,Z2414⟩,⟨(R Z3210 u94 94),Z7564,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z827 u72 72),Z4392,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1553,(R Z5377 u36 36),Z1553,Z1553⟩,⟨Z2621,Z6957,Z2621,Z2621⟩,Z3341⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3661,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),Z4648,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1902 101),Z5730,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2854 u120 120),(R Z7186 u77 77),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4066,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u56 Z1210 56),Z5066,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6220,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7403 u40 40) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z732,Z4248,Z732,Z732⟩,⟨(R u27 Z1398 27),Z5159,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2441 44),Z6690,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3257,Z7674,Z3257,Z3257⟩⟩,⟨⟨Z909,Z4444,Z909,Z909⟩,⟨(R u91 Z1592 91),Z5443,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2651,(R (R Z7010 u40 40) u104 104),Z2651,Z2651⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,Z4464,Z916,Z916⟩,⟨(R u30 Z1620 30),Z5457,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u56 Z2660 56),(R (R Z7015 u40 40) u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3670,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4664,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1941 101),Z5750,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2860 56),Z7199,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4088,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1216 56),Z5074,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z2291 37),(R (R Z6256 u77 77) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z7424 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z739,Z4264,Z739,Z739⟩,⟨(R u27 Z1403 27),Z5169,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2451,(R Z6885 u77 77),Z2451,Z2451⟩,⟨Z3263,(R Z7737 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z4512,Z935,Z935⟩,⟨Z1657,Z5507,Z1657,Z1657⟩,⟨Z2697,Z7049,Z2697,Z2697⟩⟩,⟨⟨(R u8 Z355 8),Z3756,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u30 Z1110 30),Z4722,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u57 Z2080 57),Z5789,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2916 57),(R (R Z7267 u40 40) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4134,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5093,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2353 u38 38),Z6344,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),Z7474,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4316,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R Z5212 u36 36),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R u121 Z2525 121),(R Z6917 u77 77),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3279 56),(R (R Z7770 u40 40) u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3572,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z989,(R Z4564 u36 36),Z989,Z989⟩,⟨Z1799,Z5600,Z1799,Z1799⟩,⟨Z2758,(R Z7108 u98 98),Z2758,Z2758⟩⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,⟨Z1148,Z4988,Z1148,Z1148⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6040 u77 77),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),(R Z7304 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z678,Z4166,Z678,Z678⟩,⟨(R Z1354 u94 94),Z5115,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2380,(R Z6554 u98 98),Z2380,Z2380⟩,⟨Z3187,Z7537,Z3187,Z3187⟩⟩,⟨⟨Z806,Z4362,Z806,Z806⟩,⟨(R u30 Z1513 30),Z5333,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2585,Z6942,Z2585,Z2585⟩,⟨(R Z3311 u120 120),(R (R Z7813 u40 40) u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3632,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1026,Z4610,Z1026,Z1026⟩,⟨(R u101 Z1890 101),Z5661,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2803 u120 120),(R (R Z7150 u40 40) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,⟨(R Z1197 u85 85),Z5036,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z6138 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z7376 u40 40) u77 77) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,Z4210,Z712,Z712⟩,⟨(R u91 Z1387 91),Z5141,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,(R (R Z6618 u40 40) u104 104),Z2427,Z2427⟩,⟨Z3234,(R Z7649 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z859 65),Z4410,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),Z5390,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,Z6978,Z2632,Z2632⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3447,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R Z4474 u36 36),Z922,Z922⟩,⟨Z1631,(R Z5465 u36 36),Z1631,Z1631⟩,⟨Z2676,Z7026,Z2676,Z2676⟩⟩,⟨⟨Z298,Z3733,Z298,Z298⟩,⟨(R u21 Z1098 21),Z4672,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1971 37),(R Z5754 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2866 56),(R Z7228 u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4098,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5079,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u101 Z2310 101),(R Z6276 u77 77),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,Z7429,Z3096,Z3096⟩⟩,⟨⟨Z758,Z4278,Z758,Z758⟩,⟨(R u91 Z1424 91),Z5176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2465,Z6897,Z2465,Z2465⟩,⟨Z3267,(R (R (R Z7745 u40 40) u98 98) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5535,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z7058 u77 77) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u40 40),Z3780,(R (R u8 (R Z378 u4 4) 8) u40 40),(R (R u8 (R Z378 u4 4) 8) u40 40)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z5808,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),(R (R Z7271 u40 40) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,Z4142,Z637,Z637⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5100,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2358,Z6378,Z2358,Z2358⟩,⟨(R u121 Z3143 121),Z7483,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4324,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1501 30),Z5235,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2541,(R (R (R Z6924 u40 40) u77 77) u104 104),Z2541,Z2541⟩,⟨Z3283,(R (R Z7774 u40 40) u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R Z1010 u4 4),(R Z4572 u36 36),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1815,(R Z5615 u36 36),Z1815,Z1815⟩,⟨Z2771,Z7116,Z2771,Z2771⟩⟩,⟨⟨Z483,Z3837,Z483,Z483⟩,⟨(R u21 Z1162 21),Z5005,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2170,(R (R Z6069 u40 40) u104 104),Z2170,Z2170⟩,⟨(R u57 Z2948 57),(R (R (R Z7335 u40 40) u77 77) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z682,Z4180,Z682,Z682⟩,⟨(R Z1358 u94 94),Z5120,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2389,(R (R Z6570 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3198,(R (R Z7543 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z813,Z4374,Z813,Z813⟩,⟨(R u30 Z1517 30),Z5357,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2592 u98 98),Z6947,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R Z3316 u120 120),(R (R Z7817 u40 40) u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3639,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1030,Z4620,Z1030,Z1030⟩,⟨(R u101 Z1894 101),Z5693,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2811 56),Z7168,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,⟨Z1201,Z5044,Z1201,Z1201⟩,⟨(R u44 Z2233 44),Z6180,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),(R Z7386 u77 77),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4224,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u91 Z1391 91),(R Z5150 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2432,(R (R Z6626 u40 40) u104 104),Z2432,Z2432⟩,⟨Z3241,(R (R Z7661 u40 40) u104 104),Z3241,Z3241⟩⟩,⟨⟨Z894,Z4422,Z894,Z894⟩,⟨(R u27 Z1572 27),Z5420,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2642,(R Z6995 u98 98),Z2642,Z2642⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z4488,Z927,Z927⟩,⟨Z1649,Z5474,Z1649,Z1649⟩,⟨Z2683,Z7032,Z2683,Z2683⟩⟩,⟨⟨(R Z326 u5 5),Z3745,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1102 21),Z4684,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1995 101),(R Z5760 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2874 56),Z7235,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨Z1232,Z5085,Z1232,Z1232⟩,⟨Z2329,Z6296,Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R Z7450 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z770,Z4288,Z770,Z770⟩,⟨(R u91 Z1428 91),Z5181,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6902,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3271,(R Z7756 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4532,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5588 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7074 u40 40) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z429,Z3810,Z429,Z429⟩,⟨Z1137,Z4953,Z1137,Z1137⟩,⟨Z2117,Z5850,Z2117,Z2117⟩,⟨(R u121 Z2936 121),Z7292,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4150 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨Z2368,Z6396,Z2368,Z2368⟩,⟨Z3158,Z7506,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z791 8),(R Z4332 u36 36),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1505 30),(R Z5272 u36 36),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2560,(R Z6929 u77 77),Z2560,Z2560⟩,⟨Z3294,(R (R Z7805 u40 40) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3603,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1014 u4 4),(R Z4588 u36 36),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1878 37),Z5630,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2788,(R Z7134 u98 98),Z2788,Z2788⟩⟩,⟨⟨Z488,Z3858,Z488,Z488⟩,⟨Z1181,(R Z5014 u36 36),Z1181,Z1181⟩,⟨Z2211,Z6078,Z2211,Z2211⟩,⟨(R u57 Z2952 57),(R (R Z7358 u77 77) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z686,Z4188,Z686,Z686⟩,⟨(R u91 Z1378 91),Z5127,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2406,(R (R Z6605 u40 40) u104 104),Z2406,Z2406⟩,⟨(R Z3207 u94 94),Z7559,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z822,Z4386,Z822,Z822⟩,⟨(R u30 Z1521 30),Z5366,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2604,Z6954,Z2604,Z2604⟩,⟨Z3326,Z7848,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3645,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u68 Z1034 68),Z4638,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1898 101),Z5718,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,(R (R (R Z7180 u40 40) u77 77) u104 104),Z2832,Z2832⟩⟩,⟨⟨Z510,Z4052,Z510,Z510⟩,⟨(R u8 Z1207 8),(R Z5063 u36 36),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2242 44),(R (R Z6204 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7397 u77 77),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z726,Z4232,Z726,Z726⟩,⟨(R u27 Z1395 27),(R Z5155 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2436 44),Z6674,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3251,(R (R Z7665 u40 40) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z904,(R Z4432 u36 36),Z904,Z904⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2647,(R Z7000 u98 98),Z2647,Z2647⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,Z4502,Z931,Z931⟩,⟨(R Z1653 u94 94),Z5492,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2693,Z7041,Z2693,Z2693⟩⟩,⟨⟨(R Z348 u72 72),Z3750,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u30 Z1106 30),Z4692,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1999 101),(R Z5771 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R Z2882 u40 40) 56),(R Z7253 u98 98),(R u56 (R Z2882 u40 40) 56),(R u56 (R Z2882 u40 40) 56)⟩⟩,⟨⟨(R u68 Z593 68),Z4126,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5089,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2345,(R (R Z6320 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u57 Z3110 57),(R (R Z7464 u40 40) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z774 u77 77),Z4302,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1447,Z5190,Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z6911,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3275 56),(R Z7763 u98 98),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),Z4546,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1786 u36 36),Z5592,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),(R (R Z7087 u40 40) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨(R Z1144 u85 85),Z4972,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2135,Z5872,Z2135,Z2135⟩,⟨(R u121 Z2940 121),(R (R (R Z7299 u40 40) u77 77) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4158,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1325 30),Z5110,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2376,(R (R Z6464 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u30 Z3176 30),(R Z7525 u98 98),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z796,Z4348,Z796,Z796⟩,⟨(R u30 Z1509 30),Z5297,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2574,Z6934,Z2574,Z2574⟩,⟨Z3302,(R (R Z7809 u40 40) u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z4596,Z1019,Z1019⟩,⟨(R u37 Z1883 37),Z5654,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2799,(R (R Z7146 u40 40) u104 104),Z2799,Z2799⟩⟩,⟨⟨Z495,Z3862,Z495,Z495⟩,⟨Z1193,Z5026,Z1193,Z1193⟩,⟨(R Z2220 u108 108),Z6086,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2956 57),(R (R (R Z7372 u40 40) u77 77) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4200,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1382 91),Z5132,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2415,(R (R Z6610 u40 40) u104 104),Z2415,Z2415⟩,⟨Z3211,Z7566,Z3211,Z3211⟩⟩,⟨⟨(R Z828 u72 72),Z4396,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1554 27),(R Z5379 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2623,(R Z6972 u98 98),Z2623,Z2623⟩,Z3372⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3663,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4650,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5735,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2855 u120 120),Z7188,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z528 27),Z4068,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5067,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2276,Z6222,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7405,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,Z4250,Z733,Z733⟩,⟨(R u27 Z1399 27),Z5162,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2442 44),Z6694,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3258,Z7675,Z3258,Z3258⟩⟩,⟨⟨Z910,Z4446,Z910,Z910⟩,⟨(R u91 Z1596 91),Z5447,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2652 56),(R (R Z7011 u40 40) u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z918,Z4468,Z918,Z918⟩,⟨(R u30 Z1621 30),Z5458,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2662,Z7022,Z2662,Z2662⟩⟩,⟨⟨(R Z295 u72 72),Z3726,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨Z1958,Z5751,Z1958,Z1958⟩,⟨(R u56 Z2861 56),Z7200,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4092,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5076,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2299,(R (R (R Z6262 u40 40) u77 77) u104 104),Z2299,Z2299⟩,⟨(R u44 Z3069 44),Z7425,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z749,Z4268,Z749,Z749⟩,⟨(R u91 Z1421 91),Z5171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2454 44),Z6887,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3264,(R (R (R Z7742 u40 40) u98 98) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R Z4514 u36 36),Z936,Z936⟩,⟨(R Z1658 u94 94),(R Z5511 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2698 u120 120),(R Z7053 u77 77),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3761,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1111,Z4724,Z1111,Z1111⟩,⟨(R u121 Z2093 121),Z5793,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),(R (R Z7268 u40 40) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4136,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5095,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),Z6354,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),Z7475,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4318,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5214,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2529 121),(R Z6918 u77 77),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,(R (R Z7771 u40 40) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R Z4566 u36 36),Z990,Z990⟩,⟨Z1801,Z5601,Z1801,Z1801⟩,⟨(R u56 Z2764 56),(R (R Z7110 u40 40) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨(R u21 Z1151 21),Z4989,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6044,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R Z7305 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4168,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1355 u94 94),Z5116,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2381,(R Z6556 u98 98),Z2381,Z2381⟩,⟨Z3192,(R (R Z7540 u40 40) u104 104),Z3192,Z3192⟩⟩,⟨⟨Z807,Z4364,Z807,Z807⟩,⟨(R u30 Z1514 30),Z5334,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2588 u98 98),Z6943,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3312 u120 120),(R (R Z7814 u40 40) u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3633,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u68 Z1027 68),Z4612,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1891 101),(R Z5669 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,(R (R Z7151 u40 40) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨(R Z1198 u85 85),Z5039,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z6140 u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2977 121),(R Z7383 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z715,Z4212,Z715,Z715⟩,⟨(R u91 Z1388 91),Z5145,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2429,(R (R Z6620 u40 40) u104 104),Z2429,Z2429⟩,⟨Z3236,(R Z7650 u98 98),Z3236,Z3236⟩⟩,⟨⟨(R u65 Z866 65),Z4412,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5403,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2633,Z6979,Z2633,Z2633⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R Z4476 u36 36),Z924,Z924⟩,⟨Z1640,(R Z5467 u36 36),Z1640,Z1640⟩,⟨Z2677,Z7029,Z2677,Z2677⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨(R u21 Z1099 21),Z4674,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1972 37),(R Z5755 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2868 56),(R (R Z7230 u40 40) u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4100,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5081,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u101 Z2313 101),(R Z6278 u77 77),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3099 u108 108),Z7432,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z759,Z4280,Z759,Z759⟩,⟨(R u91 Z1425 91),Z5177,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,Z6898,Z2471,Z2471⟩,⟨Z3268,(R (R (R Z7746 u40 40) u98 98) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z959,Z4526,Z959,Z959⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5570,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7060 u40 40) u77 77) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z3784,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u30 Z1115 30),Z4912,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2106 121),Z5820,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7279,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4144,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5101,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,Z6382,Z2361,Z2361⟩,⟨(R u121 Z3144 121),Z7486,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4326,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1502 30),Z5236,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2553,(R Z6926 u77 77),Z2553,Z2553⟩,⟨(R u56 Z3284 56),(R (R Z7775 u40 40) u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1011,(R Z4578 u36 36),Z1011,Z1011⟩,⟨Z1817,Z5618,Z1817,Z1817⟩,⟨(R Z2778 u38 38),(R (R (R Z7129 u40 40) u98 98) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z484,Z3839,Z484,Z484⟩,⟨(R u21 Z1164 21),Z5006,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2172 44),(R (R Z6070 u40 40) u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2949 57),(R Z7337 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4182,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1364 27),Z5124,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2392,(R (R Z6572 u40 40) u104 104),Z2392,Z2392⟩,⟨Z3201,(R (R Z7544 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z815,Z4376,Z815,Z815⟩,⟨(R u30 Z1518 30),Z5358,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2593 u98 98),(R Z6949 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3317,Z7836,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3641,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R u68 Z1031 68),Z4624,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1895 101),Z5695,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2813 56),Z7170,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,⟨Z1202,Z5057,Z1202,Z1202⟩,⟨(R u44 Z2235 44),(R (R Z6201 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2981 121),(R Z7387 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),Z4226,(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u91 Z1392 91),(R Z5151 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2433,(R (R Z6628 u40 40) u104 104),Z2433,Z2433⟩,⟨Z3245,(R (R Z7662 u40 40) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z896,Z4424,Z896,Z896⟩,⟨(R u91 Z1580 91),Z5424,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2644,(R Z6996 u98 98),Z2644,Z2644⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4490,Z928,Z928⟩,⟨Z1650,Z5481,Z1650,Z1650⟩,⟨Z2687,Z7033,Z2687,Z2687⟩⟩,⟨⟨Z345,Z3746,Z345,Z345⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4686,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u101 Z1996 101),(R Z5761 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2877 56),(R (R (R Z7249 u40 40) u98 98) u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u44 Z578 44),Z4120,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1238,Z5086,Z1238,Z1238⟩,⟨Z2339,(R (R Z6317 u40 40) u104 104),Z2339,Z2339⟩,⟨(R Z3103 u108 108),(R (R Z7453 u40 40) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z771 u77 77),Z4290,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u91 Z1429 91),Z5182,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2485 u104 104),Z6903,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u56 Z3272 56),(R Z7758 u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4536,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5589,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),Z7076,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨(R u44 Z2128 44),Z5851,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2937 121),(R Z7293 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,(R Z4152 u36 36),Z671,Z671⟩,⟨(R u30 Z1318 30),Z5107,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2369,(R Z6454 u98 98),Z2369,Z2369⟩,⟨(R u30 Z3167 30),Z7509,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u8 Z792 8),Z4336,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1506 30),Z5286,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2563,(R Z6930 u77 77),Z2563,Z2563⟩,⟨Z3296,(R (R Z7806 u40 40) u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3604,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1015 u4 4),Z4592,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1879 37),Z5636,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2796,(R Z7135 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z489,Z3859,Z489,Z489⟩,⟨Z1182,(R Z5018 u36 36),Z1182,Z1182⟩,⟨Z2214,Z6080,Z2214,Z2214⟩,⟨(R u57 Z2953 57),(R (R Z7359 u77 77) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4192,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1379 91),(R Z5128 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,(R (R Z6606 u40 40) u104 104),Z2407,Z2407⟩,⟨(R Z3208 u94 94),Z7562,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z824 u72 72),Z4388,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1524 30),(R Z5373 u36 36),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2606,Z6955,Z2606,Z2606⟩,⟨Z3327,Z7849,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3647,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u68 Z1035 68),Z4640,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1899 101),Z5723,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R Z7182 u77 77),Z2850,Z2850⟩⟩,⟨⟨Z511,Z4054,Z511,Z511⟩,⟨(R u56 Z1208 56),Z5064,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6210,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7399,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,Z4236,Z728,Z728⟩,⟨(R u27 Z1396 27),Z5157,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,Z6676,Z2438,Z2438⟩,⟨Z3252,(R (R Z7666 u40 40) u104 104),Z3252,Z3252⟩⟩,⟨⟨Z906,Z4436,Z906,Z906⟩,⟨(R u91 Z1590 91),Z5436,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2648 56),(R (R Z7001 u40 40) u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4504,Z932,Z932⟩,⟨(R Z1654 u94 94),Z5493,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2694 u120 120),(R Z7043 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3752,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1107,Z4700,Z1107,Z1107⟩,⟨(R u101 Z2000 101),(R Z5774 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R Z2884 u40 40) 56),(R Z7254 u98 98),(R u56 (R Z2884 u40 40) 56),(R u56 (R Z2884 u40 40) 56)⟩⟩,⟨⟨(R u68 Z596 68),Z4128,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5090,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2348,Z6326,Z2348,Z2348⟩,⟨(R u57 Z3112 57),(R (R Z7465 u40 40) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z775,Z4304,Z775,Z775⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5191,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u57 Z2493 57),Z6912,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3276,(R Z7764 u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1787 u36 36),Z5595,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z7089,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨(R (R Z1145 u85 85) u94 94),Z4979,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2150,Z6034,Z2150,Z2150⟩,⟨(R u121 Z2941 121),(R Z7301 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,Z4160,Z675,Z675⟩,⟨Z1331,Z5112,Z1331,Z1331⟩,⟨Z2377,(R (R (R Z6538 u40 40) u98 98) u104 104),Z2377,Z2377⟩,⟨(R u30 Z3178 30),(R Z7527 u98 98),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u8 Z797 8),Z4352,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1510 30),Z5322,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2578,(R Z6936 u98 98),Z2578,Z2578⟩,⟨Z3303,(R (R Z7810 u40 40) u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u68 Z1021 68),Z4598,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1885 37),Z5655,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2800 u120 120),(R (R Z7147 u40 40) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z496,Z3864,Z496,Z496⟩,⟨Z1194,Z5027,Z1194,Z1194⟩,⟨(R Z2221 u108 108),Z6088,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z7373 u40 40) u77 77) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4204,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1383 91),Z5135,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,(R (R Z6612 u40 40) u104 104),Z2418,Z2418⟩,⟨Z3219,(R (R (R Z7644 u40 40) u98 98) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z829 u72 72),Z4398,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z5382,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,Z6973,Z2626,Z2626⟩,Z3375⟩⟩,⟨⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4652,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5736,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2856 u120 120),(R Z7192 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4072,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1212,Z5070,Z1212,Z1212⟩,⟨(R u37 Z2278 37),(R Z6236 u77 77),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7407,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z735,Z4252,Z735,Z735⟩,⟨(R u27 Z1400 27),Z5163,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,Z6696,Z2445,Z2445⟩,⟨Z3259,Z7683,Z3259,Z3259⟩⟩,⟨⟨Z911,Z4448,Z911,Z911⟩,⟨(R u91 Z1597 91),Z5451,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2654 56),(R (R Z7012 u40 40) u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41662 ok41662)
