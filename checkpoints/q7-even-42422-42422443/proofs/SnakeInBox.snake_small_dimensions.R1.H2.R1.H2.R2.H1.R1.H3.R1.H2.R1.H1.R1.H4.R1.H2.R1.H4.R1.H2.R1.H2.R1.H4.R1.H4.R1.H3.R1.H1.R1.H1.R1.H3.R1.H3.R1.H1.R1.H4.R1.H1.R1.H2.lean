import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9445723842328297963546) (lf 57349)) (node (lf 125906229436549) (lf 7822122132363240767512) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 806222407751811080) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846266603) (lf 7305757404690416893960) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309476966532) (lf 13087473688) (lf 8191345250811324891172) (lf 756688309476966532)) (node (lf 15906250925) (lf 9297969746852769595420) (lf 15906250925) (lf 15906250925)) (node (lf 15906480269) (lf 16577200160) (lf 15906480269) (lf 15906480269)) (node (lf 2023603) (lf 6493992581253686394892) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 1117019164512288870) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466515) (lf 9150539916047970631720) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 1112497970618089508) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 8117288046444081840142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592731) (lf 117659287601196) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860077) (lf 954873084648259642) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 5682227753418909384712) (lf 6510338141) (lf 6510338141)) (node (lf 3178761) (lf 103365904662576) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3244381) (lf 8117360113933724549152) (lf 1204359)) (node (lf 15503515783) (lf 8412471985918548705304) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 1071955126732570632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16980484331) (lf 8781650052977196253192) (lf 16980484331) (lf 16980484331))) (node (node (lf 112161729912964) (lf 15436636262) (lf 8191246178216592326704) (lf 112161729912964)) (node (lf 8707709976289488437388) (lf 8486529180390187106332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972559) (lf 14765416540) (lf 14966972559) (lf 14966972559)) (node (lf 16712114357) (lf 9445525676248111906828) (lf 16712114357) (lf 16712114357))) (node (node (lf 18143888236557) (lf 125354526933016) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 9371981909726180720680) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 1112511165563125808) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634747966) (lf 846754799835119630) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342732825) (lf 116560715481146) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 9150620994035402981440) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490593) (lf 639585918440816648) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326223) (lf 14764703812) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 9445624766435030515744) (lf 11074117765)) (node (lf 101716705222793) (lf 1144024266716463128) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027736546106338197510) (lf 891811141905858572) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503516619794991923246) (lf 87970325725196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570224147) (lf 774711499381112872) (lf 999920069864292420) (lf 5570224147)) (node (lf 16040452263) (lf 8412724190796216795166) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1112510064575086618) (lf 14698569875) (lf 14698569875)) (node (lf 1056889) (lf 9445624755439914237964) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730843) (lf 136349911810076) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 7896161321232462676012) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 108863664209988) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023611969) (lf 8781713106670514438158) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454621) (lf 15302459492) (lf 123708011454621) (lf 123708011454621)) (node (lf 103915996946589) (lf 1117019164847833190) (lf 103915996946589) (lf 103915996946589)) (node (lf 6778560549) (lf 130851011411976) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 140752387571806) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 8781442902787499622436) (lf 13355901063)) (node (lf 128655344107682) (lf 8264852999531353325596) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695949) (lf 720654013691068430) (lf 1695949) (lf 1695949)) (node (lf 16040960177) (lf 7305604284502109274124) (lf 16040960177) (lf 16040960177))) (node (node (lf 1677910025) (lf 963886881576763476) (lf 9445804931310846591046) (lf 1677910025)) (node (lf 11879702701) (lf 8412553059507934543912) (lf 11879702701) (lf 11879702701)) (node (lf 1108003719927611542) (lf 135800424005664) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114816731) (lf 9530015758) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882882575) (lf 102265856147496) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550665754) (lf 1035937877135769646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664121374) (lf 1112518863621029958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224751809) (lf 10737975328) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 9298185957018279116896) (lf 12953575611) (lf 12953575611)) (node (lf 1108012517094375590) (lf 6493992579054663139336) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391803) (lf 792718201376342042) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 9445795899922336022554) (lf 90119)) (node (lf 8412526037914533249156) (lf 6346391613663047041048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 738665109102297096) (lf 141300197744801) (lf 141300197744801)) (node (lf 1958123) (lf 999873890375729160) (lf 1958123) (lf 1958123))) (node (node (lf 900812294652502148) (lf 13087637548) (lf 8707863092075386617892) (lf 900812294652502148)) (node (lf 12684992653) (lf 8265006121918684200988) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 11811577904) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 8117306059743079727116) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1144050653250650179) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 9150548923247225389096) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 999897534573559844) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527069) (lf 6493992582353198022670) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191075032088930599054) (lf 136350985551916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 9150620990736868098106) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338081) (lf 6936606350433440595976) (lf 6510338081) (lf 6510338081)) (node (lf 3326217) (lf 122057602613296) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3162463) (lf 846764695439769632) (lf 1597587)) (node (lf 26940786647049) (lf 7822194189957278826520) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 806222408020246540) (lf 581699) (lf 581699)) (node (lf 15906676909) (lf 9445804897225986129928) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961448981879698046982) (lf 17047249022) (lf 8781641067768174051376) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 9298194926834138529820) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101173961) (lf 16577822828) (lf 15101173961) (lf 15101173961)) (node (lf 16443547861) (lf 8707709956493916209164) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 139648178307096) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466519) (lf 8412499018511429255212) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 1112519961656279088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140203773386943) (lf 999877188910612494) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625612834976808796184) (lf 13423345728) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472891) (lf 1035944475950366804) (lf 139101174472891) (lf 139101174472891)) (node (lf 17248821409) (lf 8781289765007005958152) (lf 17248821409) (lf 17248821409)) (node (lf 3326235) (lf 17180917828) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 9445723845626832846880) (lf 2617319431)) (node (lf 828755251310133384) (lf 9150539907251877609496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7896134315035445444742) (lf 999897532962947084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114718443) (lf 9395798028) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080579607) (lf 109964250579008) (lf 1062971565098647620) (lf 2080579607)) (node (lf 131403384938639) (lf 8412490009113151242280) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283858) (lf 1071941381091909658) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153058410315284664) (lf 9445723834631716569100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730829) (lf 13423067166) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622761) (lf 8265105209906579554348) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 135804584968260) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926620958785) (lf 96767358402586) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1008911880453079196) (lf 17047289982) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697964) (lf 9150548947436481200212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134156258156770) (lf 693629113969360904) (lf 134156258156770) (lf 134156258156770)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 8781496945983028166692) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 8412471988117571960860) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695939) (lf 846754799298174990) (lf 1695939) (lf 1695939)) (node (lf 1941681) (lf 8781343810401557757964) (lf 1941681) (lf 1941681))) (node (node (lf 101715631349897) (lf 1008923977362178134) (lf 8781713149551467921500) (lf 101715631349897)) (node (lf 106114751766697) (lf 8265006128515753967656) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 1062937480237834272) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 129751902421006) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 117659019165736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325083) (lf 7084387492795500675124) (lf 12819325083) (lf 12819325083)) (node (lf 123710025195679) (lf 1071977669606621276) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018081) (lf 129753110380576) (lf 17249018081) (lf 17249018081))) (node (node (lf 95119098552483) (lf 139653010145376) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325103) (lf 9372063005305799114848) (lf 12819325103) (lf 12819325103)) (node (lf 6913040425) (lf 8117306057544056471560) (lf 6913040425) (lf 6913040425)) (node (lf 3350935) (lf 846761396904886298) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 7305649331493499338784) (lf 286739)) (node (lf 6912598055) (lf 8412426949922274918424) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 846775145363636232) (lf 106115557105825) (lf 106115557105825)) (node (lf 68726792478765) (lf 8117459179931387346952) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 13087801408) (lf 9445804912619148918820) (lf 1155085)) (node (lf 97318390243469) (lf 963880281889751068) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 12616958003) (lf 1695943) (lf 1695943)) (node (lf 2007157) (lf 9445471633052583362572) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820755) (lf 92369177608216) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002857885867424759972) (lf 9298167911833444024360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 1153019921904435236) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131228) (lf 8117306060842591354894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 125356003328046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33538661785629) (lf 1117002671636545600) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313249) (lf 8190984947447971807240) (lf 70925010313249) (lf 70925010313249)) (node (lf 3260685) (lf 12617023548) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3318163) (lf 891800691847757856) (lf 872488965)) (node (lf 31339370061833) (lf 9150359763266782461976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1859779) (lf 806232303625043980) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 6493893502061884063756) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044522893318) (lf 963877532842246168) (lf 1062952873400762428) (lf 81605370723245044522893318)) (node (lf 11879702695) (lf 7822176178857304195102) (lf 11879702695) (lf 11879702695)) (node (lf 123159128408264) (lf 17181892736) (lf 123159128408264) (lf 123159128408264)) (node (lf 1040503) (lf 999876089398984716) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 98966515908636) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 7084387488397454164012) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 1112497972228702268) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881518900173848766) (lf 8117459183229922230286) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756967207516209176) (lf 125357211287616) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 1008923977697722454) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 90169080578056) (lf 15772459235) (lf 15772459235)) (node (lf 3211553) (lf 130855172161606) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9445795903220870905888) (lf 4765048839)) (node (lf 12550791341) (lf 9371909843336049639448) (lf 12550791341) (lf 12550791341)) (node (lf 13490512009) (lf 1112519959240359948) (lf 13490512009) (lf 13490512009)) (node (lf 17114718415) (lf 129751768203276) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429659287) (lf 1135014321366990912) (lf 8191345269503022563398) (lf 14429659287)) (node (lf 26941189365801) (lf 8412499016312405999656) (lf 26941189365801) (lf 26941189365801)) (node (lf 16376365269) (lf 792721498770374688) (lf 16376365269) (lf 16376365269)) (node (lf 8523849851) (lf 8781713105571002810380) (lf 8523849851) (lf 8523849851))) (node (node (lf 8117414157133615939724) (lf 125354929586206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526425) (lf 8486511174787770613804) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 135805658841156) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 120956614574106) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 9298167936022699835476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260004) (lf 9445426594857286320136) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424565) (lf 8707583863400931000346) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188972293469052932) (lf 3383707) (lf 1062939679261229092) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 6862963500321660567580) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 1112510063769780238) (lf 1925315) (lf 1925315)) (node (lf 2023669) (lf 6936696424625011425292) (lf 2023669) (lf 2023669))) (node (node (lf 101165338640520) (lf 1026943873429831776) (lf 9445795937305731367006) (lf 101165338640520)) (node (lf 1466419) (lf 9371810772940340330536) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 1112519960582537248) (lf 8120967253) (lf 8120967253)) (node (lf 70926889361469) (lf 6493947546356924235790) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357582479) (lf 136350717116456) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 9298023803242437673012) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 1071986465699643500) (lf 140202699579551) (lf 140202699579551)) (node (lf 9482770506747171569856) (lf 103365099356196) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125906229436579) (lf 139653278580836) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 9372063007504822370404) (lf 17114325167) (lf 17114325167)) (node (lf 197918938923048) (lf 9445471630853560107016) (lf 197918938923048) (lf 197918938923048)) (node (lf 3522881) (lf 999883785980379162) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 8781388857392947822624) (lf 1106053)) (node (lf 11745419427) (lf 7084306412609045069848) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1112510063367127048) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639378441399517228) (lf 8707854069482969071624) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9887652997285959254020) (lf 14362894422) (lf 990888681219326000) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 9298113862040845713436) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 2023492) (lf 14966972615) (lf 14966972615)) (node (lf 8389566517) (lf 8117360102938608271372) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983952629915) (lf 13423018008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93696104730989123072213014) (lf 9298185926231953539112) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 891811144321777712) (lf 16846119067) (lf 16846119067)) (node (lf 9335178535360133824700) (lf 792711604306575374) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 53328528793629) (lf 102266661453876) (lf 53328528793629) (lf 53328528793629)) (node (lf 95507501207548606221221916) (lf 9298167925027583557696) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490653) (lf 78074452492296) (lf 141302345490653) (lf 141302345490653)) (node (lf 3211535) (lf 129754989428796) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 1071944679626932256) (lf 4630618117)) (node (lf 97318121824393) (lf 954873082366558232) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 1112485874379390988) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438291503) (lf 8190993956846249820172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 113261375774854) (lf 1116999920173121560) (lf 990900775847247940) (lf 113261375774854)) (node (lf 97318524477583) (lf 954873082769211422) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 792718200235491354) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 8117459182130410602508) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638235) (lf 117658213859356) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 9298023798844391161900) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 999902477677985843) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841377) (lf 8781641049076476379150) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 1144031966519083094) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069)) (node (lf 3391779) (lf 130856648556636) (lf 3391779) (lf 3391779)))) (node (node (node (lf 13355786375) (lf 3391859) (lf 7305703376888051138596) (lf 13355786375)) (node (lf 15772115119) (lf 9371954879332323426328) (lf 15772115119) (lf 15772115119)) (node (lf 876623) (lf 12013649934) (lf 876623) (lf 876623)) (node (lf 140203773485231) (lf 6051225687487578062860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 123158725681248) (lf 8707863110767084290118) (lf 14429708439)) (node (lf 1369129474381430828) (lf 9150395800859894513704) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 846775146974248992) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599019) (lf 87970459942926) (lf 16980599019) (lf 16980599019))) (node (node (lf 18144022454287) (lf 139648580960286) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 9371972904725949218860) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 1112510067527876678) (lf 69825498701855) (lf 69825498701855)) (node (lf 17249067233) (lf 140747824168986) (lf 17249067233) (lf 17249067233))) (node (node (lf 1859747) (lf 123159664394326) (lf 1859747) (lf 1859747)) (node (lf 4228341791) (lf 8486511197877514797142) (lf 4228341791) (lf 4228341791)) (node (lf 7449927719) (lf 720650711733633032) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 8191093043734633545754) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92919001325701) (lf 3211649) (lf 8191246171619522560036) (lf 92919001325701)) (node (lf 59927477723149) (lf 7822203199355556839452) (lf 59927477723149) (lf 59927477723149)) (node (lf 1941709) (lf 1152999578522771470) (lf 1941709) (lf 1941709)) (node (lf 2007219) (lf 8191075021639542636556) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 1135030264486920288) (lf 32437673631771) (lf 32437673631771)) (node (lf 417811) (lf 1117002670025932840) (lf 417811) (lf 417811)) (node (lf 1549304248956272724) (lf 846766893926080548) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658288700) (lf 6051252710184853962766) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365609119) (lf 102266124582956) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 9371972909123995729972) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161129118) (lf 1153052358504087662) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3318163) (lf 122056797306916) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 139654620758136) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 135802302988339) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 8191147077034557440008) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 8191246166121964421146) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8707863086577828479002) (lf 90117)) (node (lf 6641602578041397330052) (lf 7895909108658213191704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 9127223304) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941739) (lf 8117414143935113560072) (lf 1941739) (lf 1941739))) (node (node (lf 900803497552822404) (lf 13087506460) (lf 8707854084876131860516) (lf 900803497552822404)) (node (lf 12684992677) (lf 7084387479601361141788) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 11006271524) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 6936714439023520940044) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 1135033563021803622) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11363464596172608782372) (lf 8265105207707556298792) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6241869907) (lf 990882084149420068) (lf 6241869907) (lf 6241869907)) (node (lf 141304224719069) (lf 8191075022739054264334) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218043535) (lf 123156845821996) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 8412670162993851039802) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 5903588682303826657288) (lf 70925010329693) (lf 70925010329693)) (node (lf 3211529) (lf 11811717168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3277149) (lf 8191147090228696973344) (lf 1335431)) (node (lf 8486285992611741450374) (lf 9297915701458217795608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 1112519958971924488) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726061) (lf 9445732839631948070920) (lf 15906726061) (lf 15906726061))) (node (node (lf 112161730035853) (lf 16643981379) (lf 8707755012281399296048) (lf 112161730035853)) (node (lf 1433647) (lf 9150611967044938924060) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 16577691740) (lf 16040714383) (lf 16040714383)) (node (lf 16980549861) (lf 846753700323491852) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477275) (lf 126454038577176) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023609) (lf 9298275998224501112872) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 1062947930162167856) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138711704186634616894) (lf 8117414147233648443406) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187765) (lf 963886881912307796) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821469) (lf 8117206978352254140424) (lf 17248821469) (lf 17248821469)) (node (lf 3162395) (lf 14898937924) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3244397) (lf 8191345248612301635616) (lf 1105927)) (node (lf 6789194545579406164104) (lf 7896161310237346398232) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 1112497969007476748) (lf 127008023060679) (lf 127008023060679)) (node (lf 13503584176538449985582) (lf 90169349013516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10403111059) (lf 1008913530189774888) (lf 1062970465587003460) (lf 10403111059)) (node (lf 12819226767) (lf 9371954882630858309662) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 999883785980239898) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991289) (lf 8191345237617185357836) (lf 991289) (lf 991289))) (node (node (lf 103914654638221) (lf 138548935098396) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 8265096202707324796972) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 135802974158916) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889590881) (lf 9445795893325266255886) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123708011454617) (lf 15436677222) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 8265105231896812109908) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 140746616209416) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440943) (lf 130857722298476) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 846766894463025188) (lf 13356032135)) (node (lf 128655344124066) (lf 6641584557038233780252) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679555) (lf 738668407637180430) (lf 1679555) (lf 1679555)) (node (lf 2105583) (lf 8117261023746805940236) (lf 2105583) (lf 2105583))) (node (node (lf 2214797321) (lf 1008922877850550356) (lf 8707863122861712195676) (lf 2214797321)) (node (lf 106114751783081) (lf 9150422822457658785832) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 891811143248035872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114816699) (lf 108861181181966) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 105564391079976) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819341499) (lf 1117002670428586030) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424395685918) (lf 1153030368271532102) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249050849) (lf 108862389141536) (lf 17249050849) (lf 17249050849))) (node (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 9150621011627589025888) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720617126) (lf 6936714436824497684488) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522875) (lf 7305703371390492999706) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 6493992592248802672672) (lf 155655)) (node (lf 8412526040113556504708) (lf 7084261376612771282968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 806234502379896840) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925347) (lf 1062924286098440200) (lf 1925347) (lf 1925347))) (node (node (lf 106507) (lf 13087653934) (lf 8781650068370359042084) (lf 106507)) (node (lf 15906349229) (lf 9298023790048298139676) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 12013928496) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8191093036038052151308) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1144052856904466556) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702591025317) (lf 8412724196293774934056) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832853203) (lf 1062947929356861476) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527037) (lf 6936714440123032567822) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843104918) (lf 138550008840236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 954873085050912832) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329633) (lf 630578719186059272) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178765) (lf 129754184122416) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3211615) (lf 7305757417884556427296) (lf 1597603)) (node (lf 3288670245) (lf 7895981166252251250712) (lf 3288670245) (lf 3288670245)) (node (lf 680003) (lf 16577036300) (lf 680003) (lf 680003)) (node (lf 16980484301) (lf 78074720927756) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593097067773902854) (lf 878307490654584856) (lf 8707863098672456384560) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 9298275991627431346204) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679561) (lf 15972810803) (lf 1679561) (lf 1679561)) (node (lf 16443547829) (lf 8781496932788888633356) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 86871887822876) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564839) (lf 6862999537914772619308) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 1153018270220443696) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445881521099734106334) (lf 1062927584633323534) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756950164884652056) (lf 116561118134336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665309) (lf 1117009269243183188) (lf 103916399665309) (lf 103916399665309)) (node (lf 1153045214564941984) (lf 9445372551661757775880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 120959567364166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3211631) (lf 8707863089876363362336) (lf 4764803079)) (node (lf 828759099802173576) (lf 8265105198911463276568) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486430125394151096454) (lf 1112511163147206668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 1153043558988234820) (lf 10268893331)) (node (lf 131404458745999) (lf 8486276985408123666472) (lf 131404458745999) (lf 131404458745999)) (node (lf 14765695186) (lf 1153006175592538138) (lf 14765695186) (lf 14765695186)) (node (lf 1153058410315284664) (lf 8707863078881247084556) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 846764701413228684) (lf 116558836432926) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 8412679162496524402732) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 129754385449028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14167680482238421467232) (lf 103364428267546) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 1008911880453079192) (lf 117661971955796) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697948) (lf 8412724220483030745172) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008066820260004) (lf 8117261021547782684680) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244337) (lf 6936696432321592819738) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 891802890871013412) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 8486258964412544385052) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 846754803257671694) (lf 1794255) (lf 1794255)) (node (lf 2105521) (lf 9445426597056309575692) (lf 2105521) (lf 2105521))) (node (node (lf 828750302635278472) (lf 1026938375871692886) (lf 9445795936206219739228) (lf 828750302635278472)) (node (lf 11879686313) (lf 8412580081105698816040) (lf 11879686313) (lf 11879686313)) (node (lf 8120967255) (lf 1062947929088426016) (lf 8120967255) (lf 8120967255)) (node (lf 68727732019293) (lf 130851414065166) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521357615255) (lf 123156577386536) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 8264979113515059462196) (lf 16845856923) (lf 16845856923)) (node (lf 123710025162911) (lf 1153057309057876060) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249018049) (lf 130852622024736) (lf 17249018049) (lf 17249018049))) (node (node (lf 99517145063587) (lf 126459138850916) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325087) (lf 9372081019704308629600) (lf 12819325087) (lf 12819325087)) (node (lf 8121016361) (lf 8191093033839028895752) (lf 8121016361) (lf 8121016361)) (node (lf 3375425) (lf 8117414153830718210074) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3260747) (lf 8117306070738196004896) (lf 548883)) (node (lf 11342766243) (lf 6346436649659320827928) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 98415418048520) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792429613) (lf 8707754990291166740488) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206980094170578948) (lf 1638467) (lf 846773491532791856) (lf 1206980094170578948)) (node (lf 130304007577765) (lf 1008916278163537948) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827023) (lf 12617932860) (lf 1827023) (lf 1827023)) (node (lf 8389599349) (lf 6936768482219049484300) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 94568200896536) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098981675520925874) (lf 9371954888128416448552) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846151899) (lf 846773490995847216) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131196) (lf 8707601871202370748430) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 126455514972206) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 8412670166292385923136) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838113) (lf 8707493781512778776584) (lf 8657838113) (lf 8657838113)) (node (lf 3293453) (lf 108864268189756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3342687) (lf 990879885126303776) (lf 2483101701)) (node (lf 3288670217) (lf 8265006119719660945432) (lf 3288670217) (lf 3288670217)) (node (lf 1459221260487139394) (lf 1112477078286237708) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826438324327) (lf 639588117464072204) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 113811198828687) (lf 1008913529116033048) (lf 1153024867290349628) (lf 113811198828687)) (node (lf 12819243183) (lf 8264898036627138740254) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 720660606197432346) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 1062926485121695756) (lf 974951) (lf 974951))) (node (node (lf 51131384569869) (lf 105563585773596) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023591) (lf 8412553061706957799468) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 990895278289027123) (lf 123709890978005) (lf 123709890978005)) (node (lf 9408965512754617893054) (lf 9445624756539425865742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357631641) (lf 126456722931776) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 1026938376207237206) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 96766150443016) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 140750776959046) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9445804910420125663264) (lf 9597689991)) (node (lf 15772016813) (lf 8412724187497681911832) (lf 15772016813) (lf 15772016813)) (node (lf 13490503816) (lf 1153019920293822476) (lf 13490503816) (lf 13490503816)) (node (lf 17114718383) (lf 130851279847436) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 8707854103567829532742) (lf 10671546515)) (node (lf 35737416622121) (lf 6862999535715749363752) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 792721503333777440) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 9445795892225754628108) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282651873420) (lf 126454441230366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 140749501890628) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067261) (lf 122056126218266) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351843) (lf 136353669906516) (lf 1351843) (lf 1351843)) (node (lf 4362592315) (lf 9298185950421209350228) (lf 4362592315) (lf 4362592315)) (node (lf 134156258156708) (lf 6051252706886319079432) (lf 134156258156708) (lf 134156258156708)) (node (lf 3506485) (lf 6493992588950267789338) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92919001325703) (lf 3408255) (lf 1071946878650187812) (lf 92919001325703)) (node (lf 33538124849165) (lf 7084324429206577840156) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 999877190588547086) (lf 1925339) (lf 1925339)) (node (lf 2056437) (lf 720652910756888588) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278472) (lf 1035951072684589152) (lf 9445804944504986124382) (lf 828750302635278472)) (node (lf 434227) (lf 954873083440300072) (lf 434227) (lf 434227)) (node (lf 6510256153) (lf 1153009474127421472) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366109) (lf 693632412504244238) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606352326807) (lf 138549740404776) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 8412724202890844700724) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 1112519965682810988) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162371) (lf 11006410788) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9372081021903331885156) (lf 17114325151) (lf 17114325151)) (node (lf 197920146898984) (lf 792708305771692040) (lf 197920146898984) (lf 197920146898984)) (node (lf 3547567) (lf 1062934181703090202) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 9445471644047699640352) (lf 1204357)) (node (lf 15503515811) (lf 7822176175558769311768) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 999897532694511624) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788191944845590572) (lf 8781641045777941495816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049477) (lf 15033172035) (lf 999895880608284720) (lf 95118293049477)) (node (lf 130304812884133) (lf 9150593952646429409308) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714439) (lf 13288128563) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 8191147079233580695564) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983818403986) (lf 116558433779736) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515699) (lf 9371972902526925963304) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 1112497971423395888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872510601273245884) (lf 8117360104038119899150) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919687708) (lf 9371954901322555981888) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123710025212065) (lf 6051171642093026263048) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244303) (lf 130854501072956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 1153009474127560736) (lf 4630814725)) (node (lf 101716705222821) (lf 963880281621315608) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 846775145632071692) (lf 1630279) (lf 1630279)) (node (lf 69826438094895) (lf 8707502790911056789516) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113261375897743) (lf 878294296783290396) (lf 999907975236206660) (lf 113261375897743)) (node (lf 105015240155279) (lf 8412670147600688250910) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916691) (lf 846761396367941658) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 8191246158425383026700) (lf 2023639) (lf 2023639))) (node (node (lf 121506840682651) (lf 123155772080156) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639449) (lf 9371810775139363586092) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 1071960072789655603) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023841345) (lf 9445723835731228196878) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454623) (lf 14228717652) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 1117015866312949856) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693667) (lf 120955406614536) (lf 7315693667) (lf 7315693667)) (node (lf 3195173) (lf 140752253354076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3424627) (lf 8117360116132747804708) (lf 10134610055)) (node (lf 102266259734690) (lf 9150611964845915668504) (lf 102266259734690) (lf 102266259734690)) (node (lf 876611) (lf 9530433550) (lf 876611) (lf 876611)) (node (lf 9372022478413690945710) (lf 6493947545257412608012) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642887) (lf 136352865214584) (lf 9445732873716808532038) (lf 14429642887)) (node (lf 1369129474381430824) (lf 9297969753449839362088) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 1112492472791433248) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980599003) (lf 90169483231246) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165851) (lf 94569274638376) (lf 52229017165851) (lf 52229017165851)) (node (lf 9150449853405299277976) (lf 9150620983040286703660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 999907980940656710) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249067201) (lf 90170691190816) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 9150593984532266614870) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 8117288043145546956808) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 8707601877799440515098) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370117) (lf 3309953) (lf 8707755005684329529380) (lf 110511187370117)) (node (lf 11879686309) (lf 6862999529118679597084) (lf 11879686309) (lf 11879686309)) (node (lf 1679501) (lf 1152999578523328526) (lf 1679501) (lf 1679501)) (node (lf 2056439) (lf 8707583855704349605900) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 1144037463741677664) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482931) (lf 7896161319033439420456) (lf 1482931) (lf 1482931)) (node (lf 1549291054145634328) (lf 846775147242684452) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792886373586534460) (lf 6493974567954688507918) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421577519247) (lf 105564659515436) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 9150620987438333214772) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 1153057310265835630) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326211) (lf 129753378816036) (lf 3326211) (lf 3326211))) (node (node (lf 125905424130181) (lf 139654889193596) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 135805524607027) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449960547) (lf 8707655911099364409352) (lf 7449960547) (lf 7449960547)) (node (lf 3260741) (lf 8707755000186771390490) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8781650062872800903194) (lf 155653)) (node (lf 8412526040113757855906) (lf 8264843990133075312664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241696) (lf 12013600776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 8781496930589865377800) (lf 16040943843) (lf 16040943843))) (node (node (lf 900812293645844612) (lf 13087604776) (lf 8781641061171104284708) (lf 900812293645844612)) (node (lf 11611185293) (lf 8412553052910864777244) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 12013830180) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 738667309266403340) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 1135043453861691459) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93091568025198314593337380) (lf 8412679160297501147176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 990890335318802468) (lf 6241869851) (lf 6241869851)) (node (lf 141304224653533) (lf 8707583856803861233678) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592719) (lf 125355869110316) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977645) (lf 9150539925943575281722) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 6051162634893771505672) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227913) (lf 108863462883376) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293533) (lf 8707655924293503942688) (lf 1597575)) (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 1153019920025387016) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127639781) (lf 8781713103371979554824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918828892453707908) (lf 16644595832) (lf 8191345257408394657840) (lf 918828892453707908)) (node (lf 61026184060967) (lf 9298185919634883772444) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695945) (lf 15838576691) (lf 1695945) (lf 1695945)) (node (lf 16980549845) (lf 7305757406889440149516) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521691) (lf 136349643374616) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 9372080988917983051816) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 1112518862144634928) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887647) (lf 891790796243107854) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187757) (lf 1008922878186094676) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101304993) (lf 8190993954647226564616) (lf 15101304993) (lf 15101304993)) (node (lf 3195163) (lf 15838576708) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 8707854082677108604960) (lf 1006706695)) (node (lf 828759099802173604) (lf 8265096191712208519192) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118210990497927) (lf 990890333708189708) (lf 118210990497927) (lf 118210990497927)) (node (lf 13503584176538181550126) (lf 96766418878476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 1135014319756378152) (lf 1071977664975962180) (lf 14161240211)) (node (lf 16040583343) (lf 7822194198753371848744) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1112511164086730778) (lf 1744981) (lf 1744981)) (node (lf 141303956283577) (lf 8707854071681992327180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506840682637) (lf 139648446742556) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639513) (lf 8412670155297269645356) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 135804450734148) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889590849) (lf 87971265249306) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 864779649745649816) (lf 16644636792) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905906333) (lf 8412679184486756958292) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 5903651732698609958920) (lf 130307497681061) (lf 130307497681061)) (node (lf 3522863) (lf 140753327095916) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3219847) (lf 8117414159328276348964) (lf 1122313)) (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 806234502782550030) (lf 1794253) (lf 1794253)) (node (lf 1958065) (lf 8191048000041778364428) (lf 1958065) (lf 1958065))) (node (node (lf 3825410057) (lf 1026937276360065108) (lf 8781650099156684619868) (lf 3825410057)) (node (lf 11879702697) (lf 9297996775047603634216) (lf 11879702697) (lf 11879702697)) (node (lf 6510272597) (lf 990879885126164512) (lf 6510272597) (lf 6510272597)) (node (lf 16846250171) (lf 120955809267726) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614550798358) (lf 13423149096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107355) (lf 8265096203806836424750) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195735) (lf 999920075568562268) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249050817) (lf 120957017227296) (lf 17249050817) (lf 17249050817))) (node (node (lf 88255274414891845003001860) (lf 136354475212896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 9298194964217533874272) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 738665110243147784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277117) (lf 8117360110635189665818) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286727) (lf 3162443) (lf 6936714450018637217824) (lf 286727)) (node (lf 8412526040113757855876) (lf 900806797093486616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171361) (lf 738665113665699848) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056427) (lf 1071931485487398920) (lf 2056427) (lf 2056427))) (node (node (lf 122891) (lf 13087703092) (lf 9445732855025110859812) (lf 122891)) (node (lf 15906218125) (lf 9371810766343270563868) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 11812134960) (lf 6375989263) (lf 6375989263)) (node (lf 1728691) (lf 8707601870102859120652) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 85772107743256) (lf 120409073885339) (lf 120409073885339)) (node (lf 134702859460773) (lf 8486511172588747358248) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846135515) (lf 1112518861339328548) (lf 16846135515) (lf 16846135515)) (node (lf 139104664395965) (lf 738668408778031118) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843104910) (lf 139649520484396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311917) (lf 963880284305670208) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 7305541231908302716936) (lf 8657838173) (lf 8657838173)) (node (lf 3195149) (lf 130853695766576) (lf 3195149) (lf 3195149)))) (node (node (node (lf 873787397950718084) (lf 3244383) (lf 8117414157129253093408) (lf 873787397950718084)) (node (lf 3825541157) (lf 8264916047727113371672) (lf 3825541157) (lf 3825541157)) (node (lf 1630403) (lf 806229005090111500) (lf 1630403) (lf 1630403)) (node (lf 16980484269) (lf 5682236762817187397644) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593105863866925062) (lf 109964250251288) (lf 891816085010546748) (lf 9961593105863866925062)) (node (lf 61027123585039) (lf 9372062967922403770396) (lf 61027123585039) (lf 61027123585039)) (node (lf 1843405) (lf 15973376110) (lf 1843405) (lf 1843405)) (node (lf 16443416757) (lf 891789696731480076) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477261) (lf 92369446043676) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 7084360466799689891884) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 103366106054716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445881521099734106302) (lf 1071934784022282254) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225564) (lf 117660629778496) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 1135023667752697940) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181492323) (lf 84671522357256) (lf 7181492323) (lf 7181492323)) (node (lf 3440927) (lf 122059079008326) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 8781650066171335786528) (lf 4764852231)) (node (lf 828759099802157192) (lf 8412679151501408124952) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8486466154191170060422) (lf 1062947927746248716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 120955675049996) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 1071986461069115460) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 9150359772062875484200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16376307922) (lf 738678303241830432) (lf 16376307922) (lf 16376307922)) (node (lf 136905708437688) (lf 8781650055176219508748) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 990879889489084556) (lf 117658348077086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622837) (lf 9150548925446248644652) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 135805524607044) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14167680482238152835136) (lf 10335322138) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1008911880453062808) (lf 123159530176596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401632412) (lf 8486511196778003169364) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 129757741858980) (lf 8191047997842755108872) (lf 129757741858980) (lf 129757741858980)) (node (lf 3309873) (lf 720660607338283034) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 990882084149559332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 9150341751067296202780) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 98415820701710) (lf 1925327) (lf 1925327)) (node (lf 140753462198448) (lf 6051252709085342334988) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 87971199107208) (lf 1035945575126450262) (lf 9445804943405474496604) (lf 87971199107208)) (node (lf 12953460909) (lf 9150449844055423057960) (lf 12953460909) (lf 12953460909)) (node (lf 6510272537) (lf 1112518861070893088) (lf 6510272537) (lf 6510272537)) (node (lf 70926889492573) (lf 140747018862606) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357615247) (lf 125355600674856) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 9297996781644673400884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 1112518865231642718) (lf 122610245099679) (lf 122610245099679)) (node (lf 141303956119745) (lf 140748226822176) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125905424130211) (lf 136354743648356) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325179) (lf 9150621013826612281444) (lf 17114325179) (lf 17114325179)) (node (lf 8120999977) (lf 8707601867903835865096) (lf 8120999977) (lf 8120999977)) (node (lf 3408193) (lf 891797393312874522) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3293515) (lf 8191093047033168429088) (lf 548899)) (node (lf 11745435815) (lf 6641584554839210524696) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 891811141637423112) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 9445624753240890982408) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206988890263601156) (lf 1638595) (lf 8707709976285125509168) (lf 1206988890263601156)) (node (lf 103915728511117) (lf 1026930676673052700) (lf 103915728511117) (lf 103915728511117)) (node (lf 1958095) (lf 16577429564) (lf 1958095) (lf 1958095)) (node (lf 8121131061) (lf 792710504794947596) (lf 8121131061) (lf 8121131061))) (node (node (lf 837756402579759250) (lf 98966247473176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296319140) (lf 8486529186987256873000) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070875) (lf 846775148047990832) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345000124) (lf 8781388847497343172622) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18144022470681) (lf 136351119769646) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810909) (lf 8412724209487914467392) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 8781280757807751200776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 120958896275516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 999887084515262496) (lf 4630585349)) (node (lf 97318121824421) (lf 9298023787849274884120) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463387459588) (lf 806234502648332300) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438324271) (lf 7305550241306580729868) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95668115988614) (lf 1026927927625547800) (lf 8191345264005464424508) (lf 95668115988614)) (node (lf 11879702671) (lf 8412471989217083588638) (lf 11879702671) (lf 11879702671)) (node (lf 102157552558725185994768402) (lf 738675004706947098) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040055) (lf 1071933684510654476) (lf 2040055) (lf 2040055))) (node (node (lf 10478164998020239958042) (lf 13423050780) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2023575) (lf 9297996777246626889772) (lf 2023575) (lf 2023575)) (node (lf 123709890977949) (lf 990895284127760444) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 8191345238716696985614) (lf 2105473) (lf 2105473))) (node (node (lf 106113677910173) (lf 136352327729216) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557138605) (lf 1035945575461994582) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 103363220307976) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 122060555403356) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 6936768495413189017636) (lf 10134560903)) (node (lf 15772115117) (lf 9150593950447406153752) (lf 15772115117) (lf 15772115117)) (node (lf 647235) (lf 1153057303689166860) (lf 647235) (lf 647235)) (node (lf 16040714415) (lf 140746884644876) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642899) (lf 116561655914580) (lf 8781641079862801956934) (lf 14429642899)) (node (lf 35737416605737) (lf 7084360464600666636328) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054867) (lf 1112485875721568288) (lf 6376054867) (lf 6376054867)) (node (lf 8523833403) (lf 9445804899425009385484) (lf 8523833403) (lf 8523833403))) (node (node (lf 990895282853224588) (lf 136350046027806) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416524441) (lf 8486529189186280128556) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 140754065293380) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002305) (lf 129752707727386) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15235063971) (lf 138552693194836) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 9371972926716181774420) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 6493974564656153624584) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 738675005847797786) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 1153011673150816292) (lf 110511187370119)) (node (lf 59927477723173) (lf 7822194192156302082076) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173398220994) (lf 1062947927880466446) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 101165808427144) (lf 1117015865977405536) (lf 9445804952201567518828) (lf 101165808427144)) (node (lf 483379) (lf 1026930677478359080) (lf 483379) (lf 483379)) (node (lf 8120868889) (lf 792723697793630244) (lf 8120868889) (lf 8120868889)) (node (lf 68726792364093) (lf 8117261024846317568014) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 105014166282383) (lf 139649252048936) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 9298167918430513791028) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265145767599913156766) (lf 1153051258992459884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227907) (lf 108862657576996) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552453) (lf 139653412798566) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 135800021213210) (lf 1581121) (lf 1581121)) (node (lf 197920146882600) (lf 7305703361494888349704) (lf 197920146882600) (lf 197920146882600)) (node (lf 3178821) (lf 1071941381092048922) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 792721499911225376) (lf 1335429)) (node (lf 11745419399) (lf 7895963151853741735960) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 1112511162878771208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1639378441399468076) (lf 9445723832432693313544) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 94568470126724) (lf 15033983072) (lf 1062946276330995760) (lf 94568470126724)) (node (lf 130303739076749) (lf 9298167905236374257692) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893165199) (lf 13289021510) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 8707655913298387664908) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952621714) (lf 117657945423896) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 9150620980841263448104) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 990888681219186736) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 8191147080333092323342) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919622172) (lf 9298185939426093072448) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 17248821471) (lf 6493893499862860808200) (lf 17248821471) (lf 17248821471)) (node (lf 3260687) (lf 140750105870396) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 8191246169420499304480) (lf 9463472261)) (node (lf 97318121808009) (lf 1008916277895102488) (lf 97318121808009) (lf 97318121808009)) (node (lf 12027736550504854511682) (lf 98415686483980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13503584176538450182222) (lf 9445372553860781031436) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927837191354310790) (lf 954870333855924252) (lf 1062958370958917700) (lf 927837191354310790)) (node (lf 131403519221903) (lf 9150539910550412492830) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 135800021352474) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 8707754992490189996044) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 125354795368476) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 1026930677746794540) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 1071960077420576828) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023808609) (lf 8707863079980758712334) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893785) (lf 14362935382) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 1035953272043389028) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693637) (lf 122054918258696) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 129757271130206) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3539315) (lf 8191147092427720228900) (lf 11208351879)) (node (lf 128654538801314) (lf 9372080980121890029592) (lf 128654538801314) (lf 128654538801314)) (node (lf 876635) (lf 16577052686) (lf 876635) (lf 876635)) (node (lf 17248936173) (lf 6936669403027247153164) (lf 17248936173) (lf 17248936173))) (node (node (lf 1253401) (lf 138551887888451) (lf 8781713137456840015942) (lf 1253401)) (node (lf 1369129474381414440) (lf 7084387486198430908456) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553951430) (lf 87965494042656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 96766553096206) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165839) (lf 95668786282536) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 9371981911925203976236) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 1112511167039520838) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17249050873) (lf 96767761055776) (lf 17249050873) (lf 17249050873))) (node (node (lf 29140078370853) (lf 136353804124246) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 9371954913417183887446) (lf 8523341871) (lf 8523341871)) (node (lf 1108016365720846534) (lf 8191075019440519381000) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3522871) (lf 8781388854094412939290) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110512261111941) (lf 3342721) (lf 8781541981979301953572) (lf 110512261111941)) (node (lf 12685025453) (lf 7084360458003596869660) (lf 12685025453) (lf 12685025453)) (node (lf 15906611405) (lf 10335182874) (lf 15906611405) (lf 15906611405)) (node (lf 2023651) (lf 8781370831999322030092) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 1117018065000661092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532083) (lf 8265096200508301541416) (lf 1532083) (lf 1532083)) (node (lf 1549304248956256280) (lf 98417297096740) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139105067180253) (lf 6936696425724523053070) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014032031887) (lf 13423181868) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 8265006138411358617658) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 5239505895649074839560) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3547567) (lf 130852890460196) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 5829873772398985314328) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 806221308240166920) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255299691) (lf 8781442887394336833544) (lf 8255299691) (lf 8255299691)) (node (lf 3293509) (lf 9445624763136495632410) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 8781713113267584204826) (lf 548869)) (node (lf 8412490009117514285188) (lf 9150287705672744402968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 16577003528) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 990866690986770440) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 11543085067) (lf 9445723847825856102436) (lf 900812294652502150)) (node (lf 15906218149) (lf 9297996768450533867548) (lf 15906218149) (lf 15906218149)) (node (lf 7449731143) (lf 16577232932) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 7305649320498383061004) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 1135043458626453624) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363716799950966136882) (lf 8486466136592473571368) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376087579) (lf 999889283538378788) (lf 6376087579) (lf 6376087579)) (node (lf 141304224522429) (lf 8781370833098833657870) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7010483411371519295630) (lf 126455380754476) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977629) (lf 9298167921729048674362) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 6493884492663606050824) (lf 8657838175) (lf 8657838175)) (node (lf 3293449) (lf 120958090969136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342685) (lf 8781442900588476366880) (lf 1335443)) (node (lf 26940786663433) (lf 7084324427007554584600) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 1153057303420731400) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 9445795890026731372552) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 16913031292) (lf 8707854091473201627184) (lf 1171471)) (node (lf 61027123601455) (lf 9150620974244193681436) (lf 61027123601455) (lf 61027123601455)) (node (lf 1843407) (lf 15839158380) (lf 1843407) (lf 1843407)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 138548666662936) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 900815594528817196) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 1071955129416925232) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358756543) (lf 990869989521653774) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53330676293657) (lf 138550948364346) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187741) (lf 1026937276695609428) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345474209) (lf 8707502788712033533960) (lf 141302345474209) (lf 141302345474209)) (node (lf 3277083) (lf 15972810820) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543577607) (lf 3342701) (lf 8781641058972081029152) (lf 1543577607)) (node (lf 792726454291169416) (lf 8412670144302153367576) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127008023044231) (lf 1112510063635562508) (lf 127008023044231) (lf 127008023044231)) (node (lf 110621361574202983892762670) (lf 103363488743436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 945853788618670227) (lf 878307491996762156) (lf 1153042459476590660) (lf 945853788618670227)) (node (lf 16040452239) (lf 8264916056523206393896) (lf 16040452239) (lf 16040452239)) (node (lf 6241820741) (lf 1112518860668239898) (lf 6241820741) (lf 6241820741)) (node (lf 140754200477940) (lf 8781641047976964751372) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121508719763613) (lf 105563719991326) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526453) (lf 9150539918246993887276) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 122057803939908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889394241) (lf 90170288537626) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008894837821505688) (lf 16913072252) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7084401006900703232156) (lf 8486466160781729382484) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 6493947543058389352456) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178801) (lf 140753461313646) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3375485) (lf 8707709969688055742500) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 7084306414808068325404) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925325) (lf 738668412200583182) (lf 1925325) (lf 1925325)) (node (lf 2105581) (lf 8707556834106585333772) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929289) (lf 1117009268907638868) (lf 9445732885811436437596) (lf 88520954929289)) (node (lf 12953460911) (lf 900825489865179176) (lf 12953460911) (lf 12953460911)) (node (lf 8120885333) (lf 1112511164489383968) (lf 8120885333) (lf 8120885333)) (node (lf 16846119099) (lf 122055320911886) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550765582) (lf 116559507521576) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845873339) (lf 8412670156396781273134) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862875) (lf 1112518865097424988) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224555201) (lf 122056528871456) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414894044026257412) (lf 138553498501216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 9298276029010826690656) (lf 17114341567) (lf 17114341567)) (node (lf 8121016421) (lf 7305649318299359805448) (lf 8121016421) (lf 8121016421)) (node (lf 3309885) (lf 8707655920994969059354) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 286731) (lf 3195211) (lf 738678304382681120) (lf 286731)) (node (lf 3154452519) (lf 8264852997332330070040) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 806241099449761800) (lf 141300197728441) (lf 141300197728441)) (node (lf 1941613) (lf 1152996279988027400) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 13087752250) (lf 8781713118765142343716) (lf 221195)) (node (lf 103915728511141) (lf 954873082634993692) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731087) (lf 16577331248) (lf 7449731087) (lf 7449731087)) (node (lf 9224480056518695862450) (lf 8781388846397831544844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776339) (lf 86871619387416) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 9150593959243499175976) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832853147) (lf 1071955128611618852) (lf 14832853147) (lf 14832853147)) (node (lf 139104127525053) (lf 7305649321597894688782) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843072142) (lf 123156980039726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311901) (lf 1008916280579457088) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 8117197971152999383048) (lf 6510321697) (lf 6510321697)) (node (lf 3244301) (lf 140749300564016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3277151) (lf 8781496943784004911136) (lf 1089541)) (node (lf 2751766537) (lf 8412490000317058220056) (lf 2751766537) (lf 2751766537)) (node (lf 1728707) (lf 1112473779751305228) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 6051171644292049518604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598986) (lf 954870333587488792) (lf 990895278289092668) (lf 9961593105864873598986)) (node (lf 11142112670088899641358) (lf 9372080982320913285148) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1843401) (lf 17180917811) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 990868890010025996) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 94568469331996) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 9297969755648862617644) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 891816092325429308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099733975230) (lf 1152999578522910734) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516225560) (lf 123158187999296) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399599773) (lf 1144030867007455316) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 87970057289736) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 129755660517446) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764917767) (lf 3260783) (lf 8781713116566119088160) (lf 4764917767)) (node (lf 11745468579) (lf 9150548914451132366872) (lf 11745468579) (lf 11745468579)) (node (lf 8486466157489704943750) (lf 1071955127001006092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 122055186694156) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 1116999922857476160) (lf 1153052355081388100) (lf 10268893319)) (node (lf 1450033) (lf 9371720700947792756776) (lf 1450033) (lf 1450033)) (node (lf 134155184283858) (lf 806234503990509600) (lf 134155184283858) (lf 134155184283858)) (node (lf 140754200477880) (lf 9445732841830971326476) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 990895282853224602) (lf 123155906297886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526441) (lf 8412724198492798189612) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976408625308) (lf 130853897093188) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 14167680481138641207360) (lf 108861986488346) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10699552943005363372067) (lf 125358553464916) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298010295745849426076) (lf 9150593983432754987092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134155788370084) (lf 8781343808202534502408) (lf 134155788370084) (lf 134155788370084)) (node (lf 3326257) (lf 8117288053041151606810) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188972293469052934) (lf 3359103) (lf 999889283538518052) (lf 1188972293469052934)) (node (lf 59927477755949) (lf 6641602571436743295004) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 891811142040076302) (lf 1794243) (lf 1794243)) (node (lf 111830139851395718072385586) (lf 6493974566855176880140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165808427158) (lf 1117010368419266646) (lf 8781713150650979549278) (lf 101165808427158)) (node (lf 864788446912544936) (lf 9298023796645367906344) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 1071955128343183392) (lf 8120885273) (lf 8120885273)) (node (lf 70926889492541) (lf 5903651735997144842254) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326811) (lf 126455112319016) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 1153057309192093790) (lf 140202699612319) (lf 140202699612319)) (node (lf 17248821441) (lf 96768029491236) (lf 17248821441) (lf 17248821441))) (node (node (lf 99517413499043) (lf 138553766936676) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 9298276031209849946212) (lf 12819226783) (lf 12819226783)) (node (lf 197920146899044) (lf 8781388844198808289288) (lf 197920146899044) (lf 197920146899044)) (node (lf 3440961) (lf 990876586591420442) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 8707601881097975398432) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 6862945483724127797272) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 990890333439754248) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639370194860933164) (lf 8191345235418162102280) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1206988891270258698) (lf 14228676692) (lf 891809487940780080) (lf 1206988891270258698)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695887) (lf 1466436) (lf 1695887) (lf 1695887)) (node (lf 8389566549) (lf 7305703363693911605260) (lf 8389566549) (lf 8389566549))) (node (node (lf 981871590655615122) (lf 105563317338136) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675319574692) (lf 9150611973642008690728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569883) (lf 98418102403120) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513899808129212) (lf 9445471634152094990350) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 35736342749213) (lf 139649654702126) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570745373) (lf 9150593972437638709312) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321437) (lf 9445363544462503018504) (lf 15101321437) (lf 15101321437)) (node (lf 3162383) (lf 122058407919676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1062937480237973536) (lf 2483134469)) (node (lf 92919941079177) (lf 9371810764144247308312) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259480481796) (lf 806241099718197260) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438291535) (lf 8117206980551277395980) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113260302033030) (lf 1035935126880305176) (lf 8781641074365243818044) (lf 113260302033030)) (node (lf 16040468655) (lf 8265006123018195828766) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 806234503587856410) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 1152998479011282956) (lf 2089207) (lf 2089207))) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 8412580083304722071596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 1112510066856788028) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841401) (lf 8707854072781503954958) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 1117010368754810966) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 9127362568) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326241) (lf 129757136912476) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11208302727) (lf 3359091) (lf 792723698934480932) (lf 11208302727)) (node (lf 15772016803) (lf 9298167903037351002136) (lf 15772016803) (lf 15772016803)) (node (lf 745551) (lf 9529876494) (lf 745551) (lf 745551)) (node (lf 131407411994799) (lf 5903651734897633214476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546503) (lf 117661167542358) (lf 9445723866517553774662) (lf 10671546503)) (node (lf 1369121227842879528) (lf 8412526037910170271784) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376054855) (lf 846764694902824992) (lf 6376054855) (lf 6376054855)) (node (lf 17114833147) (lf 84671925010446) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 9150611975841031946284) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 990900781685899334) (lf 53332690001951) (lf 53332690001951)) (node (lf 17249067257) (lf 130852219371546) (lf 17249067257) (lf 17249067257))) (node (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8412724221582542372950) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 6936696422425988169736) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 7305649328194964455450) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 8117459195324550135844) (lf 110512261111943)) (node (lf 59926403915789) (lf 9297933718055750565916) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810637) (lf 1071955127135223822) (lf 1810637) (lf 1810637)) (node (lf 2007251) (lf 8117288045344570212364) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 1135030259721961539) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 1035937876733116456) (lf 417827) (lf 417827)) (node (lf 8120967193) (lf 806241101328810020) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419772) (lf 9445426598155821203470) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606352326799) (lf 98967589650476) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 9150611980239078457396) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194654) (lf 1153057310131617900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3252619) (lf 120957285662756) (lf 3252619) (lf 3252619))) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356162593) (lf 135800423866400) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 8117360100739585015816) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 1153006175592677402) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 7305703374689027883040) (lf 1597573)) (node (lf 15503581351) (lf 8264898033328603856920) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 1062947927477813256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726117) (lf 8707863076682223829000) (lf 15906726117) (lf 15906726117))) (node (node (lf 112160656171140) (lf 15302418532) (lf 8117459201921619902512) (lf 112160656171140)) (node (lf 130304812884109) (lf 9371954881531346681884) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845519) (lf 14764703795) (lf 16040845519) (lf 16040845519)) (node (lf 16712114389) (lf 8781442889593360089100) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 9298194933431208296488) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 1112510066051481648) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023726687) (lf 8707655914397899292686) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293663) (lf 105565599039546) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714816837451367415836) (lf 9371972915721065496640) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101321377) (lf 6936615357632695353352) (lf 15101321377) (lf 15101321377)) (node (lf 3293455) (lf 13288128580) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 8707755003485306273824) (lf 11074084997)) (node (lf 101716168319113) (lf 1117002668952191000) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027664488512300269574) (lf 135799081828364) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13503584176538450182190) (lf 84671790792716) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1153030364848504900) (lf 1204243)) (node (lf 11745419407) (lf 8412679154799943008286) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 990876586591281178) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 8781541968785162420236) (lf 991349) (lf 991349))) (node (node (lf 121506572230797) (lf 126454307012636) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 1035937877001551916) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928797) (lf 1112519962461585468) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023808577) (lf 9445732842930482954254) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863938201) (lf 15034024032) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472861) (lf 1117018065336205412) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 130856782774366) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8707655926492527198244) (lf 13355835527)) (node (lf 128655344124076) (lf 7084261378811794538524) (lf 128655344124076) (lf 128655344124076)) (node (lf 12175328519692063621130) (lf 693632411363393550) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1958125) (lf 693631312992616460) (lf 1958125) (lf 1958125))) (node (node (lf 18143619768329) (lf 138551888470140) (lf 9445795924111591833670) (lf 18143619768329)) (node (lf 97318524526761) (lf 7822257249148155150376) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553951382) (lf 98417028661280) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114816747) (lf 103363622961166) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915343) (lf 98967321215016) (lf 52228882915343) (lf 52228882915343)) (node (lf 11585104751533025091634) (lf 1026930677881012270) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105784551419033653416149022) (lf 1062958375723958342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224751841) (lf 103364830920736) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341855) (lf 9150612004428334268512) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 8707583853505326350344) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359035) (lf 9445471640749164757018) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110512261243017) (lf 10201096216) (lf 9445624768634053771300) (lf 110512261243017)) (node (lf 11879686285) (lf 8412526031313100505116) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 16577151002) (lf 14832738445) (lf 14832738445)) (node (lf 2023635) (lf 9445453618654073847820) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1135032463510175844) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466531) (lf 8412670153098246389800) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 891811143516471332) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 720654010268516366) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076303) (lf 116559775957036) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 9298023806540972556346) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 140748495257636) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 7084252369413516525592) (lf 125905692565637) (lf 125905692565637)) (node (lf 35737953509409) (lf 1112466082901360648) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726115) (lf 846751501300236296) (lf 15906726115) (lf 15906726115)) (node (lf 3342661) (lf 8707854079378573721626) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217c3c2806f80e200040375273898e46ca938c32d08351f2e3c2885f0f9549be3c887b5036146c635d91b0a4db15cc35d80d909c148b69068575016e12dc916526b83a60822934c4310c1611d2933c60d24cb182c347526380a602e28e6c50923991ede3f487b6a35f1aec8d75261808601a292fc3f90359497613180230179484e0b79212a4b716345e852598b1a14a292bc4770b4a12c292ac5150231494e3948578a4a300fc074823f0111493e33a86830e31493623d9233808248ca925c4310d1d4926304828522dd491e0e9825aa48b074c1015241826e490404f4ae595ca0dc456d52438b0614b2920c465022d48fe1fa82d8a47b006c08d523b88e6098a91cc28522c9488e02081d3244548de02991068fcb21443f2523584de09b475e47958fd21e52919c28501491ed642887b4a4631f2416c51f78c12098c8fb825ea45f219440f522d80b61382915d2112453006405b5227a27214b2912c60908e9488e1428202a44314242bc521f8a121c942cc8578a43b0b1c90dc60922dd48663528712a42f014c05b52158c12098a909c515022d484623f8145013d483e0188094a41b1aec35b857ca4171aec35b8572a41306141f880bca40f074c0165205864e1a2c2ef5203806a17041179201907a10da8ffc7790ff91e8e049878b0f1a218c43287a30f0603fc005806aa3fb051c0e651fb806201aa8fcc36502311e9e42887a6a3ef074c15051f582ee15e28a4c22b229147ce14181d3040d47c68f18094a3df0a3c17751ed8dea09e409986192216025a8f5c61923d315ec41244098812105c19b51e788c6479618082ff0059478e8858618a28f00c41199146a3c3194c3b851df858e02e23e6c8310f99477624080a4889b10b48818337089611341098499005a12fc26f51db88fa44ca422c08501060d54077475982e205d419b457b906221122bbc57b08d615da328c46d08e615d22b3c6e10d6e1d642b3872a8c9319443248474a3b3035426f517f8d6e0fb48bf472f8d6e1cba8ebc3570495475617d834b0625474e03487978f2e218c3c051d19cde04a481051cf86420c740c851cd8b36152a40bc81708bd472e3c7806b2393217c3c251578d6a455a367c6b50d9d471e2628544a38b219442046cb86b21b2a8e1c12f1fc90d8617a80f906c1470617a836090e30c8418e818690df21c443751bf8a0e057c07f51bd865a108a8ddd1ab01291fde43287f6a373200441f51b78e1e152a8dad10d0f1546ce21391ad807246b404951b181b246be25b84e0a35b10d48d5c7950fd21ffa8d4c80510be1e6a3f8c7f10fe621b23e8c8610fa11f7e43887dea34f04a47a64dc5825237128d2cf611c9204847a651a382423d5a364c6b50d91468635a86caa33f1a8c3138710a2ab1ad41ab86ca8e2b1a1438a47d5863245543d6477d8efa1f52183c2f3060d467635b86d70e55466e0908f52a3330bec1dc83470d4e0c4a8cbcf67232b057c7a251938c5a1c5a8c8c6a30e290c5e17d8316831b0bec1a3831283130624196818ca31f06ac8c6c78d231721943d851898d46189c2e486830e21461e7a581291f2946163538714a3071df43f848578d6a1a841a686c88eff1dfc42b866ea30316bc2f0517f8dc61cba3ebc77f0fae0c628bec21f0c9e178a8bdc12f1e8945e63558314a2ef04a40908f6486230bec188431585f60c528bac6d306bf0bd41af51738dae1cb28b8c60322df074c12e516d946213c4514516b896e133238dc50f022d0c3e17d830e8e2f1c6c339871694cf299c56a837b15b9292e35a869d14952c2634185ca8ba71ad48b545cd8d4a1c622dac6b51611086e35c821b0b6a177a212c5cd0cea174a07ac4c71dc903b607a832101d91086212831d08412bb65788ae90e7a2bb28b5c3570d3e1b328b4cb4b09d62d3a8b3c6a90b9145960209108a2c745042de883d8ffa17c43bcc7791079458614e8481008202828afd13f22bb45048adc8430ff3217c3fc5159865610728abc3530d9d455643087da889710b422551538d6a0d5c3675151869e0d540e544d18bea2104432883a8997132c33b84d0949f19cc34284c8849b0a440504217842e178a123c247063e0932525c3570d9929265258a49149e139452a514f86b21b3a584c3590d992c068a78b09161e1394580514fa29e2c0c2738afca29f13ac2788afa9497290c52584e71489290e27584f11485453610f85af0bbd452e34e86c6a29300dc1349147812a451616b91438f1a21943e45141884e16f401a84368eef02543c787770ff210da89fc5bd0c2d44f61a3841ea2771e4489cc851104544de21385c3007610da89ac033045e01aa899c60308e944c63fe87bf90621efa897c04d225b0aa4056512b8a2a11d204ac08b012944a600e911ea24f00ec1149125809601aa365c69b0d95448e1469108815b02340565121807608ac2e081e2a23f09fc884511d856a02e288dc08501060d54122511990d22162400c8631001445e11e8084a22b013405651138f1644464318796a21f039c19b510d90c61e8a885c84510621e4a884c47b01411ef642f87bca20f125c05c510588ce11b425851038d72085c19b510187da1b8c1b641ed83da07ec01650ff843e179287ec2170bbd43e627884f709d643e287dc2170886178287cca47178a43de06884de80c3018422741f588e207a60f481f50059) (ReplayFast.packedGroup 6 0x4dbe2828102a6db1404295510f81d2443a99cc50126714dae3ca8092a6d31e2c0495367a6ca10d29afc5c126bd4d9640087f4a6c7170421b53618b7210da9afc4370bae1fd44008440a6bb16343608bcea6b70a8c8b8535987d24a7a9abc55f26ab20bc40353538be6077c2f7535190021e029a7c035269b1fe498f534b8c2e210c3fc8436a69312ec063534780b2020a392c7250ae54d16373836ca6870cdc06bc0d301ae00b29a0d11101554cfe3d3879d01554cf6376861ca67709fc967512b893e44aa99cc5810a554cde02c802ca66b031c01653338dda1862998c033045201aa997c4d70f02200421f532d903a14aa995d2db01014ca6022912ca64f131c21c5325856a02ea991c501102d4c8601c931f898e10d298ec50502014c6e3f18876a633186498bc45d0a594c5600e825ca627039c11c531190a61902987d10d0a0a03fc00987b8a61b175c220530b90a62022984c22500d54c1e0188092a60300e421a52b9808a02aa940c271241d49ce0228068a4a70114056523188da0972916c49d00be477a90fc4d3087d480602691bf89ae10fa8d9c2a9222920de0af88370483002c05542398472090419b51ad809a10fa7f5c49d00be02da521c0450f164444056487b80b210b49774869894648c2432c4a12459218e21392008c0f19ec3034861811646b242fc26f25712176045927290b7109c9404859811646ca428c27b26011dde21387769093127c9294837811e46fa418c6ad099920a627b8a42886b109c21a4439884e10e2219c427086510de21384368e471ac439147218d621c82082c08f020903f604780fc8207023c0814101811e040221ec42908791106214844081ff023c07f40af811a02ba181c2f306050c1617983048153023405440b1811a02c2055c08d015510fe214843e8127022c04940978116025a04cc08b0131203e2508fea8fe7127c90f47e38fe61f8a3e2c7f30f891fa6430880e8633218418c40178fd2005a3e0c7e90f811ea63f487a88f431fa43d047db90ca1f6a3ddc8650f751eae41b87aa903721a442c41cf90d2073a3f0c8690fc12066418887a8fcf20c43f3481590a2206a3bac85f0ee9201642f8804896b218c25a47b990c61ee23b9c8630ee5204e43188489023218c414466f90ba19ba407c85b0cdd12d640c84b488bf204c22f480d9022117a3edc80f08bd1f6640a845e8f73203422f43198fb60c623bdc7d90631073e3dc81ce802f1dec00b47758eea005a3b9c773002d4456244808d22291b2e35a86caa60b1dac8ab51d9897e47628b9c6b722e548161ab86c8a2fb1ae48be51818d7246028a7c6b5229d452e35a914aa29b1ae48a642178d72085a227c42d089d018621680608e571adc39547338d6e1cca396c6b70e59130e21784c28d9b1ad436646c78d6a1b1a398c6b70e61031e18080c686270bec18945e18d72178287fc6b921fd179635c85e48bbb1ae42ee50fd8d7243f22efc6b90bbd178e35c85e2889310b422445b7886216da87dc6bb21f543de35d90f689bb1aec26e44df8d76137a271c6bb09c50b2625182c88d031a049025303892e485a8aac75d22a945c61439170a6030ad40b680bb08da45ba97fc4c50a8d4bf602f849d22394bee3218561109f213c417c851105d4be613d916ea5ef1b042fa52f58fee1e0a979c27b040d063610186ab03194bc624d8474a567143495952ef807e481a976c4d708be10fc407886510054bae230846b0a8d0ae615c833690a720c442952e984f60812973c27b056a074c12d916f08da18341b680baa5cb0acc96d52e388fe4b723bbc03904ee170c3bb52e18dba098296dc05525b54b7e23f814525bb09fc05152db80ae0cda96cc5d70bdd4b5e21b915b0c2d4b5623f814525a700f404f52d189d201a23c4c7e90f11022609d871a810f021c00c8088a59f182415b825ca59b1bd429652cb809647ea964c0e30b1e06c288cc04b2521083618c866f22321f62102c20d003a0812164c05d059202e2963c17b066d4ace285868ea31700e43bb47dd86321fcc3ee47a590ca1e9240fd18b103d3fae28a817f256539767f58e711cba04947534feba58e04840978feaa58f40b40948fcaa57309c495c52c58f064b0e119806e9a6f1e0c3c6c8650f1934d669a8d37066d4b0620086ed136d4afe2008f9ca57b49e44d752bb80624a1a859d0af0dda42ca95cc26504d64874741510185fa4402411c82310a21fea95bc5090a8d4ad61a781cca567045c958c021016d4abe370872ea55b1bd430c5143806208cc04a914305b91e8e01887a2a5572c8c588873d16494aa61298474a54f450c16c52a585860cda7e7c6bb00b6138a1b6c2fd07d60db272bce57025a048c0988e629caf3f3c099812b1cad3f3e73b81271f9d196e37a89b68c0f1a0c30385e10cb54a8e4dc89af0e7a26d2950c5910a594a7e17e836ca53b0b1c304825c89c31aec270529b8dde1bd482452998f6a06a294bc3f905b14a563c6886525271e0c948c0e300d1095612a8474a51f0a14946c1d304c11f3e3f487cea51707240e3835108394a2625b868ea50f08cc892485990b219ba942c0bd0042047292ec023040d48c6163860924b92106420886524614a0e934868ea50300e42de8776a4ff163c295527d819a211293dc40124f312bc4d4527781c601ba93ac0e303551e16262854c80e3)) (q (ReplayFast.packedGroup 6 0xfac90a4a3d8d3e1b3251dca3b176228f42758a3e976313bc2768bba94772ec451d84f7176d07fe0ff8424aa07013424480b0954b178457b4a8584da46ea53fcaa514fe0df45425501846608ac6f64e8384e209ac1378e82a9ff09c48dd54fd8fbe219a8ddc039237610d2a7dc04d008a37d2a7cc47308ca029400e826097b7049c04b4bcf84ea3a025e4c03526e52f0e718885b1e3129262de85bf19f920a65248829178613b42748bce97872f242798bda905313d441484ef178553de09c94bea9eb05fc98154f384e21862a78c1570ae950eea1d87908483090407f534da69a1e3aa77c1290a0a03faa76d13b0a55153e15486408a931524232854ea9d711ec04f54e9824209c404b54e787de0fc42bc54e588e6044c13154e3807251d2a70c4d70b022f0aa6fc4970961537605d857910ca527c2a254db8292536614a80a2a9af006c04f54d590221fd28f1d1e30131534e28a816f0ae9534614694cf8c060982a66c8230a5d532e22884b0a993131ca63c435104614aaa62c16d016d530e0b69302a9831e4c3cf8095000202aaa5fc46708ca0d94a5ec11b2977009c13054b9825252de01c8092a96b0d9408d54b390ae080aa58c64f295f087c2ef54ad888646bc19885e0843300b48f28219066d1b6e36c86db08e952ae00c802304150b2e16594a982ea02eaa53c47f028a151aa30c0370b7e51828c5c4272315529630492f8a9470f8494f54a180be127405c549f8ea60fc43299172a93b1a9c36e929f063a0fa48b88310a9371cec1eb8404a93319243964bbd8ce219fc2664af982120db257bcbbd15f22bdc2f38af4977b52642f685eb177952665e085e9177d525e36b872ea487140492154958a12127c23a5493806e09dc04a54678852519aa48c5d7291f17c4973c7791011214642892e6a91b09ec0e984730a1e14348b7826105664a7aa45c3f30e65522602180b6a90f1ee441f8618849b0104126548588da19442b983f30e59520e2849464a90304eca3fc50f0a8d51f61519114a8f711cc2a354798b321c92a3bc03128eb04bc0494297828a0a5aa39c6e90a951c9624f8724a6834d043c054718eea1e3aa37c4a102ee02daa36d3390a02509aa35c2a3017551a60ac80aa8f831f044235467a61a17e4a1e5465894215d2a31d1c50c2d518630b945fa2160252a2ec5050fb5516e0cb82d8a8b30b5c05787c7a2221f1aa2bc5990a9544c68988436a5af109c2de92d6a8ab00d498f5293806a4a4a9d1c60927451f6698887d8a8a700340355127806a449aa28c6dd253d50b6263942ca89f09ac2fc94432835513689881e2a89700d4263927f104610d2a22c27f288951263c4806aa88f0ae40c1c183016d511615a80a10172119ca1ac02304b9449ea1a9126a843144ca1054438af61f62a20c03b0b8610e2a1fc04d091202aaa1ec805101950ee89c927ea873131ca1bd27f103a208488687f901fe001421a54358f06170c3fb8436a8671e849f253ed81c64fb2a18c2a9015d50b6a168434a83b00f4a0e512d891e44b2a17c47f027e027aa16c82326d950ae37685910a6150a62a585470d4a1b643474017802e1ffc21b46e38dc60fb43965427a272117aa12d36d27ca508e3d08826a843183423a527da4fa020aa0fc15925714fb602293eca83b09fc050527f898e49faa0dc5c327c1506626b855ea82f17e427f87b8a82b1e5404c541381b2138aa08c05322394cb628293f90b0a4434996540f8a12476aa06c48b0f710ae605b82b90171502e9d98098a77f04bc9df539383a64e4a952c2bf2549502627481aaa80f060c0c2833685730fbc15c5405897e13829b6c58526d9500e9ff9118a65f44640258485265d50062848544a7ff1e0c3c69306a7fb07c401653fb863a062a9fcc15b0a0e03fa9fbc21b089d4fd602d805d066d4c36243930ca58f05f496353f3885a476a94ac04525294fc62828159267e03fa9dfc429277d4fbe0118208a7db05742c493e527d706ac9f4c7b50f394f9e3c0911127cb12340ae80aaa7c702ac8898092a7c317e430b52f383a64bca9efc34b01e54f760719272a7b700e42de93d9a766024a895c60922554f5e12e8261042a4f561f482cca7a7160c294429d89020a7402080a4a7a30a3405153cf8f2e01aa14bc481052e028a9e6c26901294f2e2fb8262a79307642db53b1a76244529e3c6a106254f1626b93b6a787135c5dac5d717694f061a78244a77f131c43053bd891a057c05753bb82ee128490b53b989ae4ce49d493b6a3bf128c8ef53b7890e175c21e53af807209a49d753b5812a4ece8d58436a7631e643c68094a75f46ec9b153618fee4d829d6c1d90b9d4eae10182070b8e0c4a9d4c80510414e9e28791daa74b1de42fa48178f2a205a9d1c2c704c54d7e243935ea74314641b5811aa73f1234929539da6521e5c0335383891a4e0a9cdc027040d4e662479397a6b602b29cad35b22294e4e1438206a7231434287929ea71f09a4114920f1a6e47ea9c6c603050209729c5c031045e4d8c97a91faa713145c3475387858e45c29c2d2bb1a6e483a9c1c15f01554e061a486ad06254dfe022806aa59708a4965537d87da1b8c399537b8b5e177a9bcc2a305ad472e8e58098a6ef02dc02d83368f7b1ef43c78098a6eb12dc26f5329891e4ca29b9c23300d64bd421a430b86160d6a9b8c2b522e1) (q (ReplayFast.packedGroup 6 0x480e0968098a35b2004888804d235a02ac26994f08acb01149c544fd83a60d94130448388fa11cc310854c8883012c2204455890615949f985091f7e12142468fb11dd6017c05c8455056a3e3222ad3f30aca14247df84851f621234775805f0a16143c27e8feb02e2031c23795690906137c227821b005a11dc22a84511b823e9c2ea92031efa010472980b9229a0a8c2398233228e458c132826d1f8618bc3878f9aa7e73e9cab4845929ba11446e0956b1ca650e47df848d1dd64fcc7e1915f04e24bf47c653f38aca120c9f994dca87355a42288dc1085a13f42b2847709061164a1c93db228216f408f87fd239a15ec3748614aad755a4a6e84511b8210b427e856508ee120c22c951f08ea0994311915f1f8553762b284fd0b4a11dc2418fb1091212147758fbf02ee5372ab4c56509fa120c92b556781b2137cab2c6892961558e138809489fb3dac2b284771f4e13f47d884851f7e14242cb95631ca600e4ab28dc100964a443c1878d0fee024c21a92ff823e4bfaab2d5631ca63dac27e8fb1090a3efc2448eeb260605fc7ab81210aca11dc2cb85091f4e11549ed88611f8613142a285470e1e052aab1c56509fa3ec42428fbf0b2e3e9c23b848308b212c49d38dc1007a4424132828d247255567e18f7d00764b5a9d3c06508a513f67d38f6b2aaa370401a80e309fa394c9d38f8d046601bc3c187f722824d8c7e191611ef94e9e01a856508ee09347be9363045e1e163ff878900dd13f67b595551b823e9c071842d0aca11dc22c93a71f1a19ac3348fc71f86164c36093db228216f408f81210ffa1fec7ab857b102a143c30a84fd0dd21e129d3c0350aca120c119806f0f061e343fb8093228204847e193a71ead55562b2847709060164228844b0892558c98184b1017203642cb821f2aa9558e22884830aca11dc775848d1f7e55862cb84b0a873503c7e153d1806204bca0145658aca3ec42428fbf09123bac7dc93d11b824c0c9dd815702fe3dac7ab8fa7024a115ca1c555f886a208c294555d81c624629e8c56527a23e9aaacc0b70396016c02e8408a7a301947dc84c70996114c4dd4565890615947df848d1dd6017c9e884510896112405c821f2ab1556e3fc9326aab33efc2468eeb26060364aaac4df0d12177aaa8c4b728c3036426f53d18aca3efc7dc8dc12aa200bcaaa8fc308f23e9c2639461086a394c3fd91392672047c9e85555aaa23e9c017858108ae131ca3084351ca61fec23d9139267214a408f86f501460a247cd55519f4e131ca308035086a394c3fd94eb2272047c99c5461898e12347758031086a1fec89c9339025e04a47b58f5726e705b47f545659f72115c2b28fc309965184aa88e5326e615fc2cf859d1ed63f1c09786ed0a5a209c3ca8f6b29c63e9a9b9c48326e60164228844b1f4e131c04290fd0b5e16f45d353739b8200c422a8fa72282131c9b95551a8c2120caaa95571f4e131c91c9550aaaf11eca6555558906167caaa8059108b1144041844901a22112aaacf6b1b8211ec22b8fa7013e047ca2554619f8651842bf859f0b3a3dac7e386ed2aaa394c01e80411b8203b47d38f7d01c6131c2e18425148d555601784572aa704bc9b5c52d26d6209aa30d461098e3e9aa30cfc328c200f402095519f863df47d385c31b8210941178bcb15fe1634123866b1f8d518601784551ca651847be803f1f4e370421a93738ff61ffc40a878926e646ec13882791f1a3e6c97e84111dd601144308069023e03740e654619ca609dc22c9460aa9f09dca3053739b823dac076858f01c6291427e859d0d823f1a261c0c5098515967dc8fa70aca19a47c64565898e11e4241842d0c0611d4aa793731b821144224856509614dce2638035086a1ffc3c4823326e601bc02280e31dd655347b5554f808601645e48dc0aa9b05dc7f548219042552e3fc8432aa9346d404954ed825e53b404b554788f64b4aa3fc13f28fd551641b878aaa8705fc08e554189e22e3aa9fc6c1175554f609388368faf01243eb553b96a613d45a155398b26161c82541b18b2606c2978c42d25e154de09094b6aa6b017c24e8448aa67034427043a1865a0c7407941e183be07841d05531928224dc2738938aa5f2504278893aaa5b009c10453efa7de0202a95c489235954a615482d6aa4f01c43c7552582be4ae2a91c2730131548624b80b6aa3f11fc0a280a2aa3b032c063551b8e1e1c342e4551987e61cc2a8bd5171e1a16f478955178b8216fc7954b3989be20a2595c1d108de00fc02b802c87170e2c1c8837f16d129ce5958b2d14de0dc45394b2d96560dd41bd8b2c966301149a0806a965729c4595838716612cd60a383cc965f545c59c8b2f06e22cd2a8bd51716620df4596551786ee0e245954b8d971e2e442758b8caa2b033c065802caa2700d40345511807202528e9c04523a602b2162cc65008a302a160c2c1058a0cdaa87c1470e0e1522a86c97f122613d44c452ef88de4bbaa85c5c11ef520de8869111091a20daa84c5bd086d541e2dc93d980724f62a82c0d50059425626f844ea0cf0bfc0ec92b29767135c2df8bb2a0ab109c9014e938d5a0c525e7cbcf1d253aa675490671d0609e413b9054a0cf419c84a827320bd419e136826920cd3aa67228e831d52099c7464bb7930626042758988976301140544a3f87de) (ReplayFast.packedGroup 6 0x9941388c89047a074c10382030b721aac6558c9b009a005a655c5c90b5e565a2a7d3991806585cb3e8c9f0072109c04682f905ee02543c9878b10a61dcc021804d1936320c43d842d08ee1144248966f2b2a11242ea80d5097e031c287922508ea32ac2fb848f0a9d585e01c965f194a170c13b96172cd9597e01c965f192209ccb0b81e6acbf180cb3e8c9f08fa00e4387828b0c5e16e43348c89279b4f3413487930f7e59829ccd3990aca320a9ccd65f1912109c01c808d05f20bdc02287730f16483c3ba879b28e259f464f9399194a09e464894a51956123c2fc80ab101a055c07d91f918f94e669cc94a519554e660229398acbf109c01c808d008a59c4b2f8cab0cbe3292b3ec039084e023417c82f726421fd43b9804518064c843fa910d2cce31f43ff8795007221740998c912cfa558c9e68ca52cff55dc641567da642109c01c808d05f20bdc3fa8773009a326c02187ff0f2a025464484512cde19a413b8ca4acf71e54a5b56798a02157ab3bc5f90c8144ce216849108f244cab3ac12f287750eca71567386ca52ec08a5671811a0be417b804526521dd43cd566f9912445c641566d84ee5982b33c1292ccd4c9e2dc9326acbb09b4b2e41e780720bdc17985c104e6079ab35c6ab0b9152e609494b9236a599ab34c2b72889599e17c82f526dd51c617c82f7007251c4a5b5613807e584ab32c49108a2495ab31c5090b36151ab30c2f705e600dc0f352ffa6024bfca5b565d85ea0bcc096965cacbf0be417b94712ac559761fc8398aa27012ca89559589225652a0dc26b28354c4e28781410a9908e611c80832626021211cc05700aa443c11c8086acb305bcb2c565b84fa0d8c159825aacb3145409c8116acaf180c1b1825eacab0a7c05056538bae1902897c58909ae12142af484f809a1224427912ea22f00fc88b565182aa24bab27c5d710c559362488448908b00f402c84911089592e146958cac93126423a5647822e11ac05b52d1a5a210fab22c4c72671590e9a7878eac8301149f2563f84e2216ab1ec475249710bc925563b8ffe1e2488c53e7808a4f9c9485449846651248a04255827e143c23d849729d6028c00d801f04aa046ab1cc4f712411a7e34f86c6ac6f08a44ad56358bae270a69bc031257634dcab156338852140424287b8ac6303b4488562f809646fab16c60304b958ae24891daa8ff11fca3f534582264d12a26d44d086d58a627f880cac4f13149805449a8921ffab12c08d009a519ab11c4b709b958860dc8082a81b1404a06561f84d20262b0ec607253d56ce24995b28e430f6c36a835f26361c82914d4eb092e48a28dfc485237d586e06880eea94b0adca524e5d8da61be272bce571cb9586635691d4ac2f1efc3c980948fe33d240948e44860f1a6418346f786821a4c1bb86d3080a1fc437b43058d2a0c12188c6a7062146863b08353234158560a39606ac2708f410356118d361b1ab07c7d1060d58361f88730ac171cec391c6d10e4558261f89496aaf71414abd91b5012d581e383854aac0b1b5439153ff806201149ff806aac071ab48b5560186921aac0fc8314abff1a841a686ccabfb0d343508310873f02641cf87e58fca1e42afdc5a50a8d46de0a391b6abf31fe440655f7885a10bca9955f5913a00b2222c0db088a46ba920c16d026e490404f802108c202daaf9c9af260a2792af8c6c10b1a2792af7c69f0b6957b610f82ccabd71c9c0bc8578909f46a498646458c8a213c2ae55e9848a021aaf3c9c52bcb453c8a98086abc71e8441955e1a2a6453c04055df87761082aeec0af0f8e0b62a0cc5012831576e0978096abb3056409080af0f321e343d28093000a03f2aebc03f061208fc101557f807a55fa858d0b104da3acaaeac1492b6d574e09f80a4aba300dc9e654b58a1e52d2ae7c70d0d1d57369e79328ab83142424995c0ab97048404951f98a1e05048fc55c9866e4a941b1825aab8f0d9408a47d7808e1f5aae2c04700cd570e02f802cab83165c2bc55bfa6520aa4ade5525891a5492adec7c705ad56ee14480a2ab6f0104adb55b980820a6405052c987f24b22adbc2990149561e1fd9586ab6b127402f8feb0892055c269855eab67167c25855b18eca0732ad7c34b061d56b602c8084ab570da412d55a9809a4c32ad3c46704c15696238802c857b0af4a50523184fe48c2ad1c6a123a9568602280dd02ae4d069a080689fe705647f9559f8e3e272292ec01924b95676011821b089511062438440ab3700fc9794ba197421d045f15599807a447aacbc49108a2565602c844aab2716bc2ee559184b6563e013811aab1b00f4884558b809644949a8930cab13451404b55878de20e728fec41123f9561623f813f25a5560e1cc8747073d560600580fe82d7030c0b58116aaff050c04e557d846e0744101557b825203faabcd13b012d55de14d860309f955d62e385c50d1d55ce35e88570be617bc11285b904094bee05b80b902ae0a8c97d55718922114aab7c6f50bf2478aab6c34b01e155ae1de8716a88b0d9412f51ad891246b298ac287251948c615a93150142006400e923101714c5615a846108ce4c54a22556989020a7c051527d80a649f49815433a4020134a19880aa9e311ec12654dd8096135c9ab843ea873141409280fea7e704c42c2850125994e2e01e82892211)))) (q (q (ReplayFast.packedGroup 6 0x32260938dac990702648d5843498fb14142808dcc97f343dc346910e97ef131c6504bf58d72113a463c12f26d91f9628387b887370814a5582f385ca02e2178c23b2d2d0a06283815b0201079e17d82fd079d03f618082fd0235005e00b8c570072109c04582f705f203f413280950f161dcc021910d0f261f9c24b81e708fa0bd4179828b0502169438d80b70c5a199c8dd84c50a92151408f84ff268a040c4d18cbb2b06332a140c0fd04ca00e404a879305025aaa0f3c49701fa099417c82f70072109c04580950f161dcc02181e70fca02dc0b6828705160e6c5fa82f08fcb079c01c80fd04ca02543c982818fce231cb3682871905079e24b81e7118e31f43f241e781fa231c5fc8bf701fa0a041438d1303ce33d263ec28101f92fe61408d1c918f0a2c07ec0fd2d051c6e09d816d25621c6a3dec1d326b10e7e11f808085e30bdc17843998bae1102178c03904d21ef489040fd8cd20be417b8039084e022c24b847901fa0e641cf85a51912231c2dc82f10c4e4f349ec8437023e1fd43ff854b221a1dcc3ca850b0a1a010c04a966f016e09b4b5448c781fa125c1cf865f0cce19a41cc8c8905f20bd401c88c728de02dc0ab816d02ea1cc45fc8c7d04da049c9cc809498fb34e4b538d3b2d0e3e725fcccbb19963324661826d2d0d0e7e1cc80fd092e19a43f2839f0b720bc49ec8bf597ea52e40998cba97eb34cc0938cbe85e316e49e682f905e20bdc01c8427011605b405b802100861dd4a38878f023e025408b811504da145c3738bf92aea33e21cfc669092e03f41cc87e508f2231c05b816d0c0618bc64f86e929720e7c65d48c787320be417b8039084e022c00c80230086016c3ba878f012a09b4b5247e5884e022c6898d1d2d4204cc0b6948928e10e6607e8479092e19a417c82f505ee00e4213808b0732169438781470a92152c26284b908e613fc287850d086a46ec31787f5221a1dcc02180b702ae041465c82692cdd0e661cc8c7c8737340ca5c8cb487335a8c07ec0fd07360e642dc93d90b7200e464893b519ad0e661cd87e501fa11e424b82f505e600e433388c701261e4c3f38bf504da59741cc83fb19e52fd601c80930f16443417c82f105ea2fe4301862f0dfa1c24925847509fe143c0818cba918f19a407e87e50cce10841cd8497195e2fd46598cd719e6143c13683fb118e476a5fac0fd19210e6e07e86690072344c668812d0736024a3f2c0fd0cd200e43f28bf517ee024c3c787f9264e00e404987930fce0bd46668cd704da561c3338cf2999b00e4049879122721e4c3f384792cba180c31786670dd23e742c89698990733e4b2e8ccc97ef04ccb468cd697eb19a407e87e51a26334409994e307371e4c3f386032a0e11e417a82f30c5e199c374839b1a5503f624b86692d5a16e46418c8927b211e42dc870f279a59fc07e85c50b8e0bc45fa812117ee4acc98a91db06ce10bcaba4bf58b8a171c1788bf525664c548ed8367085e59ba07ec039199a32d409080fd0126056c3c78d070ff2165c28491c7087159fe2dc93cd2cfd320eb5685b919065a24b454c838cd23224abb96ad0b724f3464156adad5e1c3cb5656af98fa59fcb3696aaad5b11e4b4f56ab8cd232229dac26d27694e2628c9388a6b309849ac825cad530be417a815702ee04142838d38ad4f11f4134860319f218bc8b893150dfa4d62b52cbf905e2574467c91710416081c1a492a498fb327ca5c8c7cad4704e40b696738c0659cab50ccb929723472b4fc6030c5d5a762328ce588e618ba1cfc2f505e600e41368133073d1f9601c8d331a3a3394136965d0fca0252b4dd1392d33131c2985549894205dc05d40fd85f20bd401c81212a9203f2b4bc30904095a56230846d0c5d5a4e33986830b9d4dde3ac9376ad231aec06c8336ad1f0f2408483d087370ff41cd4c91825a3242b44d68927b15a36096812f1a655a2e65994b919c95a260978121197d079617b82f303c9079e01c82730f7a079a9d6c60304c24c549d6513188fa1c3c0a391cc83cb44c40f25411892e5042b43c71f13195a1609793d8ad07005c62b5625819a03baa26c03b289955ee2439624aadf09e4ab753f1824a4fc2987c08f261d21967f58864a9bb04a4abd46f78e8a1bdaa19c48529b92cb6244943287170e2c596535f80764d7a996c12526595a0601a9290a3db022c8f655eb8b4257aa900c4892401480e018920297b709e45ed536380764d8ab2bc03326c5073e17b81ce896b10ac25a56558516595ab05c4812ca90c1619e8304aafb00fcabe43d787ae582ab02c3db2c09555e248955689fb0a0c27e550f8b4e543aa6dc47f29b559f623d80a2a93b0eb4a4e42cb89460b2a904c4a12411575623f95d4a62b180c98a53c98c164f22749c34b1d2559c606891aea3b31aec8ec52058d3a4812b37c2f1196a2fd4aba566d8b824f3601c93ccacc327e44dc874513f5597e1898204ac5710b423a5617891e494a978c50f25e1445e02c8451222d5656287842d2c554e668da80fc995f04840938cd699371264216940e9807143c09d854a8a9f1e44a5b4017a732300c00b854f193611443338caf0d82579a9cac3e3059932ae1a38422994b19dc364454f8072109c04682f905ee01343ba879b002e585c9ca8c82802f4e646019617190600fc01c8427011a0be417b8ca50a9e) (ReplayFast.packedGroup 6 0x566e13e9754aa3712343dc53418d564752297c45f227214ba79cc2a325e13bd634287109ba31a8c3884cbf875a09820f3c1e710b531c611e959a93df5a8421b41e793de19ac0f39341294a09e47ce860f0db23e6c01c85bd086e1ff42bd97510dda3e5236cc1d3291a169423b8f150a8e1a9438986d90dba5d0a0f3d3410c1e27bc13281d32cb619ac63884112eae32fc01c85bd086e1ffc3c487f522221ff42bd8bb11dea079a65fc03f047a584c10182fb061a5ce479c41e7a94a16f4132808b084e3704208975703a6596c2fc848f2ea21ee437481e7197e0f3418483652a361bb42828dd0aa3730646e583372dd25cc42cf8e169deb27bc208975703a6596ca5285a51dea5cc43749737007e08f4b0995d70406546c17d867d066d5cde2de8039086e1ff42bd97511b813ce601f823d2e6d31c613c8edf0cd631c47764ef5882216940e48477079a5c5c1f5975a98e300e42de84370fea1ff42bd826513de109cbac86110dda4d0437481d32cb652942088cbf079a079c18483652eb65d5c6388f391dea0cdcb7497310b3e3cd2badc5a508ee5cc40e491cd03215d66a5297511dd55d5e11a975585620bbaba9c6e91e2b169423b854a93df19ac78a89ef10b55d3e377861c93df09dc13c85bd13de10447ce974f0cca41a2ba7c039086e1fd43fe857b0116109c2fc848f0c2a1ee437486ed09fe41942d284770a964d0608f93da93df16f413b93d9023e183c21289c11efe26c425789e1039a1d1c3a489ef0d9627b25d8c04524e647ec06e8225038a2ec41774f17808a4d0278ac60f2a2e462c78b84110072183ca8b84370ffa15ec212866b1e293c5e30795172e9d3c5613b8f17138226c4257866513c23c543a397518bf21852ba7c777231609e47855733a94a5ccaba6c27904ee3dc2ba5c2fb05fa0f1aba4c1331f755d1e22e8528ae8b131c7d5574384f609828d6c50923594d369a68098ae83170cb509136ae7f16e48f9573d85460bbab9dc1cd23421522b9cc67d0b915cdeaeb9726a8bf00e4a2f573582de04e41b29254ae67123c22a545fa8be44fab98c1cd019a0722b97c5f922bd5cb63bb8db0ae574e2408e57298f362014900572580725c92b93d10f26555c962638133190555be099956eae47131c8dd4bb182ae0a8c5d857218b86186ab63d6c70fe95c7e3c687f725fd5c7609792a0a64f04840ad9326a5431bb4950571b807215142a584c5023e320ab8cc4c71ec95c5e28781410a954b4602592d09ab332d46ac540188ee165ca0055278452549cae843d78bd20f5c31f540989ca5022b8ac27123155c4e2cd9220ae2309a47bd570f8bf244fab85c5bd2e155c3601c9508ae1700e4b275709890a1f92b83c2332b155c1610f85e2ae074514ab15701a43a3782b7fc12127b55bf60a38548adf7183412e56e782da5b9ab7cc347066d51362e0944cadef1fdc89b56f585fa0bfc90a56f382423da2b23d6e90fe94906b239240ade3533489b56ef898e5334a2a56ed90465912b75c5f92dd3122c3f2536d89164db2b73c4fd06ca04e42398118a3d347a430e56478032006c0b681372c8d5b8689b85c304ea5b82b72c6bb0d6e15dab71c26f0dea1872b70c6f52d4121a60b6836510d15b7e13293588eab1d548b9408982da0222b6ec4d711c15b6e1e8825107955b663558312adaf586418986a70a915b5625d84cc873f00fc074839eada7085412256d187c61072b67c50728cd5b3633f80c6ad9710dcb64d15b0c355b1e400962ead8b17e4a0656c38f4a4fe2b60c5f9090e1ee2b5fc5f9090e1f6aa29c035226e170c13582290ffe51343c49452a76b09bc37a93b4ad7b51547c356bb8ad650a2b5cc15b0a0e1582b5bc7f728a95ad627a85f2ad671ffc3c49276ad6345ec7aa41d583aa16dab57d4551f6d515e2849456ad5b055c08056ab8bf2186298cc26f0dea04c498c56a981be1deab53c5f92d114c462439310ad4b0fe4091944f09e606a2988c5d70b7a17e421b934b10c61ff41689310a87300148869438ad4701fc52956a18ffa15ec30e569987ca0eec20d56978d121722b46c0c300595a2e18e80eead1300ec2e1826b26955a1e17d82ff04115a0e0029438acff17dc30c566f85f60bfc33c868b2cdb1724104565d8656062aae9c23f046e0cdaac3c4d72355560e0668336a52f09bc94b5507800253e6400930ca9730a0c90e54898bf24d2aa43d1371c8550de2638505024a50daa38c0270405513e091925e996b127465a53fd84de4ab2958c4a102fe4ac408e53cda68a098a9cdc50527354ed62fc9486a7370494295539988fe574a9b6c427289d4c9e200858b03594bc60e992f0a61300ec2e1941b0f82078a978c3650506096a91ec1d32669471e2bd861aa357056c283855ea2f70a248bbc365027a52fca7c923d014937368e287c88fcb023c3f24d3b86ca0f3269cc5c304d6185a699c3e5083534ae20082dc903f04c42c293f3103e497a68ec47f25e1344e09681ac9a0f014c01f91e49a07014c02f845299f345dc8bd8f5099eb08049fe4cf380364e6a66bc2fb05fe082a666c04326124972665c56d089d332689d80988307016c0c14cc38a0a04a42964cbf88220f4215cc05d057132ee15d80ba9973017c7f58171057132d635c86bb1967017c2274caf82da0462241c47d090618ba64fc12d1f2932467b281331ebd)) (q (ReplayFast.packedGroup 6 0x56ae15995aaaec312bc414575f87de0722b76d6ed26415d762639082aeb71b044f64bb18fea1ffc88887891761568624795a0ac9b0164228964caeb30cc418f80eeae9b002c8df57398432087419b573782b236b2b99c12f1f2956461b29590ad77038c7b4562b8a1e4a4423b87830f021e343fb911125fe4f942cb8fbcab5b3e640998fb6a4cb02a47744b358a1e051c1b28b3502361c043868027018a499413052e1a5c24d62ab8d5712c56114a8d6c4930b2e46b2ac7c6cb23420732a8ec6f12485542626b85870e3e2f72a5fd365240152d63788530a59f123478b52b78b2e4ada7efc12f10b93f2e3c492909f9306640d18f169e0f1c3c23e862e9b8b19fc26444839b8a376a07dc70f090502a642d8265015203ecba69117047a00fc3078c7103a6080c35585c923aa0c4c344808706420d342578b9f89c22e7a781c12d1dbd321e4c484f113052a560a0811b07624c4a07dc0fb10b5153619a832301dd147e17d82ff0405102e250817f016d03ee054941104ca02a430780fb007216f421b87f510021ff43bc88530af609dc13280a903ce102c64393da8817099477c851f044a102cacb85d50be1147e2059597088a175400e92cf203217e4ba8848f0c7a17bc33587372035102e2059010888b1144ad6440b809a4c34bac40fb847a00fc63881d32cb6575c10182fb061a172433e8689086216c499592db005a13f4a8e40a981f6147c0548eef27b503ee07d85bd0a3e02a40f3860f01223c0c222854d051e4bf415a81d3220e0974978825b00ba016c305814d05fa2a542e48671061a1a8cae4840b07a12a562298a94888b3c0c07d80390b7a10dc3fe857b03ce125c3358477051e0ad40e980bb220e0974978825b2cb6009402d85f708e61b9430a949903161ba42cb940129be11142b94f038a3e02a4781854d27b53c0e01c85bd086e1fd4888851f01f602a49ed81211b3236b4a5291f925e237040ab82a3091e02ba777c12d1b6933360a094b498bb1314a004c599b5e15360978dba8a3f079c0548dae81f702a401c80fb04ee3f743328dc081f736c4054c60f007245043ff87890152125c07d885b04ca0ad405d91070032008c021805d00b633348fd822505de080c1f296f90d565ce207dc0a922821ffc3c485bd0c1e00e421280fb27b6270425789e10346069403489b100860b9c88340fb8152079c01c80fb1fba19947b540fba2821fd440081e704ca09dc15a92fd220e40440118399259e4062054d1410ffe1e243fa911100724f6c42d826504f23f2405480fb0242147c93981952e664ae228fcedf25e23b5a07dc0a90b7a45043fa87ff0f124f6c42d826504f23f2408f91110ffa15ec0f3860f0116109c62c804523f6089462e94a525f240bc2fb846708e6182cba8848f01f61ba405587b91f96055c28f8117205a33cc8b3854c98bb45049ed87f503ce109c04594a525e23dac02280fb1e89316608f8efd294a4be49788f070bee119c2398eef2ea204a4b7486e91e023c0c2cb854a815345043fa87ff0f2a1e249ed885b04ca09e47e4811f100244440f3803905463f7ca3b812101523b7c7728c591dae317423b94a505620acc1b284fd23f2143c775846d0c16046c1cc85df0042030c0628ee3089e5aec0c74fdf854645043fa87ff0f124f6c42d826504f23f2488881e72a12494c2478fde9f931ddc88881e7084e5cdca5f811f1df240340228fc906ca511412d84732b1d3f260458fc901f65d66332901881f744442fc848f015603ec3dc57378eee079c01c82a32e6e3b6c054c04524e60654054573785463be492982b7091e4062821c59d20855c2e0978f76adf30becb7c56cfa3925a02b23c2b7242952fe6438f709e8f1e249394c87990e321408f8121025e3d1c7bb8365297e47e4287811b004e030c062965b04c2063c3058597285154260f38ed8a9130894102534b8e0e052a879c2771b61436e400878aa11b038c2c9812120fb06ac8c680929fbf52947b547e58e3a4a8c39f874113c9079e0f387e520fa48da5cfc4cd10511f9633287e503ce00e45cf907d29425524a8487f5100219ac71490e12c5e43ca5cfcb9f20f12f8617e82ff04c52e7e3f281e704ca09dc5cf907d1fbe125c883866b0176017402d8d791af605d45f0823b066d3f7e3f2866b21212e7e13c82770fca079c01c808b084e17e483e94a12a92125c88380bb008605b45cf866b1f3a47bc11285bd2e1610dc7fe964721b52e7e335908d20fe3f7c24596ce8fcb19940f380390fca2e7c2de9736973f09943f281e7092e1cd401c85bd086e1ff42bd8779056a441caa480bb0046017402d81750e62183c97c8b9f216f17dc30a4b9f90a24be45f0825b0822182c112823b05fa17d4ae487370e8a19c42e48b9ea0fb0ad40f347e58fca079c24b803920f216f421b934b0ffa1ffc2fb857b0f2a187404c86e90dde1bb408f82b5220e02ec011825d04c609f49a28f15216d41e601c8fdd8b7a52227ebc6e92e351f960f392fd04ee09940f384970072109c2de84370fea3f5c83e82b5220e552405d8023211605b412e84851fba17dc3f24fd79002125c21385f9056a441caa480bb008605b49868fd72dd241e2babc6ef2d550bc614782f0aeab5b1ca2a56cb8b865b2ab9bd34b2d4317dc15a92f8a3df10448f74be190a2104415a82ee973b2f845f787491739) (q (ReplayFast.packedGroup 6 0xb94b6956cfad9e1e6ac05c4cb1375559ea9a805f092e112c7f59567220d195e32b821f2f51535626b858126425354b3c5425918e04bca128827000260263ca9474a25f46fc9aa912ea5a704dc969580782aa4952b24c515085a5922c02d1112259600e0968858b0030524add57ff828656ea9fec5f927f955862499560affb05fc2bc57fba8aa3f2e01a80451f961ffabfcc03d2c155fde13895db0f261e442bd913926661174b8e57f59fd6537c2b59534afe70d4407857f1827a56da98bc0970f261e442bd9139262e186a9abc48d09ae4d5ca9557ef8ed61b22b0dc1c306a2586a541c6c70d9e19d418f85de94e729cc136826920c529ce849827320ad0e2e3388dc4819f29cc1c580cf14f60dcc53e40cf870a0de454140cd819a033c05b57ed8e6e26da9cbc7e513d14d26198831f01e146c6069810726911fce02293968e4b142439291b10fe51b5605c83ef016d0d7e36a835eafd700fc10383492ba64b6cb464cb9893a32e2bf4c12901254fc6022815927e2001478b57e7897e035406352e3827e4b8abf2c71107915f8e02f849d08955f3e28a82fd06025f3abf0c72d0af15f7e38796fcafbb003489057db845e08ac60757cd85365f32becc1432ad1570e17f8301085a570abebc13b2f555f2615182a92f915f5611582d6afa718a4a6757d185fa4c52be7c16f02392f863018be0adeb0a8cb7a57cd85fa0bec3878147079d5f2e17f82fd27455f2617f82fd242a35c2616cc2902b230b2be3d7af030d5f1617f830100f301e4039802caf875eac65b57c1845633fabdfc265299d5ef614594cf85fe0bf4a67528f87f22242544c38715a527fe1428198833b0284233928e83330c9c19282ff05fa096c1308609059906560cc819d032a2a220ccca33033227fabddc2fd05f6266e4cd899f06fa26da602c22918091f1e3e39296a9a30bfc17e94d085231a2c33c82ff05f60a4402085c904155ee688994b6af6f11fca0e57b5807a4cdab23c2ff05fa591a616c15705fa0c046148c2d02ba047428a8c48af670a8c90a5769847a5da299bc2ff060210b499b57b182b6141ca1952b18a2a4ac2545ca8b06fa2a0abd7c1412f555eb634c8e5ca3bb0a7c8ee57ab8a1e03f2009c12100255d8ebb18e8aa7f31b043a74013a21a5ba400993f8af0b04c4bc257a98b66177a3c2c7852281564613e9590af4f44ec29857a59fba5c3c00094f9a9f220fabd1d40719760cdabd0c2172b26086c103579f82423fbabcec71f2b9f573c40456d786965b5abcdc17f01795d9ebb3878ea88f1284a2354658a2a05fca325799856a09f41b2825aaf2f121c26b962f0e3e5e56403882f0ab911062e085d7045e1102bc8c0332f214a86282812525415e4e0259467890e519abc8c22f2b155056a0a8846af1f50f4b17578d82ae4c92bc5d14126ca0e62bc4c6ed2ea1523e2eb822f0b7e1106a478440a2ef0a548bb578786ca0552bc2c6f50a61564628781412b215e0e3538316af031de42f947c18f82185abbbc15b2eed548e01b9522aeff162426b8bd8aefb18b42a5483397d2453c52c47a98f5220cabbdc4ef12455dde2839776aef34c3c40e577789ae44bc9aa93b6aeeb003498657738b7e5d72bb8c6850e25034606884e2aedf3924bb6c0371ee55d3626b815b2356141c091882b105a1e94402974d01fd2136425884d0fee201421b800126195dae2578bd8830712840c14c2f985e30b419b538d856a4e32bb4c03f0a3d593e2e0964eaecf1fe421c5765898e39324c3c5d7130d5d8e38f8e90aebb2d5456485eb16ad5bceb47814ca5d735c46b983369b97372c97586850ce6133238ac6770e29425634686812129461e8c3812702663d42b57c1211ea933ae6758ced066d58ae0a6892eac2f45e41e44c9f825e327aae7c8530c7955ce066818aa4cb1c1cb8b47018e02573a847c27d04b9372e235846125d648642a54483890604bc0908dca90c31aa426486890b9d106620c92652ae6423c01c80950f1e1fe421b85b926c646ec054886118e25d72430c03901523dec88b8860a11f46ec0548bb1007202543c787f9086e16e49b1878b100202a4638908eaae7499420c80a91b7e02a401c80950f1e1fe49b18f7b086e47243c9877926fe17a42f6827b131219acab955ad8dd25002430cf691f5e013404a878b222246b443055a1825e3eda9b0d16725ff1a242665291a2d22d5a847d6650cca423a0c6c23d007e074c0c68c70a11f41ecad4908ea4b71bc492d5273809a4d7a5d8c4c71f6d21869f28fbc8db311dc8d685970f161fd497f4419a4ca106405480390db2445c7d7804d0cca3f0c9868c7126c2200a36cc0a9084a3dec2e089c108a23ebc026935f0cca3f0a20cc0a92ec6499420c86d91b7e00e4049878f239202a402292911ed11b66bb19265083202a46df80452de600e47b48f55025e58ac7db4419815236fc01c841901261e3c3fc91c90f1644449ec842710c24ffc2f68bb1044a00e49398265015252947e1848f24a60a8c279866b05de5abc8ab86d9038227925d8c03901261e2c9ff8225222202a48f786650546585c7e14419815236fc0548bb12b5a047c05480392b42106436c4bb184ca1044bb2811f015200e45d896aeaecb047c20880a9007256862d28665039a0724ad08fc28477123c78b4235847608d419b576381523ba46df85651ef5) (ReplayFast.packedGroup 6 0xa421afc3db06bd558623b9560ae8700e4bb6540583a65d0a658c6091961035606a9404a5f7122c97d47a3811e1e8a322c48b0c8950a62399428b0371b7c23a58178f1652daa1cc13729d51e1e3bc878680e308cc0385381840e4e04105527f82b2163c263850524fe531ca1c881ca9ab1214a6a57f3a31a52dab5bd6b710054a5694a9476a94f1424a5342cb85920b2c9bb57e58b3a3e5ab60c4292d814c2e251930aaf8b0a3430180a108ea00749a28260a5c34b8431757a78bf2510c9f056d18d12172ab36c26b03c5556e01d941b0b86556c4215669a6525adc3cc5621850a5632a79c265237550c62fc94f2a7730aa48a4534d898e04bca71858f2f4d4cd699487978f2e4b0a985d1df0c120b1c011802508ea02ec9a29214a5cb16d45805299891e50c2946c669083106c620080e3036148f694c879ca40f193c8a651d581b204720e3c1c72fe6072285ac4970e3532c613e9668992b1bb437a8f9c991f047caa34bb385064a325d7d30300a658825d6c4ad00212e460999522970300dc04a4af382523d3a55cd63f213d292ead482dfa6160b062eb85f9090e1902039c5050b02057c9ab401195e60b940088073044a0b0401f84770996039c25582df08f211ec232846105462e441f183ef07e20fa40e48579023e138c647802717665f9455c915314964554aff8663041609941418c9519622ebc5d28b8b17022eb42ac8377216932c6658915180724d32658ce531c965e947284c959f063254ac48eae992b56247588ead27723ad25d9cbb31f4a3924c0e8f829767131c5d98f86991f118c9034bb3aeca60745d84b918022118c57997c505ca085403982c1007e039c887867f1722198c16694c324792e460088af305ca118cbe28215221e12ac23b84cb0d6a1aecbf28c8f0cfe039c0748073058200fc6588b91192a119c23181d309fa4cd25c8c36f07f65b445c84af385be0b0401f84770022132c07480e7095611e423d846708ca59bc928961b010a014c02b8bb315e6198caf292e525b64544338867d23aa59b2972c3ef1092138cbf289bd09ca26fa8a8c03f2cde4b6c338867d0b9247ca5d9c2c1007e12ac042925108f259bc00880e905c2584c10186ab0b9219f49724af3859a0f8c1f783e90392098408e828302a50b0616093bb22a2004407384ab05be11e423b847b22fa2bcc21284cb175210645d984c71eee4ebc7c34bb39766138433b85b515ed2ea62658ba895e711e421282df22fa12ac8a8801108f60a8c724981715e62bdac0bcf7322923e0ac0ac65329cf0fc43964bb388ca11842b997e50eae453a160c01101ce12ac16f847909c60b047d284251f463e7c5d98f72a34f469c7d042c188ee132c255847908f60b045d4d765084a60345d34af38cd6453a160c4790582504420c42c1802203a4073847908ee2bcc5fb84c729ce328c1604af388f2109416f917d22a211dc26584ab15e62e9c2f48ba8afcb2e945d184eb1755586e00d80210109539e5d884c71f0e51367dc85f92d123dda928c023003a02128a8c01101d25b4a5fcc26904e2420a3dfc4e314750046255808724a2198c8a982df17f20b94112847908ee11ec15184cb29ce586c190823f069e454427184e1039a055c9dd816f0cee1a1408f87112fca0044a268fa52ece606c3df544d801a6054a268e42b02b605c02695891f095f96132981501fe5f941389819976226eabf2cf6f04ee3e2a07fd8191f49004600880ff007202643c59111302e5624bf25817aa2e03d471657e5aa063e1207fcfa5303603fa008c0112ebf5d94724561b8d76021cb69803f0106015496d95658d1a1382a73c4ab010e494433191531475494616f8bf90956021c1728215059a4eec981805302e2138c041803f2da60d5c51d4bf987c60fbc0e542df88c20164acb84510892087cc0b84ad0c9e494417282cd17f20f8c16f5251ab2e1144256846100b211245fc8086a3cf0fa41304bf98c9e087c35c846508c252c43408689221e539c87b444d97623e9216fc05908a2020c01f82df04ca0cb418e83ef07d25f940e242dfab2e1ae4228846100b2112416f803f24a2020c04291e701ce11341f783f1095a1194230956487971a2487b42dfb02e565c10f8451303e0f2c04382df095a608432783ef05990f2ec0f98172b2e087c35c845108c20164224847908ee11ec07498232ebe16a42cf961b17f243dc1f486770d0a0c5438883cb05660a82bafc21f0c9e0b8416683e32ebd608e10f846508c206cc0df864f05c20b341f895658af2559487b55418e6e1cf45cc4b91aa822e42bf2c45108c20164224847908ee11ec23280830396006c2d4859f023a137c0a986770d0a0c54bf25821a2a25b4a171c2e3069e5b42c0fc45112f9605eacb821f08a2118402c844927764c0c0b884df0d120b1c2ef47bf80020034bb380990f261efc0f18f72aecf3ab40268e329c5b00e4bb340ffaede02643c9878b0af6444430b845901623b82008c425302200447d28eaf302e3ada008ce43007610e43fe87f50af61efc888910d03c6004407f86171d7a540c71d40ff88b2117405880ff1c595d9ebb38098b03b09c4ac4581b8b7e562482b581984ee09c482b58178dda2e72c0ac42530222cf47218e5104d63912c09cfa51d2a09ac7425811b01a3e94c07c5bf1d0960362de85c11d1956f6ade80acada7))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac443387df06261aac1b0869109e22acc2f68ac08d23614c1a5819d0656106c0db895486c30f641b045258696614c0ce832b0836070c4f3894d014b58644ea834b30a60674195841b037a070cb0c8549139a2a841a59853033a0cac20e8735083606dc07596190a4a029455e8b8507b203e41c186d323821f8c43683130d222ac2052caa10a4a0d2cc29819d0656107439a841b036e070c19980eb2c320bec3498aa30bda1c8c1c18f81045608cc8328e0325b600fc18986770d5643e43ad80a48e4758641a596d9170515662ac83df0e452ac61c18e5c95472ac456f83d901f20e0c3698b6d1cb92a86ad19853033a0d2c195841b037a070cb0c8a6dadae24ea535ca6b14da2a8a535caa114d2179c5354aa18bd617b455040b580a602d2b6bd6d7126d03ce03280f2aa5f250c4a28737128148ee56785ed16b106760ce98532c3248ec21081c3037a24dc42b952eadaf13c44a041f38e861ce455641eb83d607cc12d523b85f6613419784093081400601382629fa3143c2a2419d869661440ce4fcd9f9a3e64098812b1fa13f367cc904502463ffa595cfcd165640cc0918fee9f9b42bc7f4812520512cae098812b1f99029608f96d72b5e49542308bf1230e02940f7802d08d211bc2bc419d823e61341f2985901d6067408a8119004e48ea0cec11f2dae56bc8c380410339148e08f8b2b0a45277e3609000929b13c44fb446188c211942bc4557b092155c4ac85551299155e2ab855913bd61361a5984cb0b30d2c1f1984db09a5be2c2bc3e5031508761f1821d2df12fc61a58bf0b0ab0d2cc284aaf8e7a2aba54eca9b153a1cdc54f5853869603c41a583130d5631c4ad75851838603bac27c1d1040d61363388312afd704cc0938cc0a30f461cbf58e46b0971dac42b584993d227642ad894eb08f09ec92350b3b08e42cc7cc58478de21bbc86158458d6e0f9cb7c4bf38e7a1d0c5f95841869603bac04c0a91f315fae8c38e3f02563932b38c4672809584e39b8b1292cb27142f6896497e30c4c33b80c6954f2b1c2f68b5294db2a9c2f48a6c97df2fc45f7873917bd03ae07595aeaa43149c29288e2a44f04c413a86f5244d2cae2938525139903ae1a583e11656106c0e9827b01d54c5e13c86f5262d52b638f8beaa85b135c44c53e580ba54829d9c4e511314a2e291893b0a4224da291c94313aa148c4f34b2b86960c4c33882fb07c2070c0db81bd165609ec945825103fa07ccb7c867503a603c496d8223088a4ea633185dc96570f841a583130ce619c4a5186ab03a60bec59580292fd603c2858d0b104de09c47514b2b836e06f41a5831307c219c4b7c86732946045c59580f0a5ff4bfc136827921554bfe74d826f1d9503ae1a5831301d61aacb0952cfac8a4ea48df5295a95e113a90fd21f29a549be1ab8244a48700c494a465982ba161428093568ca311cc2be86510cb20fc42ce872ca30360244134cc38b1a1bb466150fb8dda490a49fc15d259d24e688993e49263199c7cc48658b2e14240bb95492b822194a4f94008db3142436c477d8a1e609a37dc039025e50b234ac0352766483a2d7d477025e49ba221c03d01410e4e0ae9298862307cc188430592820c1449e85ed125a179c49a893f07266114257893b09d624e422196708727250449b953109ea110c87d890d0d1254ca182c94123026104c2389350d5216bc49f85eb125a4bfc0fb892f03b624c434a91670c1e189c4a18393060a1df443686fb0a3a132a2d7c5af295961064a09841125a17ac49f85af30921aa42e758499282611e49a893709e2610ac20c941126a6104c22c90d09ee610ac20c07f084a19a41235181a3025804c20518183f224b44a085eb126a24fc2d79181295b52b449c84eb308712bc49d5181910654c4221918101aa088467a58418d5624b44a085eb127e16bc2e7419d850a0672c1fc6df0e5560f6263858d298d53f626294fcb077135c2c384f8b03f170cc0f5839842a0b32a0ac039282a5c3ac1bc72707de15e2a3dc46728f53f3e7f58fcf016d60d6301825eb06700cc03358318dce4d62ba6d74d20b608cc6f4574d845608bc6fb56c3a4024d9489b5587890a5d32897c5890a0e056c2429587225e20ac00596c2b05f10b42294b998a0a023cbc94b098ce62c225bacb7506e22e62c16c56b28255b2e34486830a35208626388210a61489e89b96cb0ff6117491356cb80765b2ac15c6890cea1322c13c42d304d60a6c1290170b8240dac13c49108e960962de85bf201d111e8ec802d088e036c271563d8cd61b3aa24c03528911bf637e86210e1258f2a7ec11f10b145d6249859f02ee060c05d917529fa138290bc16d242d20de090883687430e84ab94837906e1e2ca9b532f80624cbac11c289029d5ec62c497b0b0431a948b5581f84ee38b23dec6030f796076013811cafdf4dfc3c187f72cad53f63428511302a15e28bac5750aee144cc0a4b6da9fa4702188c34906212da63b48a82872f0bec1a4833687230f648ba437f86fe0de41c98391150d0dfe1bf8a7b072e2db21bfc38106fe2a021c2c39307022da21b9c373071a0e145b657c589025f12bc0d78110115eb6119822b1bc5550639f9540ae130df4bd6569988525c22b39c1b52d3132e614596728def32d465c43d387a61bdaa53c59b294d5db61a997ee992704b46494291a2c2) (ReplayFast.packedGroup 6 0x353c4d185c30f2615ec9e5861695130aa424785f90c82212c3c691c5134630d4a0d8c3c929b03e433641f586360c9c12282fd262a07d20fbcb61164e2d8c31485e716bd07d607c831b064e092c1228325059a07dc03b81f483ef0c6c1938245129a07dc0cc494d81f2089418d832704961a04acb894d1a4e345c69197a51a312536558894d15125c3cbd2884718de1f3ca944ab1864e0c9418d832925d6353c2de89c0954711ecadc4aa18552123cade41f585fe0bf4180819903ea098a4a6cc6d129a3502544cc75129a357a536c03f2d0d2996026980494c733ec1148c1086eb0bf417d8a6306ea2a22531c2fd05f6298c1b88a64929b013424482a92b791dae17e82fb15aa0df456e45e195de2c6458f876b0bce2c8a22cc2fd05f62b9417e82fb06ee0e2456940f988b253442f084590d1619e4193831b05fe0bf407c894d0cca198c691824b0d9208cc53685cb242a193c4d040f9ac8e03e2536c2fb244503e62f084590cc603e24f5c3fb0802336207cc47b06360c9c125868b0cf203e44f595b90b9633dcbed8a558b7e25b24f5cf8f0d0e19e4192831b05fa0bec20e87131a2a1bbc0e197ba81f30c6c33c86c908f60c9c1258687064a0bec4f595b9083a1c4c07c823312e2257c4b1897307121d147ce49eb8d1619e44a585cb149225b24aac94b134103e661280f918211786345867906361784332865f0cc6348c3648f8f0b92345c2de975a911729244f5898513da0bac2f589a09083222cade804323c91786345832708b25ed42f086790cbe198cac685c92c420a24167831b064e091433c86c90d0e0c9420e8713134208ac4aa80f919f511663328c8b0cbe198c22c8ca7108208943558a55045630d252ac22b134b216c67e49a3aac62e0401c8cfc92ab08ac6884841994e21044aa87932ac600e464b495585fe0bf43e697b305ad210618d86790d921a2c62986c10b9230f42de89ec8d5700fcb3744598cc6197c33297cb10821164626894d18ea5f248a34459934a11645fe8c252dea45243558c0b18220a0c4aa445985fe0bf422c89a31851116602282ff05fa08ccbd995bd05ae1164a3187c893bf373416b49d58b7a304a4d3c5bd18d926962de8c9693475ecc8a348418cca197c6918c371082483c3c787f92282345a4d0c97112de179c4b6499dae821b043748bee92af2c5c5858b1b0e7a1c824aad7cb0331253632f8c1e929708cc1158c0a90cf12bc52a48418cca303a355c6ef07f6210430e41c3933a0dc44d340f987f65eea075cb950e8a2f7a052c9e513ce1cdc4f4409daada615404e80a5076e0e8c1dc834b308206dc203841322f2580410080f9038601d407541c38a921aac266842f097633d207cc4cb014a02740e198553082104c1a5917903e20804b008407036e0edc1d183b9033a03ac07c8a6c81d70bec042961b00ae4b6c08a984501d503e603a894d1296225c4e989cd134203e401684eb13be219c4e5494d929a2794afa89a3129e139c07c89d910ce277a4a6c4e509e222944ee802d2fce219e25f925521ed02d6a0880b508451f8e63f812119011f7e39b89748e470f8c173842287070e0c75746d387ce1cba348c0d11c91149667c85251c99027604e956c82333a843768e9c813b02941da809d1d261ab408c834b05f603ec07784071b8a443a07dc03f01f5149672081251c7d03467d0812f1ec10276c2a809c816b0f941f180b4813b070c05283b50a4a02941db83b9033a070c04e80a5077226fc4e380d10c261c8c4f640d1823203447db41c38d4202941a581c2813b02941a5809d0d42070e34886c8813b027405283b5095e149204ed56d03866154369811901a202941da83b700fe01ec04e87df214e3a6413b91f320b51f7e1a580a5082203ba391c4f1139d1b4e05283b7077206720e1c34b01e20294c208407036e070c36983b5076e0e8c1dc807f00f61c8c679984f022a611407596f88e4702941da98412afe070c08c80d1076e0ee4292819d0a4f2fe429346d3814a0d2c348c41301dd149e762826b1d1114964c1898909e225fa291c46f005907ae287850b018d0466c2a80a5076e0ee42a48e93076e0ee41d181190a96119c5d9411988e62eca07dc237309d03aeb7280ea81a30bec1a580a507720e8c1db83b501a2611407d80ef2d3a070c0db8407221e104c08c81eb01d503ee0689845014a0ee41da969d076e0e8c9ef81c3036e101c209811903d65be4075c6b50d76155c6628d6f01f603aa068c0a5076a03441d182e730690ae619982b887075e7c81941d19b0e08bc740419d8a464a2a068d56d033a02941da80d11d26074401f820681a3197c068432b8d823d62109cfbb0252395207dc0fb042603e449d87431285084e4d38743134503ee4a7874312ad03ae4a089a501f22552068c0a507720ed41a5832b076e03acc2580ef01f60cac2309695036e104c10984790c5e12c4239860108a252642bc838301a254c42918f35214a434442790e488c3118c238862e8427017405b41ebad2a11846728578833b02941da821504260e8c12d40eb83861dbc21140a581d60674052821503d656ba052d19901490e0e2a880d10aad0d8627888a4814b0d2c9e380a506c203ac4d2834b30a60674195841b038603ac27889a286c302941a59853033a0cac20d81c31542107439a81b70a4a149c34b83830da6)) (q (ReplayFast.packedGroup 6 0xc94194832706364bac340868b0cf25da42e597731a1d148e07c809b03ea504433482eb2b1a313c20c8d4e83ef07d404d831b0cf20c94194832701f219a4975868b095e07dc175823d0b96343c2df8b3c83ef03e404d86690cd612bc0fa831b0cf21b24340868b15ee1aac2e541f581f2026c335831b0cf21b2433486810d1607d425781f70b922bda0fbc09b05fe0bf40fb41f581f2308404d82ff05fa07d40fbc2e505d6096a0fac0f901360c941948327063619a497581f5045e343ca788c4f0152353a0fac0f9013619ac6bc831b0cf21b2419286870e5a19a40fa82ed158e2b3c39e8acc83eb35e419286870e5a19e457688130e2609f456387491599026e04d80f90d0207d4acb97e3095e2214a50409b8636026c33386790d9203e43408c8b064e0bf40fb9315299e09143148af712aa19e43468329095e01ec5cf41f786360c9404d86670a46108c33c86c90d0e03e43968c8b03ea1a2c0fb80532fa2173c8f294cf2f7a227c31688d11aa6170468841f78636026c33386790d9203e43408c8b064e092c0fb894b11262682291c09b063619e433386c903ea0c9c17e85230bc2092c98a868b0cf20c9c2e78aa48bc3125c23c84b1064e0c6c98197d1037257a2291c1f501360c6c33c86670d9211e4345832705fe1a3418084af0bc2114c981805329865f4412285cf29a2533cbde862d099a234c8f285230102227c2a281b3230e22fc2f688ba91a719e434684cd065201ec59c4893afa6026a0fbc1f72d0d221618d83270136092c33c86670d920c9434380f90e5a322c17e82a329a24c54a6797bd129618b420e881318a6451c612481395da4aac39d87450e8e2fa22f0c66722e9174601897068137329c04d81f501f225342e885e12b86224c0178cdf1fba33ba2f0c09b129a174407c85e119de338cbd28cde8bc3026c4a685d1110a03e42d48cad191607d4409923727760a8c2f0880911a641e46a048d3af4a4f146a34813892e0c9c18d824b06521a34270867906361b344098c15046625a44b584eb12e1204e2fc808b1a6e175c24389d50c2e20fc40088132d824f1431e84ff18361c748fa488581f207d46278c31112622146204893892e0ca402f954d2129174607c86810ba2313c2fc88851882565c5fe915f18792216bd28c3c8ba303e464585d11126322c07c868103ea125c33c831b065217e446995c300be113c0179107016e425436685712ac647c415187930dd21f3444248d38bf203e43408c8b03ea553cb1f8d412c7e34dc2eb88a11826341c4d24893ac7e353a442d23f0ee11786429857b2e1e0b046a045d1991607d407c857f0b3a1dbc2d184af2ace17443c9878b0f2215ec40091390bc204bc98c888527b6353a442c5f9110a3e5caa7897d05063422442c08b112650322f0cd691aca4f146ab45d1abb653a45c08097023e324cba582832f863412267c5852cf10dd6193832506360ca417e8301023a15e46178c4902b61c7c2c58ac2813707d464588d308f61a2c33c8327063648e4121809b0512028c2e88149190a0dd4b1b8c1e86eb19e434684cf06ea58dc60943758b862fdc5a2409b83ea234c91c82ff05fa026c13085f719160c9c18d8243194e1a2c33c85d106ea302c8af8cfc86eb301456485c3192d026e91c809b194e03e464581f511a632b42fc837519f65a2469643758d1619e42e883270636090c4a5832506360bf417d837514ce10743b286811492178453f839515ad026e0fa8c8b063648e423d84970d0e0c9434683290136570c442802512be02ec1298475132e106c20e92410b5205143ad851b09c215da4cbc9a3064e07d464588d30636090c4cb97bb14c6258a4cbc9a3064e07d464588d30636090c4cb894b08b1268e34386790a761c624cbc0f903ea234c69e8c1113463e624afc0f903ea322c91c83270136570c469831b048659cc34586790b96252c4cb896312960bf417d896d12c2257c4ea83711a7a268e697948f19f5265e60f8d711abe5e44685488581360c9c469831b048647944a5888491a711ec345867900a6110c01e91e5050a174444f88d31492342a469ca490b823e92468c9eb119e234439b88d290832fcc5f7451f8d822fba162c8012b5107d60fa8c8a83ef18a428f41f5864e0c9407c82cd0d0e19e418d83291512265c4d381f5058a4bac333872d0d9207dc6bc42c583ea03e454482c52b2e265c1938325059a213c5f08d5e83eb03e40fa8a89058a565c4cb89a7064e0c94166860f195a123c4d1803d13fe2104b3797c093ff175c4c949a38c1e1a2c33c89ff2e1e17246a08a6d0bae268a4ffc83f108e204cc0287950582000404a8c40934f0aa4656499795120b14acb8327064a03e41668c7718de2f8463a97a518d9263ea7c93e0858b0c9c19280f9059a0b144c78be118e9263e1628327064a03e4166831b0652263c119804515422f84975498f858a2a24193832501f20b3434386790636308460f82a90cce1cb43648c2503ef07dc257898f132a1cf44cb42c581f20b144d389ff184227545fe8ab18bf2185c41f884722221e548968001012927fe119804528922a846a749a798ee30044d38c29241e442c9f042c583ea27fc07c894b15622acc2df8d0f058a2a82559c60f0cf21a2c2e5894b12d92ac663b8c010bf2457c6364a8981f21a024d1c0f905fe0bf45448c4f1a1e) (q (ReplayFast.packedGroup 6 0x112a346c28d2c591a2e2809339071e14a2343c0452b9918e637a974081df545407745ed8d8217969d287fc8bc344a499d45cba71a0ad4011910688b3147467c885c880700e40948505298d0f6e37a936a873708bc80b437584d23d6a19ec08d2a350ca6bfa9566864b06dcb12431b87de4d0a18ac3ef2b050bfe350834d0629036e06d950485fb0ecca2842fb829255a2148c5872f2d07de263981e83eb170c4e741dd8dea20820c3c2fd06021454aa140f993e65dec4ed40eb8d82038c492409b81360994a6780f901d6026c132868b0cf20c9c18d81871a4609dc67b81f7049600fc2e48cd6830f03e4075809b04ca0c9c18d82ff05fa09c413481f51a1503e6075809b04ca0c9c18d82ff05fa03e40c381dd186a07d60cc826103ee11c4683824a83bb026c0758265064e0c6cac6824b03ee32120c3d7bf013503e604d8265299e329c075809b04d6322a075c09b04ca1a2c3438679064a0c6c17f832905fa0bec33286690cd61a0439686c903ba061c0ed85cb03ea31346278c5301f203ac12d826118620b9417382b508da11cc57b83c9095e1c44be3837483eb026c33481870cf21a2c0ed85cb063619ac36483250d0e1994396868104ca0bfc17e82771aea096c17282e715ee12bc3f289a113ea17a44f841878cd2026c13282ff05fa061c1488d0a830f19ac33486870cf207d4388809b04ca19a433581f5111603ac18d86790d920c9434386650e5a0bfc19482fd05f65ebc12d82e505ce0ad40fb83c718ca061c6888ccf196e15040ac87e512b107d6334809b04ca0bfc17e81f50523204c0fbc68b0cf20bec2e4820483eb077404d826505fe0bf417d80f907920b9c12d41dd863619e433586c90cca1a04334809b04ca1a2c193868d06525634a7882492212172c00c81f5149207746878d11181633f457b91412f1612943fe8cff0af65e24ba89095099a56b468241dd81360994a7881f5149219a433c868b0b960c9c18d958d049219ac36483250d0e1994396868105f62bdc25781f7045e07746128b7916e61cf45bb41f7813607d413a826529e2292433486790d16172c193831b2b1a092433586c9064a1a1c332872d0d020b3c17e82fb162e2b8456b8b1516362c2c19e895706be0f6c31c873d0fc22b443f682e708062baa0fac6690cf21a2ca7885cb01360994193831b2b1a092433586c9064a1a1c332872d0d02307c2f68d751f4a08bc57b85c1162e12bc58d873d161503e607c827704f233ea07ccc3504ea30ea075c4110735026e0fb80eb013603e434586870cf20c9418d86690cd61a046ba872d0d9207d442094a105ca0b842e484590d56179cbae41f581360c6c33c866b0d920c9434380f90e5a0a440fb86691f3235d434080eb282217840fa868b0bae116417682eb051e172c6858af7045e12bc5768b210e7e2c7222ccb3f16ba2d6c257873d16a10a4604d81f701d650442f081f5064e0c9418d832906de224c22c8841052219a4626839910061e34901885119d511661b7809b03ee03aca0885e103ea03e434583270636224c2f288410cd2222c1248d0b045e175c22c8acb163e0bb43b5489386de03ac04d82fd05f6528417382e1165e222e34386790cd219ac389484183ee026c3348d5e87371a1c33c82fd05f60f241e381470e2107de04d80eb03ee0b84a508c9d013607dc17080eb220e010c18d86790cd61b2417582ed01f21a040fa85f90c1e504434584870bae0e6c2e58af7095e4c3440488530c7a175c42085bf291e2fb43608c24908334443608ba08737026c13d81f78c1e1a2c33c85c9063619e404d866b0d9203ac24b80f90d02504419382fb0736092435581f72ee63442355cb57159a17a45ad41f7813603aca0883270636125c17d839b04920c9434380f90cd61cb491d809b01d65044193831b092e0bec1cd82490cf219ac36480f90d021cf40fb8af7095e2a9a0fbc31b0cf21b24bae40eb83ea026c07c868b0d0e19e4192831b03ee19a433586810e5a1b24acb80eb2ed256342e586ab111629245aa8b5916ae18e439f8b2905ce2cda291c4191f4903ae04d866901d609fc35540eb813619e433586690d0e03ac13e871281d7026c29181f70cd219e434585cb149207d433580f90d02565c44582eb05da0c6c36483250d0e1cb419380eb095e2a92075cb9d108203aa445cd632f4a354a442ca43241d204e172825a8a4709ec04d41f7813619a40fb85230d573e9420c8c4c8a4707dc0fa85f90a46026c33582ff05fa1aac8af8c3d18da354c018920f091e01143c591f122221bbc0568d2d05460a3c12d46ab813619a40fb8c1308322ff2291c09b0cd207dc2918fa50bc2342c63a85651899148e04d831b01f21a0433c866b0d9219a434585cb111507de04d80f90d161a1c33c8327064a0c6c34081f7182619a433594f10b92352c39686c91aa6092467e977315ee08bc1768295095e1c4c40941f781361a2c33c852303b6173c33483270636148c0ed8249007619e40fb86c9064a1a1c07c872d0d0207d404d85c115ee5d747ee84af05da0a542f08d750e2608bc4094523813619a429185eda9e2342a2f0c669183d148e0fa809b0bf2457ca788c0a83ef19ac04d41f5813603e43438679064a0c6c334866b0e5a1b246bc81f503ee148c2f0827b064a0ca4193831b25d61a2c33c85cb1a1e16fc4ce8d4e8bc3) (ReplayFast.packedGroup 6 0xb5c8ef90ff0bd2228247ec0fd1db246cc829865f15be4142149cf9d04ca236407e842d1d82410485f812d007202643c787f905263e3c210928e852710b446c8ec1217e23b420c9363052641fa476c02508d2252a46cc8d911da03f4231801f0142027caef889091db03f446c88fd11da3e7247ec463003e269a476cf8f07f23db2356c6ad062d239e07e8f6c91b3007c88f48ad84661a1a238c5d7114103f647380fd08e260bc46c84e509e6235cafb88ac91d710b47d9447181fa10b4238845311a9239e2d2859f11ce11c421688ed11d6435a476c42f085a1374475942d21cd23ae263889691cf10bc21684dd217e50b486548b7828653aa45acc271c4e26946f84471898a10bc45a8e5509962de408f813b028e13343398fa908e200ac01c84350ffe1e54b6f8098916b007c90884ca81fb22d42d284cb085e10b445a859f09ba169407e801f1f5222dca758ec11d9e2a14b6e48b79f5210bc21688b50b3e137407e801f004a2d540df88e1010222bc8a984ef11cd22d607e8b8111ca22d475b88ed116d22d645a88ea91db4b5426548eb91ca2e0445bc8e3116e239a472c01f004a578245bc42f085a13dc27588af2a66238245ac4cb170203f4218842f085a4b5476088e50d3e22d432f8ed50bba175c479890109ee13ac45b953311d922d6218842f085a3b4c8b385bd11e223f427b84eb116a54cc47548e598aa026c2378463086211a42a286fd1da616f44728b838d4617225c0c0fd1f522d5654292d51ca903f67d480fd0996225c542c4c71f750d86263840284270d84afa40fd81fa047c00f842f004a11a42d2814704263ea454280b728de05c40d9808122a62ce2542c039085a4a3459f80990f161e3c40087f926023bb47d9802b003e0094014952b09ca57d2109c0fd085e13343398543028e04ec2d2847100563ea4b6f846f08c65c6a07ec0fd16f22a1207ec88301fa3e74048802904263d64b2c8b791f523eec5aa84c7095e23525aacfa91f763f0401c84c72a4216045aa4b7988de10bc26584cd0d4a3c52542c46f08c657ea07ec8832e9200a4237812706de3d6408d80fd08c63c542d286dd0a8e1314352924b0e2635543348a851f1d2dde11797ee83df07bc0fe802c95170c848de4a8795160dc61b88389150d2ace33b9770856f0adc5594b738c060d94145981d04c12db609c816d19712d8e1b2828b29792d869f4925e96bf1624ac3430186020314aba4b5d808a2f225adc5010b06557a58fc12f1901203658f880d025a04c47264b558a02557a59fcf9d04da3e3a59ed00102352cdeb178f4710152ca61388aa105520004b814b27ae8e4cca556c35515591d4636b869b0ea21c4a590c1d30506575a58fcc911c812c7634e85c8962b45b427984f7168d2bb6354936095d708fc01f808724a20d2c101480d901a5ccc56e8ea6901b3244738405580aa5a321cec7e70739132628a84a12ff912e6aa5880c87cb12e426443e387ca0f8c05d486bae12583c43547d18c96528203cc3552a2a01e407842fd82120fac17e431187860c42174c34f05d21072183c86b0fa20c1a20dc347076a106a572c69d2ed92b7e33185bd20752aa6284854a9063606ca4c4201a7ea02f20f8c37b06fa2aa203ace93106207c410084bb2a2a33d403a956c90e321c46994add8262391a56ac2952b192b4e01b827301292b46a109282959b1644a5a4acba18616fc8364a6f86fa29ba561c46b08ca12c255ec505025609d48f4852c9567182490a908f22025872558c4c72abd2ab610a8314954f170411586c10bcb179421c49ef8b7a27ba54fc0392ac52a6e3b595748b4f169cb034a898e661dc2008d4df002248da53fc5d717b10b7e16f93c494db08acb274a638b82218a524c6c1307508862f1917d0442441a521c5d72b9e0e624ffc283243527d638787070cd927ce374943093e34bd496149eb8096276e8df84850bae5e724eacbe917d61d145cd49a7851202824d2c9a1053611824d1c6a50991268637f870b2495267628086ed27a5265e0eb82bf2c59257e11480330d0d256636d92188adb15b4a304957827232e24aac3af2d3d254e2849614929b00644a5c2e10171234e37691e921f5234664a8bd2917f17e4aa748bb84e22ac244fc26b1f0121467c0826b045256fa420c603090211d21bac27106ea3da23b5c60d06ce2eca1bac265299e180c3b5826d04d211e41ba900f22de4c542e385c505460d748148ce109fa0d9c7a2957524961f8c81a884108d64acc26084bd2066214477f9387207245344498dd900625c1c65990309127014c977485182524ef40af87990f4a4c72420d0351e8a609c23a9031092e125477f8189207245340af85d712a51f8e249851108e90dd623c8265299e180c3b5826d06ea4c542e387e309fa0dac66d95752496145c23a9827092e12548158efd109e40ba3f1cf5f0b724f6498a85c50b8e0d9c08f8479299e33e43f1870f2566492c8ed84a70a95204e25789e48ed70dd4132826d0ed63d7c3018091059e45bc0e993152aee33e40a68813040a082c01f88410752527c8aa88509117222c55687411535222e39f8749153d21464998941128a1cfc1824841842a0f441a7824a902709941368f5f2aee4c54301949d08f218ba189c6a706251dae3018f071ebd1aae11995be8d431b540c545db808a5122225c0630bb6)))) (q (q (ReplayFast.packedGroup 6 0x4aa493148df807629b217cc13d05f1235e144930a8d1b0b1c464868c91ab1424a3c48c387f60b7245cc0351ec122ce01880351ce522c628284b8915f04cc96642f98a0a3d1217bc2f705f21dca0cdc15f091a04a49f1419786ea54420cac195033e066c0cb8a0491531aa494448a78dea2af2452d2f5226d22867c384c71f0514fe39d873f13ed14f629f853d07a1227e0f38f72913b189c212472f803e4abcc0d872e913310a428092ec912f08ac6d84895845637ba448c58726ad220ea5f970c9103007c23b84930b2e11d4934920b115521ae4358121238521ae8e88f448ed35e9482b422d845a0c623b3c04b0a02519a3b0cb51169e17a456346d78062472a347c5b520ae174e13790628b6b09d444f456b844a2ca2183c3070df1118e19092708863048c7ab43c19eaa3e640958fb6842704f48ee40fd855200e49d8402ba882456c69c401f912a12bc00f80fd07821d74480401f803e084c448802b1139084e1e0869b042510be1e291928427084c44e442d84de3da2109c01f11220f043a088eb115100ae3a488a4803f0f043b283c10136007c3528883085a22a2014c76511bd007e00f8896804b0d4418a401f8056007c012802904262204afa83c10dae1adc218842f01361a3c34d886a842722a4109842d885a220444e442d81fa0f0439e91a11149084e1e0802b003e009401487670ec2084a1e0c56b0782007c01285b5010257dc21685d30ed2118c44c93b3118617a447848998782007c01285b50102174caf788968ba7174c452442d8ad62284218842d2751174e2e983c10b6a00ac014801f004a57d404095f709d622622e9c3c1003e00942da84af010916d6c17889488df00e4a0544638d3a007c01285b501010f06453842d085e0f0423184af0b46167426e83c10ed2229446b84e709962352234c3210662092a231c3c108c611bc481846888df11bc2e988b31162242c45748b39166242c27688e2916723a427988e088df11bc47a88e909ee23ba237c8b3117213ac458446988de10bc234842d09ba23fe27080d90af1118e231846911fe12c247ac4ef09da23d2485c4e909ca22ca483c3e92629240e3ab89018056007c012802910d657d247fc07f305d23ee75186f51d5d23ce23994848023004493e4371870e0dc2473c60316c5169e0a385a691b304bc56e47e3885e1f8a2ccc59912a500465d78010870b0e341c248cf807210da2acc7390ab1233623f9800864b0d4419240cb81962fc2465c49729891d5623b92b68adb12f42b6444b8936112a1f3c3e70ea90f0637483c09193007489148c5afae2cd2455c4672851223e092927e8e4b1664392418d84f60632446c4292d7d1d16135930883cb00ec0f2456b914e0f0607e83c1110200ac00f8025005222943a195f487834c141e087450ad60f04464474581fa0f04467456b919a453c455869f09e6232a1f0c3e1068e0e8c20e44618ad6062a20fc34707c20e8c20f43c181fa0f0439d88a6878303f41fa84610782118407e84af111d1186230874512162234481915311fe17a446247458e8a03f43a3888111b2454c47988f108c3239c23048f3918622342f488f288c3481423048e78c52239a3a2c0fd0e8a229247ccf911e9a049c72448eb8d6e1b5c04d924a8dbb1a9c36e83ad0e25239e2188b1c919f233c3a188cd119312bc46448e58d4a13321dcc3b92279237e176842081ff03fcc09488d886210b444648dba34e392246cc8d912161d0447c48d98e8e1cec47d488f911e241c3a488f887870f0c65f48bd87e645ca45ac8b52126100481448b587f60ff480e488f8e8a1d1c47a488d8c9a1772444c31f22b1220e35b86d7249511c65398ea31d2a099c7424461886200ac00f94b30d3a173a1e0c8c911b61d1446f430d999214b2149c1291fd103f67d4830d11b203f476982930cd23e3a149c3c111b203f46cb8035061a3b4c47597070cbe3b5207ec3c1061a23ac07e846f08c611c47c7829308c2389c82892bb11021e0cb8f878d29c643aa149c293167e2222230c3c1275e026c18688eb052610bc4418461116a26842e8865f1af5220e9d780390b7210dc3ff8789250e309c54d8df088e310b418688eb0cca19a4946822108e243d2186cfa9110602a4186488391b23adc2de88d91d6e0f046cb8035086e1ffc3c488d91d6e23ac1e08d97006a03f488c8e7e861b23ac1e088d901fa223475b8e7f1b2e00d418685b92c7610da186c8d9111a23ac7c783c11b2e3adc8938e9118aa314c149802b003e082c441826f1f3a0c343b5924a911b3e3c1388883852622221e0c3c1110312bc44a43c187822394435c42f085a229427b84eb110254cc44c4697965a3b3a1e0c02b003e009401495f48527236472a829308de118c01483c10d2e131454a8697150a3ea234bd4f31f510f067ac82651f5254443c787f92c4e239c0908fa9052622f41b78883112e0f141e083bb075e229c4468891111e1a5c19c886a917b236407e851d029a2a1445e48fda352494a476c03123a50a4e47e8f8f11da0a4c1328431085a19942ee88a11202175c86749018cca19a446c928d1da65e9476a48fd9f3a236407e82cf084223f49478e7e91fb03f416784211f3a23f4947903a91fb03f4167842105263e7413280392a221e4c3c5878f0f9a44443fc843711220fe447e82650862009421691070546) (q (ReplayFast.packedGroup 6 0x2f6ea9e878b17b5351ea928fda9a834ebc83d4d3d891a141c0918241289d34e62fc802a9a6f1214bc74d3389966062697c4c7284934b6263936724011ea609296b90f520a02693c799000e1f6a34cc4c72882208c63f44bf897a12fc08d43078d320c1a691c31f0599346611585bf2cd9345ea098fce9a2b04ccabc88ae99df19dcb68481f82ba207a641d491278931fe28085810dea14a231cd5e32cf116d62da8638982b16fc8374bf58bf20aa424788bb165217a43204be784e25c8a5ddcb2911760894b9f4b7196e2394a5cbc5051ea52e3e993918d2a6d2e1e01c955296ff60fc39586e108e92df613692a72a212c8e3788b2296eb4df4b06983495a72b4c89d8c14962b1c7c8344aab962a2aaa5b8cfb902523d5a5b7c90730712bce5798faa8597128c16548f188d623c25b5cceb19dd174e16785d2910314244404a43890e290a435c09110d523ae8a5897091531aec454432788e623aa15cc32705712a6e3068a9a80530ef401441d58b8a075237ec09b0df925564aa929e8ca31cd485942b986620ae2236c46d0ca12cbeaa691748323035c0c84af395e6392a591c13326d52c3e5dd8b8f0e7e2722575c03f010a2bac96d42379d2e31fc84f409d807e0cc418f82372afa02749954ae39312262c39b898c95b30d1c1024a6f94de271a557d6030a892aaea9d8a2c93f327e4794903502b23fc24fcccdf1dfe056c77940e781ce0274abe910e92e3215c8a982048fcb00d401c8d7e87a70f4c4b84749a5461f949cb874913f1267e8a5853e871b035cae9438187020e344cf4a87803651c20e2c41d03892a0601f823f0696020253ec93312821cfc4a24a7b89ea25fa1e9c3d312e52586bf3802c86ef2a1c53d8a8106ee29f21e9c96107a6258a29fd6610a7e5fb44da47df92e61f7c4b84a9da556584c5874a7787e61cba538c039190507ce54e81f3155e2aaa4b2c965138126660e1899894df271439b89c893ab2754aa08be70e762e5a4cdc6bb17e926667ce83898fca59821c2c38516ea2e1a1c2c38507120df45be438596d60ddc5b7437f96462b8c1be8ad88387266c0e18377071226621bcc37f14ee29bc538437386e62cbc1c28b7106f22dfa1b9c3f506e62cba0f1c4c703c52c460988dae95d32c445744d1387e6525a688d45525ea4cc2588cb110e762c4a687c78f23924dfa685d545012d34267e995251e11341e82e826d1f2d34161348cff84560a2c4ad4cfd82521e8e28287a28d431a8405b44cf8f2244e43da878b102204bc0ae848d099e231a120c7b10f5e1e94888824099f705640ae8fd899ef002c9f14cf587f2344a267d409099d33ce11592f699df3dbc1368f70980b0a8c6024ceb84e609a47c04ce58b8211ba54dc28b1535251e210894699bf05748ca4849809a337a06dc0db09c505e60bc884899c710042c881ac91cf04e44734cdfae524e0a474c15f11d1336e0ab8cd9890a135c2c096788d17160434546558caa23ac23a4ccfad26333a66bc331063e015c0638218999f5b2c28d86770b9d325664a822b1b093326117905e998b10044b14cbfaf5a3e0256dc38f15b532de26080c69967008408a4cad89965d7c49b4c9d8d82325e40989c4992b08cc0e844438902110a649cdb5026636ea648c27904e23e02645c1291b5932166d9826d1b69320611e91ee98ff04cc7c04c77aaee42ba63ac12f1f7131be30484fd1ea931b60998f9098cb142caba4c5383a6035a624d57518830a6c7834c379c7e057c727418d84f606325f9cb9b0c5e0fa438482cd30720c7cb2f40fb850e45c498a80fb27a91b0e00d952c8bff18045f941d58bfe075235fc4bd09b9083636186bf041930d6301828b288930c64278e44985f143423a4c2984ee3e92612d4ef02ae15da610d7351f01306e5c08e9a982b04cca8e4b5196a2073244ac2331129304e062811c8ba716d42e94c1192b247325bbc03516ed225e1198896981f48c46cf4c0b9bca16fc7054c0586ba60d2600c31d061d25561d9895497fb0a3430188c925c12fe609b921297ef09ac1338f9897c316f45f04bf38a2611d25f8c42107fa26a25f6c4a12f352fae30484fc97c3131c2194bd9a3e658649354baf82624b225d0cdad2fe236d25cfc4a313492e562878b94973b143c4814b9b8c060a2c7834b958282239a5c2c50f13492e0628489a496f311fc5b1c609129516de2db92b287fb2b447c783fd1f012d5628484a108e92d461a3830e967f035408e4b359faa45ec8314adfa83a3e2a56ec5792d2215ca3e3d1b305521f1a566c13115992b461fc92be957b023ca2e4a9b86ce09820f7c6db0a35007e00f81ee80ab007c02a4075803e01d254ac01f15a120c600f883080f3007c03c4959803e256206bc01f01ad0c6e00f831a950b007cb9c40db803e036a077c01f01dd210600f8840888f007c2234a73803e5f12536c01f1a0d281600f940e934b007c91249a1803e44aa4a9c01f23c91b6e00f86da9297007ca4a4219803e0862485c01f2841240e00f91da8c93007c32441ed803e07b223ac01f08e907a600f81e8805b007c016490182523d1247ac3630586097a478c56f0e5d06360c682ee91df142c28695752d391f0605d805b07e6062a22dc5c104e611ba0f1d4cd0865005600a845b0f82078a475d83104c123a699f931c91c716fc45348e1803e11fc22184a10a12) (ReplayFast.packedGroup 6 0x15662ac8e2a8f8b161c4df45598cd23944b3291d51c9616f42fc8d19007e123cb3282cf0b4a18c402685d7261a424cbd2884d1006202c3e282650c7a47143d088772f421854a1f855913c547567568eb323aa47463358eb69a3319a4b328d19301a3944247808d1c8600ec91291371fba051c3fa8275100256a47524d19859e3ab475991d523a23ada006caa105ae003468c87c8a447109c2fc9223228148d65bf8be8a44b109c2fc913724471ff43fa857b0f725d4427f9752a433126428484748bcb08ac2e085e4a42b11ec248803d00b211449698448a427473c902c66b0cd23e84a788fb71eee36ec7dd85bd228208bc2f651cf807a56341758444a333114488b86691751147e3348f610cd653c4a6d8f691eb63d7c87a8f6c85db1244b3292112a3e0bb4146851e98231b042e08bee8a3f09940178f831fba3e2a176c5a5028a547c23b94db052e19ac97182ed039a0724b9880f1239e3044a53427d892219ac2d284770a3e300ca408bbd04fa256228fc66b1ca259943f28427091e02342d28477092218c42fc8fdd0b7a10dc3fe87f50af61ee4ba884ff0dd211d478a8545028e2bb45de869f240a0c2cc1f91990a3e3e72902ce4704ea1bbc748430b892211dca4684750c1a09ec2d288f309b613644408a95240a491cc0a82e705ca0acc1589713066e06cc18552058dc60db4b8948bd917a15ca03ac03f22e2074c143890716de0b349228aeb040e0c7c9d5932b00ea5f7a41ec5c1045620f421c52038552292c7284d759d6635d471951efa3de19a47c351efa3de19a47ae91f588fa4b54a8f81450b4a114c561977ca3df19a472251e98a12124c48151e59f0a372c7b151dd807609d47ee4dd79bae3d748edd2d52422547c017804104ca3f746fd844120bd375ea6d94f11b963da4bd2978b04ca56346e982751bad372e96a84531b95424e72885d7090e17e442682c10c7a0a8c38e866b02e60abcbb1818d99020632157c84d0582121c2eb85f90c7a0f749af804d00a20aba426c5bd1099372e92b81450b4a536c3358dca8f0f08bc2df806d0f0e17d20b9c59708ee124c28495c10ae605cc8d784e121262acca0051d5af6e474e71995a90bae1b0440487790bde16e4638980ea3a319ac80e92d51d292d7e5af8f84a39b3f7c85451cb996a310a8e3c3ab16de080a8e1c0a708313cd67c08f351f1d47065f08ec28cab44dc21984c71d110a16aea847f050a074c92486092732195268cc7bb1a313a0e01f81d3057e2c8418d421184220c6227dc4c709f537be6f78e96979f3a0c5e751bd885a09ac806424d88fe09328d4c2a303192a2613a8a88a3331bbc72a5195a63658125fac15917e92d7e7c48b5f1e91063611e818ca30f0564a2c5175ae6a322a8b9c289159145b628a8474a2b30a1c301847d173618bc384965ea2ab0534486513d81c63daa691cd232755347675382671d11126eaea849b08fe18244d281d3050a34741934b7d87f22df272ed53702b2397289dc1211b5944ae1458b9b132e4dea031c6030046018c13093d52c592ff62408bfca2274c548b8890307d24e42100c21504010ade51f82b6a1ff5becc2394a305dd43e6c048d88a1eb1bbc873c2752e8143560948858a19f16f430e48d5857652a2392c60308e9127e23f8145239a529c2cd8509093e482c4ac88d50e4942ce2658ba6a12b233498548d588fe252c302849b028a529c2cd91cd1156256426c88d49a1344446845093828e598a83fc15927d6507a834c2791f2d40aeb578f688e031c041e65001a94a3a2269dd2f32cd6491213ec41104f934560b6932498b30cc4b2e4c3581c63902462d1d923aa137a13ec27d11893096098812b1e8922360718f5c8f4f3e0414586e688bf10a4282808b0bf2117c3d3888d1096200c2eb9467276e18f400584d30e3a3092588c78d0f4a5a0ca3a49578a3a3162473d4a51b091b0e5888db4827304e4208827d06ca30d41e386a70d851b9e1b2860311ce255c130846b0ada008c9fb46c38e22183436146e58dca1b9a61ac1391a752dce13c8d148e17145442046e78dce11d20ecd7bd0516180c61a836504c2009c0eb81d9059a4e54197831d07de2dccb9584650e16585c31749518b7a10944a84fe9a7fa0aa442387cf252d3f6637a8b618b865104b7887fd08ba471a1b5c1310b0a2d82180c1d3262a00fc1b580550602574c9c94b6182ba2d841c9496192c23cc266bc33319ad3d6688781ca9e8f12644854f358dde1bc48534f098de2209e263858d0a6259ec4134f078fee2f82750c26d04e23e62749c4b70a892a262e1974e862f0c5cafe830f068e19cc54446c3a9764e82065c0cb0d85258686995630f26214c4b090d2812b09c46a780949cbb444c94c4e03a2b65b8a6f7d2351f3209c47524dcd88121dc26e2c7632b6135ee2de89ce9a9f353c3c94d7990324fe26bac2a9149535c68a7885722a6452c9f749a393461a9477a45118a2213826b7c9072bd933de6489078880f1034203833697eb04a4a6e800519ed25865fa90d488931124ace896094cb29943fa4d69884e131c2974d6582de358e09c81c889ab16f4237420d807227ba0b1c0372c3d05862ae816302c213541064d5f89de1572636cc6d1f410a4e14990af024e3fba149c1330525355e9b295a89aab00d49f34d5380024b3a6a7c85317e9352e13582711d09))) (q (ReplayFast.packedGroup 6 0xbec133850f1b72124442042679b6a0fe413397372bb9263e4c78db31aaa47a47c4498f88fe37cc07180332f2224fc84b899321351e1e3b48787131d264e3019218931f378482b8d5523d241723b4c247084a1da44c7800d045626fc70589918b8225b24c7c769084a091c4c78b771b65263e6f9909d045e29523b4c7690f0f26fc6d84769a0be37845319056800300f4891803d0c7a11fc318958d2b0a2704132848f00021da4154800d0456213c3c3476980022b7c3c28f8280031da4427907b000241aa3b4d05f0ed2416243dcf6f0f87213c7ba4787a30e3fea31ec6690c7a5edc76d84252a2e536c0c980ed0f0e038c1178a210cd6454c52d86c11dd91e1e6d38c0f23ba36823c2c03b1fb918f6bdb92e329b6064c076848f0c7a109413f911f005e123c3c28dbf01c6248478b85c11fe51e162df898504ea36d407189208c7b064c076863c8e4b10946d880e312423dec2de8f728c7b109413f911f2cfa00bc09f8db101c6248478b81591faa16f47bd438d808a1f0a03bc0771c9902b603b8e37091e07fc74480ad1d320e3423c863d1d8605741c985890f361e74402882f0c06257c9008d8f1d725934c1384d309fe157a31ece371d3211e41548e890456213c75c86032c92398c0ac92990f3e1f3416d84010cce3b221c6ce89001a3b12056c669015908b628a8724815b01dc71b81ff1d8a3a240568d8f008a038c01987870d8219ac76440ad9d123b142df86310cd63b24360898f1d72565c2288a83084a2efa03bc1ff045a38ac03b80ad071a47a431e80e30f0a038c6aa93351d3518f66c38d9107261e7c40c83ed07e7199c6cb43ed8b120fca1c6c669015b38ac03b80ad071a18f41f64785a66a3a5231ec0450f0a44449948e4487db123c6c98d871b1617e431e82a90f32212c32192990e3a055cae0438d871a35fa056c0ad00ee21ec1c6c0450f0a4444b208e4e815b01dc1c6887b008a165c2848491091e18c43c29111257202b40ab8c2d054648842ba84db09b2165c284920b08ee09ec9238a950dc60fb4381823528022abc57692e890f701dc6bf463d8b7a18f23e1d6cf26511e163c08d7f2d0239221c6c38d00ee064c076955d1afd17767698a4b1d810e3603b845285db168c93240779c5600fc31889c100ed0abe228956080ef01dc17682af07190fce20086c10e3e1d321c6c6670f863a5c75d8ec10726162420086c10e3e1e7c40c874c855f47a403bc2ed0c6221ec17680771c96213c5968e9a800317e496b913f0002601441f4077aac2026c318866d0b46124c284920b007e11dc1578e971d7a3ab415485bd03a649a423a85dd0f0a01dcad280d50ae615d41f9838c8f0b25741298991163a1e124aec1d3248a59ac1034785932625742f58994855f213c15795a91d3a1a5e2de88030c7b17e48e287f70c2a10cc3748c5c85db19a43189117047a00fc1768e3b1c6a175c2fc84871c665e944268265058218f4bd082a305de19ac8ab8e3d0b261b0438f8be30b2e38e2176c631222e0bb4335803f1ae208f401f819318e209ec69d92450d0616c439594050dba107c29f86971d810bb611e803f08ee1424249827d84f609f2116c1ff045a064c3c282ed1afa038c7188e2f1afa08a4123963085db35fc7218b7705d91e163348aa11c5e38ec6be80e31afa08bc3c28e32967f364c6c68d8b2d863642550cd7f154200cc9ee87830fee394489b8e48954336147428e8d14c73f2c8a048a5914a5a021eec6e3167d08b611683dd1c6238bc1158aa11c76326cacb8e330baa298a64dc22b1c6a38cc2e08c8323d238e2550d6a71c650036115826b001a000455043dd87ba326a10bc4912c9a565c228959d042d326e7228e430456392cacb85d51c92298e01d8a6298633a5c7438ead2d4e3af243dc4770922114425885a30cd9003611582a904d600323e1cb2d109e47a474d43dd855e213c9398e80855f213c74a422d90f638aa107c5c10076175c24385f9109a0abc160935f10c618f43e183dd041e013c11649c38b2e2aa21e5c3cb21f92706248964d2b2e1144ace9561088d21ee43d86691c9611442129811138121ee334804d10f63acc8e991d090f74d7c721436983a609ec87f430190f64c541b48300937f4ca40718796931f4b6497395a892cb01344c748bd8b2e1d544ac8aa8917310b4bab46878eaa2aa4352859ba2d6156645e85748a3f5ca48d942ed9d2a257c74242978b36142409d816b02de071a0ffc1ff1eca07fc14b8e4d05da484c7728dbb1f0e1aac4af826522ca3dda176d2051f56147c7c34297852e5634318921503fe56647d5826503fe0bb428fc84f1dc90bb60ff909923de5e9485342979c9a07fe0ff82971c82147c76c8f5d1b5e08cc45c8686852f390401e9123108a5edc14b958d04ca0bb47b1884f2f4a3c12176c8451bae407a14bd01d2062213c77f427da4d234ea10bcc9b088d07fe10b8145249a4b5413e82472a3e484414b82ed051a00bc1328fdd03fe54044b695170b821a1c6f642eda5aa547c1328db70d563b8214bc27d05da47d47c191db23c909f6167829705da372a10bc21704fa38ac7228e491afe1f94456427d842e38acb328c311c95085e2ac8e2b013609f410b48778b7a051c911427d8cd209f472442178b4a18c422995610cd626fc10b89c30bae3aec2c38ec0842f564c10b8a8312c9) (q (ReplayFast.packedGroup 6 0x40720b0c89f185210646ec400d801a00540af8f5b02c219a40f2423786ea5c8a0f2c479006e4ee480e85c1086e1ff43fa8779100256a480f86032b2e592433385d510d63e3c62e8ce482c326fc44f415f802a003403b8e6d1ce6131c01d84350fea2004ad48e7502be2ddc6c1415f9ce600ecacb85d502be20f4737415fa33239ca080c5d72f010056006810102be08dc00a83f315be05849dc86311c5e379401c84c710ba2abc8dd8133191609943738de282c338cc9d78a62802b08dc00a93b902c23dcc26387c308a2602a0b0c161275e3dda0b0d3b920d9005603b8015098e390c16285010b0200ec213848f011a08ac2e081e5087212e441e85e50fea17ec2fe86b30bb218cc40881610ac10b1601d84c7180a565c2ea883c802b0aa47428eb10a02160400a8eb3058a5934acb84d30baa199c322871f1d6d0b163338aa6846f0b143a68f8310c208dc7b78785138214042c084c7007218c42b28403298e371c09987a6938315946fc48619aca416a3a6c24700ee3a6c0e88e811d2a361c26385810b8251543fe87790e9a16a497b8f8e8e9b2c2c4308afc858b18c44e08f831f0e131c7b782c508f21d34248959708a2199c25884cb16d254fc7c7474d898e00e499087fd0fea1fec3ff8819100244e43ca8b31172214042c08d2d2c8a3e04294811f02521ba41458fe306ca0f341fa84130e9a3e3a598d5a921410b167b784c7084a0b142e0845121652706247808d00ee3a6c7408e950a02160426385c10076109c21b84b91a5a1fd42fc8e9710223a74b2684d31b95057e080800d1382057c59883f294c738bc70343f380ee298c5b2803b12be131c69c8d930bca1b041f94a639d0a131c5314b6592be362a531ce8516ba36120afca630926167c9dc97430996213c7bb815f098e26ec2288f7482bf057c835847929952a9e7568eb7045656a42eb8d1894c70aa403b8e430926167cbaf84cb14c611e425884510cce2d9401d8aa71b412d963188ead1d6e175c2c68bcd2e0a2d92531c4cb2ebe0aa47218a631a723942531c4251aea3acc61885bf08a22d9c5d695b29383040400689c1181e3dbc3c28d650b3e22842658a631bc23e0a71cd7351b8d3786318972310b2099467586e70fe1298e22986671f1e16345d2478594c637ec3c28df29acb42642b28df6981f3a0474a8b771b0d2706249859f181e3dbc6b28479096211444e04d659ede37842cf8631084a0b1422888a1099619b46b28fa50b822e9a6b2c0372ade3e042098d650fe2607c7c14de1a13217049b187f5100256a484f84512b6622842658479084a2e9a607ce811d2a4d8c3fa88012b523a5c22895b308f22ea2598d3b91c5e36c256fd3b91c5e303a30dc84f21a108de24794fb15be38e428085810c3600dc6f08df5045e066c59893ff1fc6055c08f8cb9046d37862c0848f09ae56a42808807105e372e2ae871f11fb199c7c7461b891e378482c861b1b9656a431a88fc9c7337e4850979120b92c4e38f8b12802b08ac247808d04d616fcbd38007002938d62fc8dbe9c67416c6f48e2f806222b270ccdf7012a3862080ce2f020138c62d48fa89c5f19a44b2c41912ca3dca709c4192185382e85c81e721a5375e360881293c72a0c4f14dcb891e56a426b97949b433b049398eb69a331b04bc048b19d6e39ac21384c71161134636084d12f1133ee6c88ebb291e3b2a080c6690201301675d92731d610406006810087bb534c1ee8578820301dc721975f0996394421285bf174e19ac2578bcb0b1a3952058d111221a02c460281008c37123c0468429287a56a2019c5f90066123c04685bf045e186c00a9442993757e4a204c5d8d824d4a616cdf5012a384a44fd829113e00dc61693af204a1e1613b8784985b40dc04a901c9853159445f903694c7257c2b288bf21391d3636095a921421c7c2c3874c858b0b145314c0f9bc2213c6f34bbf80623c5a58ed5091f39227e80588bb202d057e82b809520e1003644f800d0a3a07fc2478adf08fa2c7401888ad1ede5e441178f851662180c8f498271f12143c0af8f48963b36c49dc8db295bf2b7c01888ad1ede22fc7c54adf9b6236fc6d985bf11752abe6f080951bd9227e334889e95431c7c494489f913e14740ff841912c9296e45f8f6892cb22fc7d2487b8b4a051c20891fd03925cc4078815706aa5cf4a81400d8a3a07fc4b2887b14b614740ff848f1eba0aa4427822b275e0dd4006903128b240dc24891e91206143c4fc4a5bacca296a162c2770b7e4f843c2883f058a425a531d09d24e6428a52dc9c1109e4ebc7cf49c19f0a01349af8f8290f721ecb328f5a827704ec28785a508ee3c54a4086a5099a19ac5594965913e19a428e81ff137e1064b328c2912c926fe20c8f6092cb3e7c7d285bf12c9227e28e81ff1eb6227c334841920e1265613c809887cf07fc00080768477038c23f86311f0635547c4823b0926165c554815724420f9c0ca499380660114114939c931f1e1c67d890e8f0f038c6d84001a472000231ec5f904de457a133c3f902b2048c91e9298800318f40008267048e3b6c76e822b032603b4488876981c63662133c03d0c6256344e0826504ce3b7477187692246545a3b4c5d7045617c441d88390f76200498697dd1dc1099e7868f0f2f4a448c78940018c7a000424787690f0e263c154884f137e) (ReplayFast.packedGroup 6 0x36fc69c816f154636c20b7cdad084e123c0468505276a36d20b2c00d056202ac23d8057014e064c04881ff02ca5ffc2138dbf28aa1fd47aa847b0926123c04685050f723e2c2fb827f2252242c9ac4165801a11ec02b8165028622dc051802f04ca3f720b2c5f9001a015c0538193012207fc28e84cb056202ac2638427091e02340b294550fea1ee42828f490a3a53c4335842502d71c5c45841659b5a14140f28db329e236c202bc0571f4a003415880a7032602440ff8db72652257c3cc8f73238a2a8c9fe8f9080af003402b92391f06029c0c9809103fe19ac0348fa48157167c0b78515026e05ac0e340699ee616fc11784d11f51015e00682b108f648e402b814329b237ca02bcfa5001a0ac40538193012207fc3188df308f6124c485859f0cd644a413f8e0f058a37fc6058de50b1a229c6e4400d8562064c053800d00ae124c03480ab02ca11e417b82ad052e0aaa156c193014e015c03480ab055a0bde01c88ac855b059423c80690326029c1678493001a0ac431882ab053644c460b8c190c06074c48587e327ae11d4aba820507865a72155c603121645b4340416580d202ac0b296690326029c02b82b12e463a8414bd17510b905960c980a700ae02ac01c8069115a01a40c980a700ae02ac01c82cf0562386423b85090326029c02b80ab007201a4167859f09260ac431884750bee0594ab194b72a22307c08f8ea1109e22042a585a7185a13642ac41658552123c3c9878b10a64444057815724421c7432140ab8326029c02b8069056238bc6db4069852e0c2c26380690326029c02b800d091e4c043fa91110fe601a433482b11b6501a6053819300ae0ac414b928d0616131c01c84270aa2123c04693010fea1ffc88887950f1216d4022925305ee02ac03491fb2fd20aac156834301c205943d68c8d063116d6213848f011a37ec2fc90790f7232442828e388617029c0c980570562026c185800c852f0ac40c980a7001a026c14b42b18326029c15892390326029c15885b5007a4b54265859f2aae02440ff88bd098e448c2128d7b1f5e237c7bd48bd8326029c15885b5007a167caab889f22463e9244fc2a91133292c7cf45b5814e064c1589239014e064c158809103fe00f496a889f098e44242cf88b7099622647c085b51f16199c316925b1f1d16d67c085b51edd22c62de88d0913f3e0c44cc193014e56641584861892622f241ec03b1079179601d85e483b355dc0ec47e5885234da3e1c2751fb11ef6b5d8dbe8f4f00fc6b846fd890a5062373cceb1a0d0a1602082848d030a1c3de42b9863e0ae2261c517098518ae3b889988bbb121444c44b9884e12e2246c48d11d1136e31586fc86170a5c94685dc852f0a5c7c1859f04f619ac47595f11f510c060e984110ed6596c3968748852f3e0c24983011f4218c414b859f09261424905866b08ee09ec7a3847511d623cc18584d9028e2202180c45324ae3e82158c05702c20ac426d83008bf7299499044db8c620b3c2fd84930b3e00fc02c844508a25934acb839f09622b0c26d84790cda57ac34091028bf7213c24c84930b3e18c47d7866707ba47a4ba28af310b112662de88ba860300fc1808449909e3e7a180c4930b3e1114228822509622ca423c8fa48563026c0b0803f00ae18c418082b10b3e124c9468449251a167c318849903a6124c2cf803f08f2199c98a9171050e242c7c78d7107ba1b8c5b782070406189c3de83a30bf5126601c848f0dcd0ac61588f82889301643e142b18c62445c15843018136015c0b084990926167c01f86310fca599402c8445222e1144b2695971a3e0e7c2248ac309b6440c18087a68fcb18c415885dd9f0e47a47c5863108ee19b42cc8cf68933026c24c8579acca445c84c44998c620ac47c1405782c2126403b80571c9259a46bf40578c62015c43086812b2d015e02b8c3d2f9e177202bc4930b3e00fc31881d30af217740b7851529a60f7402a96e501aa57ac016805708123d622eec077098e00fc16780770c62177423c860322e21f8c483878599ae0b322eec7850bba480c75e45dd891e02342fc85dc8f0b480c73045dd884e1414458457989260b3c3188c3f1d5a35d423c860322e2242c3f18b6f2aea4e4a24cc1610f0a1774722859f093218c413d81d30fca05bc28a95ab0af219ac44f86e32ce11f963f280769383131c21388b18b7a12e23f2c6690a3a5d7c72487e51ca217e4247808d086a1ff42bd85bd2f1219ac458489f9e8e19ac39645dd80ee177474a8e97113e361a2eec4530b3e441433586690a3a5d7c2658ba525f2163415185dc913f5adcad44785813605843c2886180b2126401f86310b3e445c3e1c4512c9a565c222839f2b662b0c26d910308f21e9eaf5866c8f0b026c0b08e450c620ac611e86690926167c01f827b03a631c469d866b0cfa1a0c2d883dd05624d623a6cc91241d1b9e7c58f8508be55bc6108f488c8b27b4b1c89e08bfb1b6c38845fb8b1a27522ecc27b248a4d04bb04561895e0722158cc811642104411e81d32b360c6c15843f38bf209e495642b1847a0ac41599727221e08e420a84af0395063652582a303190f760b7851507b90b160b785152b565f820f2c427091e02342fc8c9a82c300540af81611eb619a49dc8f5c82c3296c7ad400d802a057c7ad800d02c219a49dc8dd50aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc0c980a703fe024400a866900ea003401f80db027101d60c980a703fe024400a8631001a06340ea80750c36429203ac5a503aa00cc0c980a703fe024400a8631001a06347c4884f1aba356c03a41d58cd200ca055c631014e00cc0c981ff0122005400680ab0cd23e0c53185a5038f11e43018287299e4c548b881d327ae0fa46b782cd03aa0cc4199831f269245642e386cd2566609cab887be815700cc0c980a703fe024400a800d015619a431881c701b70a6c0c6803f0c06533c0ec931522e2074c9eb937d07d2036c16681910666155c2578aea838f18c40538033032607fc04880150cd205be01f81398c060a1c98a917103a64f5c1f48d228157064c05381ff01220054019800d0c62063485d8669109e426a019c16f247204e40558033014e064c0b7809103fe071c6df96691f15071e053819302de02440ff81c70b02140409c80ab0066147426584c708f60034318828f092219ac5bf8297006a531c08f92dc852f10946f68e270b821c7c5ea428f9b7e5d547d741c7838e04e601980a7032605bc04881ff084e02342fc813902de48e40558033014e064c0b7809103fe131c006828f2cd234e46f5416b884a14740b5428f801a3e24019800d02de029c0c9809103fe11ec147813725b90a3e2638f79172e0792055c033014e064c0b7809103fe11ec0068631007a551c96988b7023e02ac7de92150473591440e880124023eba055d547023e131c213848f011a17e4a368f97172e02aa0b7c03302de0a3c14b82392cd236fa11cc16f04723e2a14bc0330326029c0b7828f03fe0a5c17b8dbe852f029c20c8f8a851f05bc0c980a7002a00cc006863104720a3c14b8039031a0ac46968fae856342ac2fd90d8831b00fc0c6429782de3942147c23902de064c0538015001a18c41478f8b0a3e00fc0c68fae851f003485590e32cca213c86c423982de029c01984191ca105be0198427001a02342fc816f04720a5c1588039051e50343c587f52ac651546d942b1806605bc11c82970bf2109c006808d02720ab66c896691d350a5e01980a7032607fcb1f8db3014e064c0ff8033091e023467b88771f0d0a3e2478f89055209c44428dbc8473029c0c9803303ce07fc28e85f9001a123c04689c10a0247042de87fd0af65e243358ece82df00cc0c980a7002a003401f816f051e14742fc8427011a18c40c68139047201a2147c0a7032607fc0b78015007e00cc0068631031a08e4053819303fe12644418f848473126459888030fee5c320b7c0330bf2064c0538015084e0034046911703ce07fc28e8069027350343fa8be080d33aec6ab91c080673e9409c847b02de01a4bff80a7032602440ff800d1b6e08e428092390d1e00cc428906284733e5c84d826f0d5501a609c816f00d1066e0a1813b852a59f2019c6f500663dca034c0a7032602440ff94f11b6e19ac03441399f4a17e40b7800d027604e411c848f011a3ac46c58e950a024ca469388ac827304ec28e8193014e00540b7800d052e0ab4147866b11d60ac416280450062066c09c8f4c858b160428085f9091e023470786ed0e3e1b043a5887911461f6a158d0cb0b1a3272156c297027614740c980a7002a003415685010b0219ac38b8b731f3a09ec37686c111d627da156c5f923da3e5a14bc13b0bf2064c0538015001a123c04686311d6214042c08297051e19ac75b88eb0dda1c7c360874b10f21f6c482919d12110a5e0068eb10b02140428e85f9091e023447d866b1d6e1c5c38f86c10e9621e43ed88f7095e237209dc16f0326029c0ff813b047336dc7178f82827708e4053819303fe00540b78297092204ec147866b11d60ab4863858719390ab6208800d091e18c42d28477028e47f40e480dd02ae2efc1568e0e827704ec11c42ad8e3e161c36092348277029c0c981ff02762f6c7c842978472029c0c981ff002a05bc14b828f0562114c3358e0b055a42fa158d20110161e8443d8fa0855b16943e242979f3e17e4247808d0852480440187db0a0e04ee7a6813b1f4108e6053819303fe00540b7800d0c62430470485a51c5e426c335827b219623ac360830120d226220e3c00d1f7905be7d2816f0c624854acc889f1f0505be7d28193014e005401f800d0c6205bc0c6c45100b25934acb84450796020a0b7c16f031a064c0538015007e00340e382970a02112411c4297852e0ab20e3cead1aea3a520c6cfa50326029c00a9117031a05bc0e385f90326029c00a9117001a02341568501056255ec85642b18b021404457881d2c663e7a156cf97217656a48dc83f2838f17e40c980a7002a445c006808d1d623ab4bb385dc82df3e940b781c6852f2eec84d41c78326029c00a81ff038e00fc2bc856b088908e6abd9096838f11247c1416f9f4a064c0538015222e05bc0c6cc81054622620b7c0a70326005488b816f215a08e4abd416f814e064c00a800d038e064c05381ff02de2f6c0c6423982de064c0538015001a141c0c681c7813608f488b803f18e209ec0e9924512ba036cad595ff15da19f42ec8238831b064c0538015222e3fb48d48a4a82df064c0538015222e00340c690ba8157123c04685f90dea35a202bc5c3288209d4b64400d8562003402b8481092602ac2ff97d902cb180c14688c926b1015e0538193001a02440ff82b100ae131c05581652cd2) (ReplayFast.packedGroup 6 0xc2e04a84cb0603163c26382ad939a12bc4dd429d92c259dc2ea959684f700547c5827b014e000400a8f8704f6005445081d51b66563413282f70bf2163c37a91eb2f0909ee00a8f8b014e09ec28e807708ee0054318829d0926165c28484750602047c09687550a963e0436d86a50e0e45ac479429d814e09ec28e8077053a00540068301024204b47a48f81199a47e406191d9031e59341f792f105590c06053827b0a3a01dc9ed8094852f216404a427b802a391400a8f8704cf3f7c04ac1d5012a099cb258db684cf0a5c154809503aa00346db8fa5108a226204ac267012a09ec8f48fa284f70a5c04a83930f3e20641f686671f51099e7d08297012a11e4724827b1f46180c24984750a2a3d340ac929916221e6204ac0a7052e099c28e80771f4a22ec6a7809504e22ca42dc802f2e86025c112812d23e63e42133cfa1052e3e941338e4885f33eac7db87c727163e5217bd38b1f010b160008df6855b3e2c7c48f85055a3dba159d4251f110a760ea80151b650a3ebac82cd065a5a2a13dc12f0b1e05741c9942504f61e743da940884f7123c0ae8639072509e6425885510a61e343e794c128b6025a133c2711a9e576a12dc1592736508c94c423b892645b2109c4930e15075600a800d04763d74109800d091e029c154966903aa07fa11dc213002a029c1c697fb04b601dc7c3800d00ca03b41098035091e038c78b8159071a00547a4813f0475096e006806501da084c02296810f061e3424780e3006a52dc7e48068842700347b0848f01c609ec14b93290f361e748e487b527ba00bc12d8279053a084c7d095d5027e3e441338f4c8427038c9f88baf1f22084c7a64279852e038c4c98f7284b70a5c994879f0f9a0aa413d825b051e3e947d095d5252e3e4212dc29701c6264c13d825b091e41c413c906d1fd24fc459a4297802a3e0a13dc25b052d09e6053851d07cd096e0068f6104b60054018848f01c64f7449f88ed1e2e1e0c154815702b21e3484d8fe123d247e43a68fa484b7096c0188015001a22b47ae425b802a123c071924311da0aa47c3423d88020ac20eac375110900560538015251a075411e8db683ab075407180150062096c24780a711da3c5c151815922e210647a6825b002a0754071848f11da0a8c0539171083200c49ee87830f1a09ecac88fa5241e09e47c8427b83aa038c00a803104b6123c053924327ba23b478b8783054605643c69171083209ec7f7920f25e209e485742b181c6163c2d7427d812204bc1c1427b814e490c709423d84b608f400a80a70cd2148a11ec01503aa09f4097858f0a3a183c04d823d007e09ec63892450b7257fc98b8d3b0cfa1a0c2d8866b23124be4a0282b305ce6054575853f095e3e741d5893a84fb00540ea800d091e183c04d823d007e029c13d8c71248a57fc4ae867d0d0616c433592f9280a107c15182b3302a0d7436e8aeb0a7e576425284ab083209f4863850f1fed0ab602689392925096e3348015014e25920f2c2610cae096a0eac669002a003405389be8067412cb5d8b37207d0056334801500ca003407680332d76075428e844d0996246a0eac0a707ce430c2658bb1123500ce006801500ca075407694f1008a123c2fc81e501c621fc15697fb00663dcc7a6827f22f6244c13a8f90855b00540f281d529e2011405383e71eee22947d041e58bf200340ea80a703fe0ab4a78800d1ec23d7c7ad84c7052a079417c967c855b53c402bc6f51ec23d6c263805683ab00540ea8297814e01dc147c58f01c60194006822d81da01a2056c58f01c601a648c84af123d005600a80ad29e235fa00ac669015a53c472880ad002a53c40538077098e17e488b94f1047a00fc05380770a3a026c247808d04f6074c638895d0b7219f430584b9280a097427f850107d201a45758493095609f20eac00d1c8106462e19788831b5f947ce40b1a21a560405840ad802a02b40c695990cd20034076851d0996131c21281910b1e07542e08bcb095e2e9a0eac4250f0e37b40e3c5bd148d06460068dae831b02b405383e72b3236ea0afc493045902b600a8669014e02b428e84cb02c2163c21284c7301a2f2c2578ba8815716f40ee4063824a0564bbc939a80672af43cc9468802b36dcacc8e48801b064c053800d0122018c28e84cb0156131c0ea8015006618c48b88b6f1ade0a1c4b389d10cce23ac2f589d2815707540c980a7001a024400a80630a3a00cc247935b015600c492987990f1a024c04880a70c6231b40ec88da815736dc0198193014e0034048815f00290036031800d006602ac8b0818d008a075428e931506ba06441b28e452cd2236c2468e5e832302ac01980a722c206340ea8631027200bc4568e44801b00cc0559161031a01940ea8063001a0ab4758418d806602ac8b080ab1afe029c019815f83aa003431880db807e0a1ca67931522e2074c09c83e916de0d94166819104060ccc1d583a30ac22baa055c0330326029c0af8075afb211e4301828d1192028cb168261026e479c94f969317f9018e0c980a703fe02ac0ea80db00c60bdc7c3406381b600cc23c81d500ea064c05381ff0122005400686311bee385c28f8e110c060a1c98a91710922018cc1383e91ade113c16684bd0662137a06dc5a503aa01d40c980a703fe024400a8033001a18c40e340758c62)) (q (ReplayFast.packedGroup 6 0xab20eac18108fe018c05395472b0a21140a4821716c63ef40c481d4842f16240ae8b2d1e9e34f47c941d59ea605641428950833312540cc818180c606040ea963f1fbe3eda0eac4cb2eca39340c6c58f055906060558063030206346aa85db1f7906366bf963f1b7d060603180a7002a06240c08e4f1ea65bfc7de418182ba06045968e4b08a225220c0c8372c7e3d52031c00d03023e3403181d50319018e03181811f05066623f8b8480c706040318db31aaa3e22031c063031a11fc24a8b810302018c0c6954702923e04422958516bd06360cc818180c60034332818108fe063428497b729e2536c24980ed08ea17dc7d3800d042e1c947e182751f35085e0069554831b06043328063001a029c10b97b701da4b8c0c48e0d13f20632126c00d1b81085e0c0866500c60034053821729e24b8c02a80ed0312263c1268e251aaa43ba126c5c3007653c400691370ffe1e2421293dd142205646e74217801a09348e78fc3001a3ec47df96c31ef906063328181031d07565bc8062831b038c48740ab88ee2d8a031c18d1f0e07540c08063031a39147c5858f2a8e047c05582f683ab063403197fb1b6506360318181031a0754acc8e4c831b060403181d52b3206040c6818e83cb3aec4ce8ec0831b06340c0806303aa393c32c91991c9506360c08e510aa2018c26584c70b1e07940aa88d9152e16740c68717153107960318181111e32c471f41d583aa079407694f11b76132c02280e32d02246c3c18bb12dee3dda0f2c00d1d8a3b1c6c780452d021e0c3fb9137200107560ea97fb111e36b48bb86c31b7e5fec4478dad22ee163c0558db483ab5fec0068d950b1e223c6c088e71b26489c65890f883330604722418d8dea1bb40c6418f801a394a0c0c18f03023e2a0c7c0a708320604332800d2199060603196ff00c606040c7800d1f1a00547a4418fadfe063c0cc8fdf1fca216c5f58c90833316f4b42877720b5063e00691cc802b125400a4181a386018a0b0c00d1f1902367d18b2d1f3d018e7c1866500c501de7d88b2d1f7d018e0068fa680af463c04b4055a27a370200ac477170900360538631001a005402a805703fe02440b0806300ee023401f8181032e1e2c888912d0086180c143917103a64f5c14780808303018c02a80a700ae07fc0488161011a00fc03b800d0c6240cc42782172061018e053805500ae07fc0068f6100ee0dd483c8f6880af018c046964b00ad025698a917103a6471c09c405780c60234b10800d00aa018c046938b1ed2003402a85f900ae3d7a031c055014e058400a800d0c62074c0318603050e45c48f393d703320a3c1668333063e023401f932a811b00340ea80551b5d018e02a80a702c21474006848f011a01dc0318f45029a149428284cb1ec2131c04a8f5f050629d4057c3751c810256213842d276a0252031c00d03aa015403b8daf014e058428e801509963d842638063015e39ec2fd903e815f003402a80771ec212647204095ae4a39ea031c03f0552074c31880a72b2e593422380951ebe0a0c1b28062812b0dbc2168155101a29d453c82512bda0604c034077801a005402a8f5c80c7074c0f2959680ab01dc048818f00aa018c0ea828d2b1a36ea03bc0af00c6015404a81d5002a18c405380771cba096c7a88dad23d23d4c2c4815d0726147c3ce8f4f0f6a03f467a8f4a84b702bc03180a700ee025402a81d5002a003431880a70c06076423c823b04b6143c89982670f321e34a5b95111dde05bc5b54267872646cc7d6425b9f6a2034bdc8392831f018c05383e6815f018c05380af00ee015414681d5002a563416240af802a02bc0588055012a0a5c45091e91e9220dc7c440b182423d22057c05508f2005404a8631014e180c0ec823b1f0204b4a5b878b100202bc450850f1f1244cc9008f84815f025400a8055014e18c40ec98031f01018e02a809503aa163c263806304b602c4057828d2b1a36b2057c0550162120403182a9012a075400a800d091e18c4053860303b20a3411d958d0d8602bc6de40b1812a131c28e84cb001a02c40a68525126d02c602a80a7001a005404a84c70a3a132c31881d902aa203449b406380aa018c146801503aa56346d94063812a131c2c78055002a063c03182670161018e031818f80aa180c00a8095098e11e411d82b31c8903f614586032b2e086cb1691e72bd902c62478e5b024a0564282939b103a0a2c0584063812a131c02a801500c6223c72d40af82ba5914a1180ae80c73e04a71879122722b3447e4055814e015400080631f6e018c04a8bb100aa09ec2c7825b2d62163c03180951762132c13d8015001a3e641fc836b139a26ac13c8fbc80ab018c13d809503aa0034053829d0a3a01dc72e8dbf194e3d5428780fd1ef600fc0e9805505f233348fc814125e203141f78881031d0be61548b7d1f3103f623b81d51b7e0aa424782692ba203f43c98faf10a6565cc1385d50bee190214ec0631f6e018c1338e5084f316742104063814e09e4000827904f60034031829d108a0be214ec06303aa36ea031c279012a09ec2fc81d5091e163c2638fe900c634e414e938b24723dc214ec47b174236c213cc27b0552123c053829d0a3a01dc45d8271165209e42f49676853b025413d82a903aa00542478631014e0c2c03b803904e203f413c829d1c31) (q (ReplayFast.packedGroup 6 0x58fc01981e71b65015602c817900a90a7601c80332146429c7c78489009a131c98f858d0fea100c400921f1fcd015614e8033007e074c02a8bb105510ace85190a71a5a42aa0bcc059053a132ca5282b3114205e4019859f294a198c3d38f8f26ba3e1a159c271011a46ea0bcc033007e074c02a94a502f10a76019803f03a60154a52860908ee00544a5829d1f5e3d544248fbc85534c048dd87f504ca444490d947d1f5d0a76b1f81799f0a220c7c4408d8066079cb1f88a080b339446bf803303a600fc02a805909965d7c0468e4f0b3e198c3d38e4d26ba3952046ce4b24023934783880280b300cc0e9803f00aa182424a8477002a198c4d2894b09fe393c7258e55186e224202ac49500b211444cd82f708964cdc0468055221d05ce0b985090c9101562cf8ac302f100ce006805500663daa120c031250208cc68741e399863d12019c03300aa3d82019c65f048217840f1803300aa0a742638f5d16ba36ba14ed0211bb6176c82241e3892a0154120847b2a8e4e2c4d2811f247213fcc1481e284f3131c3e141e38066015413c84c703c610cc3fd91390a561634331905125363e7213cc03300aa4114816901321ce198c94d424180660154332824104f20a745f087ff0f2a065c720429d80aa3da213cc0550cca3d72120d0211cee41141ba885a84271bb430a4181ae323d8203bc14d126900ce02a800d1ed601dc23f8b6300650576324818d0ae62acc25b94008067197c109818100aa3d8401a824102ba176c019424180aa01dc0c08213002a0194076849b048e1094c1482410466176c3de8a208483029c0c4806501da408c4468cdf1421060602a8daf00ee551c05395850312015432f82130302125423f89a52472142c29a8539084a60a426e919715822aec2728abe8303197c4228dd51bb237740538ddf0b7a005424d818919be109412381811ba5084e2f0807780ee003402a8f6a82b3143c23a40778cbe084c03b80551eba01547b0805506ea0562109c055014e26fc03b415d80aa3d720acc85b1ed101de02a8e4080c7125423c89a480ab01dc006815d02b2047c109805500c63ee47ab84551b82163c83f406380c647a403b815d0426003402a80ed0601084e109803d2246018a109c06300ee05640a691e902ba01dc006818f1eae3e9c41b8fbe82b3057400682132a8e0564006815d00c6084c03b954700aa03b4053824105f1084e0ae8063001a084c120836b00c6057403b8213048200340c78fb91eae0d847d34241892611e428486670565084e03b815d014e0624006829d031e468c49541ef832a27f41768a5e82bf07bc23a408dac9a111cacb407782be0574031827900ee084c006824d011a003412090c484f3018cb25815e84833554872415f80c6057403b847902be00347d3800d1f72394c6978fbe80ef0574120800d0922124c03b42418a1e240c031415d8cbe018a0accfb91b820236bfd8fa680c7018c19983f902b2090404682cf001a05742658fb91f4e163c26389cd04f226aa0aec08d001a3f0c0ac808d00c600347dc881f1f7d0566046824102ba0e34006843100c60234185815d04820e341fc800d00aa09347ab845502b248f4a0f415d86160aa423d8241011a018c006813f02ba165c4e1886100aa03b43b281951b8211543cb92b882bb0c2c0468063001a0ccc1fc8fbf02ba3702199c00d011a09047cd430b811a00347e180a700c60b3c12082a92b0a0c2c046866d068621141c6800d1eae05641c983330f5d0e4e1fc96a513562bb47d385bd13610d0e438875b2b810c2e031808d04820aa4ac2800d014e062414e834306150e360068f9a82bb038c2c4815d2c824fa40d7436b8b1e3ee21a1c5891f7d0cce8d68fb086170b3c4a785a315a2251a17bc451268d015e097805684830c2c046800d05ee0ccc7dc84551eae163c0ac8505024a09040d5938b00a90cce0468063001a3ee422a8fc31ca63d5c1388bf486170aa40a48477011a0c2c24985090b2e0c7e4e187550e0e1c342cd430b85ee0aa40a4954701da003404680550603029c17cc189053a243a17bd17b05510bb606e81a701590b1614b81410a1e11dc24982b38b2e1a1a154c08d001a3f0c0468063001a394c138885b1f4d0a760ac815d20090a5e23b82ec851f164c2c78e1c850b054472b893284f716f460a42678dea04c42638b6084b70b3c648826f1b1106061158ab4815b283c55b81a114c1023612d818100c602347d0858f04ce03b40568db684cf0b3caa3958d0cc63ea4aef8401257902360468b7904b5023612d8063030211ec7d1858902ba02346db804501c659049f6879b0f3a047c8e487b5035e0fe47c895b71ee608a4c19408d908a023212dc25b0302018c7d28e4901563e84bfb86631f51096e0c080631f4a39247d1827104b600543488fa1099e025a12dce49234a342c7a641dd8b2601a20eac5932579066623b87553042270a0c6c5970a1249b4ae0418180c606340c081991f6e5fec6df41998bb6132c1808dba830312540c0847b031a06646df8d5517023ef20ccc495030211ec5c08199031a060403180a703120b3c2ed85bd1b7a05745968db90936091c2128897156906360ea84cb03ba3edc5d8818c83bb0604422954703aa077410bd38b029d077608f847b027a26842de82171f6a3e5c2c781dc842f132c2c48b2d2e8a) (ReplayFast.packedGroup 6 0x599423b8c03009a00347df803303ce01340068161153e1e2c8888dc12a4a3d5a131c14719210906006804d1f4d08e6b1f8dfc831f01340c74213809a00cc2d482130cd9058602681608427003402680a71ca610647d341c59f1a2f9c7dc416b8b823a22095c6a507c9013632f804c823300c401c8db680e70ddc1b88ada809b0134019866300e604ac08c859f0cca3e940b5851d089a132c0e28f990e2e496c7e241c58a3a00cc0a19547047105ae039804d006604647d2809b0cca04ac3318241093e43ac8418bb1038a429a08cc12b009a01cc08c816b1f4a147410982399b7e3e2c02282b28427551c08f8033037e08e47de411980e63edc0398033009a05cc23d8495134a18240b58663028a4b542d2921124ae046400c801d08a6113c327864d1f7a098c9a28556838b1b042f2416b8bc20132039c12b05da0b3c03982470482198c109851d099605ac38b8f731f5208ac3768972823315b425e84df21ee0c8419681c480e700cc026847b0cc604ac109851d099609040b5871725a606fc039859f02323dcc7d48f4d0b1a238a039cf9f1f4601cc7a642ed8426147402686630482132c095816b0bc2109438b84cb11423cd482b85bf17a505ae263816a842704ac331824104263e847bb8f95226e1ff42bd8a891f7506fe01e954705ee06fcaab42138482084c167812b009a11ec0198663028a4b542d288612422547c0178425048e09941768f731b6e08cc52a42ed859e16f421b87fd0ffe15ec3c4861d05da1bbc1808dc285db091c7ce8f97197e0a762c38b0a848301340b980328427013401985e102e63e047c380330cc63e3c37792112a3e00bc13289ef1f0505ce23d97fe825748e402641199f3a1bb42c68bd1098e3e42055c50502565bba046d2df006501662de8aca80ab19dc77a404d809a3e94026805500b219940554059809a3e94026808d0066167c33181191f423ea42c686ed0d82016208cc033011a198cb328172811b01347d28665011a015402681191f423e8c28085811f3e4804401880b0f1a48bc3d088af1f22198c7d4899d21f6228446d9563222a3ce4bb741198cc63e8c23b80330b4a3ea43608f9f2402201c40a983b098a52044248f4c811b01540268fa50cca0234055cdb704823e0a046c4510cc6579c3608fa880b3279cb0889e480ab3924026c04d00aa016404680450066176c0558213056502ae2cf803508ee1424b8f830a811b01640268055014e10647c580a708321ddc055808d1edd01660268055006a00cc02c81190bb60a74176830b8f060c06119937e85db1e343fb920f28aa149a159cfb71a223dea14ec035008a169423b823300d61e0c3c0878d2e3e4444ae8850f1a8e422208cc5db0232084e5d88fb7237621640948c6f1d4104662ed8035008a046411993ce82333ef4a9280151ea90166053804d00aa106402c81190aca417a08cc059014e106401a84270eee417408c905b098e5154b9185810a021fd4aaf8611067904663bb80a70b7a233c3fa80151a110166053841900b23e2a046c08d0ffe5af2046c7950e9a52dc7c38beb0fe1016602c87990fee450202cc0590ffe450202cc7950e9a27fc151939f1f1101567288055009a0164a298e4280b301540268035301a10dc3ff8789008a199489a8e8080ab394402685db294a3912026c05900aa0134332808d1bda4ebc6fd408d80aa016402685bd2e2a19946d9405980aa01346c28059167e182404684771295016602a804d00660164046cd8f00aa01346c98d85098e51043fe857b0b8619946c3826b267a198c6cb40599b2636142e1803b0b4a199423b8d8704d6109412392d7045617dc58592190cc636442c38d96809b0164026808d0232029c20c8213275e3dea109c039092a00cc159859f0cc60a7208cc6630232350436c93af211200544248fda823300cc33290a320be4d8c3fa817310024804855408d809a00ccb3284511a65013602c808d084a04642de803303ce00e424a88cf0fea1fec3ff880122721e54ab181790b3e198c7c782130912013421f84d329a60bb446787ff0f2a00e413b95630066079c7c7820d0dda3e1a176d05b19863f4a109c0390b7a233c3ff87952ac600cc0f39059157209dc376820c82f300cc01c85bd119e1ffc3ca95630fea20040f381790072233c3ff87952ac600cc0f38f84823300cc33181730066079c01c85bd119e1ffc3ca95630fea20042d2811902f348047c441198b7a233c0f38f8f0d821ffc3ca803920b2428413b858701322f7c08f869f229e5cea046c0590066599422884250b7a132c0468ba680b3046401980591d1a199474e803b301a08ac0bc8ec5263e1ff43bc866325ee3b4a0bccebd0066198c76981730d823b2c2fa92e724010466019849500b204641098663301a10940b986550fea200430481790912013421f8ba9095619543fd91390ffa1de417684c70b3e56cc23a84ff05f23a4411585e509d613bcb518b0a85f31bb492c42ed9d1233cc764417388ee05ca109c03300b20464331980d02f2521c3fe87f50ef220049008e8b19e63b3a0bcce871d8244dc11585ec823300cc02c8179301a19543fe87fb0af644e417684c70cc619947c781190b1a5d1c10942ed8cca3a620bcc4950cca11dc7408e972d86306a02cd66508a22ea202ac0551b7e01540bc805885531bb42c68b2682f3)))) (q (q (ReplayFast.packedGroup 6 0x29b41418e830d72261c6ac409dac42203202cc03f00a6074c01692370546025cac48793044a15ec04093e10b7247cc10480cb1502530c07740338066183c2128059130900ce00685f9013a0a8c05f923700663cc4bd28f26817f48dc05f409d8bf2027406a906d28be3a2206ac5bf0456277c30b40bf801a3c44aa78e36813b003404e8f27007a014c4a9860f059e18c4981923720da0afc12785bf0456446c06b802d08a210946a290b9254a0354b82896d0bae0d541ab80f8813b00f42fc913f2f4a211c3e782d7044a08ac2229076804b36ec0088fb7004a18c4b258603013a5ef414588f5132e125c981923708f2199c23a88f101ce4c5405f8e8307521ad45718d6a81cf0b3c0738eaf1d1205ac764822b130a256c44e93c124de14fa073c479092e11d498180e72776485c2b68ccf130218bc095961112fe139c4c440e7a46e0a8c07391492025039e91b82a32606039c497810b0299039e8a4970a813b180c012809d020a4c5204ec0252c96027491b82a301ce3a2483295110f261f3416c83fb0cce421a073d237054608ac16b87c90f1a5444726409d804a592c83690af246e0a8c24b822b05ae1f243c6809d242e3abc1498162813b3abc819812d02c500960068f371e4e00343338f3b001a0b3c318964b1c6e00e4a8887930f1e1f343fc80251e4603f479888df1e2210dc2dc80fa804b00341fd88c305b208ac15191711e2100460128dbb04ca02d404e82d5016a014c13286310886039c6228c47092e4c0c91b86d504de00fc00884511d725c142eb896f18a6574a137c26505aa02d42218eaf08f2125c3188d1d02d6180c33384751d92100473b8b6d165e07447618c831d71039e13280b504d23ddc31889970c064c540738105892e4c0c23c934508e9039e1fa80bf96421dacabb803f00a6074c0169171262a180c5368497260611e4333847506361b8c6b584c10a3615a435a8748816b00347724025801a36ec7728265004a0276ac69303246e149c536809d1d4209c46b38e82813b0994ac6852714da48dc9818ec5188e09bc7418ea6804b00941348053092e4c0c23c809d1eee00fc04080cd0c06074c98a8475005a044c65b409da46e0a8c02984970daa11e4981802504d209941678225042a0b6c30194cf0f9211d43d2809d048a4f04333835711e2421c4dc87490e3e15a4840409d892e11e4301847509fe48dc10a930302ae00fc11f81d3262a224c18d835d022602fc0828cc0804b09942218053188a311c24b9303246e11e436a8025042a180c23a809d2ba6034c449409d9d5e11e4167816b048a4f04333835713623b248c488f10a7d009602982650886125c36a8c471d5e11e491b9303188a02d44b186671d9200940b5860312da11d43138ae511e21f7a012c03f013a009404040b580a618c4ac69237188a311c36a822b1d1200fc04084451d725c142eb89b301ce0d4433380b4871b0e3423a43e58d2e4c321e5c19303fd000600081fe87871a0c3059358872711e4301828722de4c543348bf2871b23cc1bb8572837f183c16781930a3a1c5c21083fd258206fa10bc2172a8d0e0e342851306ee23fc2b943778a261b7c23a43718e3e25d21b0d15d06c10dae2eb8eb486c71414a1392a08687109ca2183428583213416043618b7a5d421a1c2752e410cf609b94d717f10cce04b910b28610c2e33481e71c490c0663b906c85ef11dc2a242ed91560562168c5f913d50acea458770853716240ad94b70f161e4440887b52356502442c427d8a0e1f92126c08b084e57e4a2a42418b1e49d2106c3af256205320e8c49d00be5534a508feb2d9615b494a41c584de0b720dfc65b1f39063ea71819682df02441c1827d1201058664a81d0827360a458c40a7884e4c8a046d1411d8901360a2924c806706fc422400d848208340538139006200cca2a87ff0f124dfc3fa91112e460134006816108aa0b449294045a2c201d2019c0a7027208340198045009a00340e28160806704e4053820d011a0134019800d02c23ee422a82131f3609b49ad8884827304e4046803300ea063a09cc08d009a00348b08e52814f0134006816f014e3704026800d1f4e131c09c9743041a013400684350ffe1e547be95d11f1904e6046804d001a592c72940a7809a00346e08033011a0134053866901b700fc23c80db0c064c548b881392e6a1f8c1b1878482df01340068fb902de0834026800d1b820934026800d1f4e3df49d78f8c84f313343548b9a849b00cc96a818e82df0834026800d1f7201340068dc100660234109804d014e05ba109c5a50e1e0a6cbe681472dfa3c545de88ee841b19a404641c5a71e3df20bcc4c514910236026800d1f4e01340068fc3038a02340bc8213009a003491c8dc1041a3e32109c033007a53ac08f88b7009a003491c8fb91efa09e47cd41c5809a00347e1808d02f200cc0cd94f1009a00347dc8f7d2dc23e6a046c179009a00340468fc300664b540a2924d009a00340e28161041b514c7be41c5809a0932046c08d02f300340268fa70426063c0e28241009a00347e1818f014e10640bc86e9009a27d4648820c84c71d4c2b941798482013400681791f85084e006804d1f8505e6109818f02f2071601981e7009a00340e2417988ee00cc0f381790a122aa4131971a82f305e423b82b3155253f4a0042b38066) (ReplayFast.packedGroup 6 0x123c14c865b05260ccc31884c708da11142cf83dd21aa196214cc2992c960fba236c4c70b02002436e8c8f0cb5118624894ca84ff09fc3a3874116490e9e3c3800f0c9d001630780051b6d01de24b847308da0ddc2be40059b5a064c3c283a70cce00146c9865529be048423b8076874f1e142b18dad0326118432a865b07da04842008935275e2fc44d483a7262a144a230c7850ac636b40c9849708c2364c7138781024210049ec893517e226a42dc83b707760f8c211834f0409118624b819308f2197ca6f84610442159c71496351c29159e32f8221092e064c20089a907c6108c1a9834f08f2537c32f849715ee187c31384750ace29ba2b1c1930bd637ec24b84790cbe12c46fe84610ac637d23c2c78500ea37ea002c57f0b46199c331859d012a387c28284c700091e1e02086548f0b01d491c8781848e1094a808ded0b822bd2230c05f1fd654d436a80d908c11dde97e84528ed317fc5cf41239b5a1d9409281231b7623346da4765a27635fa3a6cc2718461d162c386fc8e4b125c26d82f68abb1c7c2ae470b8b4a46da240c4810e911bfe24b92568dfb1c7c2e7468d84e21e348e280992862047ca39466fa5621b8c26446478b0e4bea2b1c2212c6906160c28cba897b010425e455d8916135c2eb93c51012201c429882f0aba158c22e815728d6191a300c47b092e05fc958823b04b202ea2ffc2c723be02ec011805b147e53940c5400980124c8228bc72d030a145a2e7c9e9095e27222d3cddb24f6387228cc14708ee169433689f50b4e515c209850d09020acc0e44481828e4c140e6914f2bde543a17dcc551896310c1688bfe853f36247cc8eab1d4a5e2c751425587e21cba03ac041090201d4300829f092e11d428c8bfd04aa01d214fc60109020a7c37f862f04ab4584b494165894217fa03ac04100ea0bec12a81648b5b522c399851787e202ea21ecf91098e3e5209bc22f1ef101d630180410902125c23a80750cee1a2428b843d00824584240829f2ad2582c00c801d092e1b542e7895504c101d62408041092e11d403a8137087b1204020849708ea0a34464826102ca043405141378082125c24097f92ad2582c09e80190a3602dc2b494df0066114a04ac0111c3500ce0209161092e120401940758d1a0106020865f093d0106334828d0c62120403a92330082025203ac137017e10f403a917b008a0a34ac68233048e199c568842112c510f602285b480eb01d4000427f95e21ce457740758c0604dc05f828d08f618c428e91650146232403a93d704c2053c1d386670b6a08cc66285dc826f0a34ac6841e801f003c0c98001053210f2007c5b50b5a11ec09b80a304fe11ec2d6813701460994a1c8041067a000414c80bf083e137425285db04521d142e184270916140400745ad80020a642ec85b50b5a1bd420f80ab094916b60b985ae89f327c48a044338b2608b2000c0b50122000214cd58d04ca01942fc84fb002213e425282990b5e1bd407a96c908650a66ac6829915aa02fcb5384dc89f313e4b1084dc89f7024428e800089f3170c25244b5884a2bd221ec0ed0b1e003403443df97c24c44a8387f4868b208c5f041918cee5a5a028d6110d3e5002027d15b0321003e00797a68013135c24284c70b0214043fa87fb1002204440a9139237e10f437e855d09f213ec29480090016013c02883df0da21a4c1a29633096a1f742d6866e8dbb14046a994c6800b04949968005298d1b662de8e0322811b0e13880be8d73460446340b3af56143c1b291f924ce2cf40598158856f128c15a82b925fa447405d8023056d1aae02f92fa801b00343b446a9801a3c0a34bc00d2a2d1a3e0068bc281eb003407a4687801a317a341c00d18d5196e0068e2a8cb3003477b4655801a369a327c00d1b5119360068f368c8700346394169801a05a20b3c00d02cd18e60068f2a8c37003478f4611801a3c122fdc00d1e3517ae0068d9c8bbb003477645db801a3b9a2ecc00d1dad16d60068ed88b5f003476f459b801a315a2bcc00d18b515ae0068ef28acb00347784561801a3b8a2acc00d1b4514ae0068d9e8a3f00347854513801a366a26ec00d1db513460068c66899f003477d44c1801a3bfa25ec00d1af912e60068f3a894b0034770449f801a3baa24dc00d1e4112660068efc892b0034780448f801a3cba246c00d1e5912260068f1888ab003478e444b801a3692224c00d1e51111e0068f3c888b003479f4443801a3c9221fc00d1e6510c60068f40883f00346cc4411801a3c4a1f9c00d1df10fbe0068f4287db00346d543e7801a3c9a1cfc00d18c10cce0068c7a85ab0034634429b801a318a149c00d18f109be245829a848309045158b4d09ea2d02120c241145213bc5a3424189d2139c518420996922d0c27484e7145a453c5a9416b86a620a2095c9ab136a139c4d64105825a548a07ed4770f221ed412040f989fe50ea077c0232745039e138833281ab003477440cb9922505205fc00d1db900460088f87001a36eca088f272b324a3471b409d80464e3202cc5bd2f4d00ce02f86d51fd65284301828d1082232415f8a7304c2028c0858a9b12aa4dec6658cce804b12bc5dc40119b76009400880332c42393401980b5017e00fc98181d301ae48dc15f8053092e1b545368059013a0e7c90b93772fd634d205fd2372606)) (q (ReplayFast.packedGroup 6 0x56423a913b1b5a02643c9878b0f9a4434115937902cd0c5e6d78db308f2188c1d3800502b244ea16ec5cb02c319a4082852b097a076c6d982471a0904560ed807905ba19a46d9865f048e045425e82690456199c1458b7509222b3a08ac1db08f20b74385846b0cd2091c32f8db30b4a5f7c262850d0e1e36dc03c819b0cce16b434f81151b2a36440b08d970bca1c7c5928743153904560ed811485bb04140ed819b0a56362408ac65f0cd236cc1238115068509ce6008316820b041420f409d813a4472082c1051b6d07862e085d70be220ec41c87bb10025dd4890412d9a064472082c19b1afe04b40ed82cf0cbe091c2328104825b19a46d94105859e36bc1fc81050f261f9c3e6812d04e611e49ec85b90c060b740f086e90c5e199c0024465822a4d8c1a187ff012a1e545c843d99b6e197c6d9811f191604cc0b68feb1972381446f8e008687199c23c8079092e2dfc13481db1b6e16941a18e211c5222542c38ac6868709a401c808b084e08ac2e0936315922b3c43187f90c3e18cc31b962908e904566d982691b6e197c08a8465012a0d0c1ec4465991633921eccdb30cbe188c3168db704d204541ec817108f2125c23a80790a161bfc2d28549098a119422984df089e175441e43d9892e02dc1ec8c8b012a119668186fe87b309a46728db6822b125c0b688cb0176008412881150687047c672433d84ca36dc6448ce5050e36c2002c65f0c460d0c19e84791b5e11943278e21092e162c23a83d9095e001428785aa88cb197c1a1833d033611946c8871f08f2196c24b8b7f1372577c4a24465868636cc32f833d1b5e11941328479094e02542c895db0f261f34695822b091a1c7c5bf85ce894f0d0c6d98623067a36bc232826508f2025c3c987910f9a1ed4695822b02b236b4993848d850e37aa232cdaf092e129c225858b07b10cf60cd8d9704ca36dc672833c8687188c23c819b00f236bc11d846507da2d541a1828b050911962498a0500f236bc23c862304760014257865f012a164403c83d9935e577c49d43a785162b421a1c1930516108219ec2871be10aae01c8c8b29910a4e24b847484cf066c6bf425d80be17fc05b86a10ada0184895821b064d066e0cd8db32462066c2f585e1074d066e91c8db104ba066c20f8db72d4e370423f9094833711ec0cd8559012a097e16391df0c12235ca1a419b8336097603a8dbe8337066c135807503b636dc2e191372d4e1ff42bd933d1b860b3c21282470cc622548b9419b883e11ec0cd8db72616556c702419b9b6e09ac0cd82671b5d066e0cd81731b69066e23d836f033615649858094833701d46df8079083e490463e836f08f61bd46de8dad2616023c6e085f909160d0c6db416789fe11cc12e825f00460d74b5680bc80935acca2a403388f200cc22897f48067147401980791b5e11e40b294a11fd6055c03c88b31e8a1474333981502ce149411980790f4639fc03c88b30a0a15442c685cf0d6253247398cdd0091059e7a285050a3a40747c78e6f10d660f2072d643031d038625280410cb601e47ef85b48193278c409407980f2059c252404980625fa43c791c90f1644340948233258647ec67e80e501c2002c024936f07b21f540644167852601e40cd80410cb611e42498167275e137433382ab2e6a00e42ec85dd0a0a04a4c1e419b80f2066c19e80be88c341e424f433d80f2118419e865b091a119219ec47b0679123603c84a517ce059a230c0790bb201e406a816700f212942de8be10ffa15ecb7185af02e6196c094827109a9110e3a185dc87bb198c1f642938ac6066e332819b0cd201e41498567074e196a149c4930b3e15d425886650cd619a40b3851d00f20f7432d8ad509961c5c24f800f0526113492d8f9887bb15d4332866b0926167c23083dd0cd2059c03c84190a461234221856b08bf121c22f457580f219a423d865b0a46079c25245678caa0f2e0f38db6833719a403c819b0cb61994108c49f001e03520cdc0790cd2106401881670336126c31c956f0cca12320cdc66900f2066c32d841900f212920b3c3cb0b42084403c81670cb611fc28481450a96124c23a809b0ea6182c28885728ac701e405f416782ce0f2c03c866b017d059e0b38211079611dc2cc8ea100f2119442d84a482cf199c1e540c98192059a288c5090926482c3aa84b711550fc61388fd723e10f2e10883f1079614441f8859f08ee124c28489a5071a01e40cc84a508ee167c2848147023e01e401c81e7192202643c9857b2e3627cc05f4511a3d2119603c80d4879701e41e543f1892611dc28489a500f2127a108c0790169080e5598e9280f32cbc04d80788403080419b41778d66084203cc1770b421284aa681832a9201e4c1b83f10a2215da03cc5a102ee060cb7284a12ab25524a378019004255349dd8a8506b201e42ba8453158507261198cc880f351bc0118021003201e40bb818327ca199caa681c9277613843448cef08a62a920e4c1770b425b9425084652a9a4f940c195652ab210240e485112bd651bc0118019004255240c18865150a01e491c834b0406094414192b102a511960bb85a1277612842ba846528de017c22994de89230fb4225871f0c9d11b60718f6c888b18a4212443f8b025322038c071296d0cce6328c4080e301c43c742998dd22e1a149c451087e) (q (ReplayFast.packedGroup 6 0x59404e80050336364c6c88d871b2a360412d848b011e141c02c40cb816602746d780cb0b4610842d1809d07fa49e2065c123019611dc10185450dd2151c08f8267013a37046d9800501ce36fa065cdaf024602cc27f850f1b5a032c11c808f1b6e109c04e80050336361c6fd8f811bfa046409085f90916205c4ca42398166048c6d784ff0a1e36b4065808f1b6e109c002819b0472364c6ca825b0916016211ccdb7000a04640908ea101321e2c11c826f1c4908e6213809d2dd608e2065cdb702ca0274002819b1b22387c71081210195048e0598477261502ce23b849702ca0b3c2d28769059e16946d78db708ee080c0b280b32626048c6d68dc1059a36f2059cdc102ca36f438682cf0a8216946db847705ba36b466680c501650b766d780f702460b32167cdb708ee125c101809d000a066c60382cf0a9251ec2a3870d02b2419c14c82dd1b8214646d78dad0eca0b3216ed29d07624e8a167c1651b7a05046d6811f1b6e066c1668dc1297235fc002972d1b7d0b360cd8d7f000a38d421396e9302d080e1338203098a0b346db40b3980e02ca166d4ff02c1001e38f8a508007000c00396c4855702540978daf1916047c20f8c93119605b401095c6814f140424585f90116109c01c80a72d8a14bc3ca87f50132184c21c429982ca36f2147c09d000a099414786551bf648741348dec851f099404e827104ee5c042f5428187d6044c0c5420982fe304a0dfc93b135e0efc4f3416584ce05840b282710405059e6dd812f22a105960b2820900f236bc04e8663051e059c6fb8e1d08021b04af985a722ae325a0b3c0791b5e05941048663051e059c0b0819b025e080c0df828130860a641068982853312bc140c16100f236bc097820302ca08243318167037e066c4be820d1269080e04e8db282cf0594104816100f236bc04e85eb0ab25fdc1ee4165841201e46d7866300a2059cab0816507d9059e104847716aa1f44104807908ee2d54302866300a214242cb8493000a026c32481670ae6063428891af040603b42cb9401078a2aaa104c09d1b6601e46d7816104120254aed87930af60a049f085bd1b6d0a060b0809d047236da104c16108ee0824a0087550dd2047c07380970c9e1e4c5aa857b2cfd082626291bb1b6d059e190832d066220c456e41658b26375a04ec09d02c300146df4115892e447401182b501760a4c84793cc81f32f94b088be2813b107c15a819b0cca027407c8d94813b107c08a8daf294219ac04e80f9092e066c6c88d971b1a162c2ae41158cd6107c04e819b2942441c02181150bf20f2c6c88d9713b6363208ac665033636541858db6820b16041ed409d883e027407cc0a91b6d027624986650336365404e911d25fa010c6c683e51b6d02760cd809d0cd6365a04ec665012a066c6ca85f900f236bc24982b525fa02ec6c6817f0852121c6d68037811e0d8a002c09d083e4dc404e91711b66197c08280f9000a36bc33380370646309c6118c1d0e46100438f89b8806f11e420f8497013a4c543728287299e180c149865f006e045404a83332225045607c819b1b2200146d78d970b1636cc200865f1b2a1c7c245809d262a0d7423c841f0c060a4c08287a91b0255dc0868d89084204c45464037813a0a1ca67841f1b6e001423c86030526197c07c81151f82058401b85c50b8e4e24959848310ba02520b0c0050b2636ba08ac09d050e107c6db8603000a36bc24b865f08f2058431780370b0a04520b0c09d050e533c20f8db7262a0d740028daf08f2180c149865f0b8a171c9599389012a36b424194e3236a0a0201bc09d050e180c20f84970cbe11e43178037022b02543879112820b027407c937d262903e60cd8d7f000a36bc32f91e9012a04bc6db80051b5e107c32f809508f2180c07c8292806f00146d78479052618bc27f8298800b197c08280050cce0fb2002c1050c9e00dc29580790896001428984bd0e6a1c7c1439171262a2dd41f486691b660b3413683fb11122cea082c66708f201e424b865f16fe066c0828d951b2e1d146c841058cbe041404a866708f201e424b8b7f006e04540b08e050e8a3e720b0c4970cbe041404a90b50dfe340c6db811508a632d405b85a50cd236cc3338037000a32241368a71098a1c949a2856d262a37c42c3833d0411045601b8079000a444c6f541058cce36dc01b80790a3a099c64996ed1f2e3c24711403780f236f403c84790cce00dc38584730a16143432f872b013a5f34620874d2ae902760028db0806f199c6db8005006e37c46f485830a023034604819b1b0a144c00482ab26e6379a01bc19b1afe199c32f80952aee370c2808db70b060aaa002c66704ce058424b8005013a36ca002c10500f2045401b8dbb12ae11e40b284970c620b3c0b180050f1644343018475047636b416e94e702cd0b7608a80371b76041403c895702c61e2c167800503b6091c2828269011608ac8a488c1159e18d431d87b8800b36bc0028db2820b172c6d981db048e0b74134810519fe3e5a16ec5cb05b900161d3800485bb04546dd8db305ba058c3c891392c8a36da01bc0371b660c5c330864e862f00dc2e58db2806f00dc08a82cf04d2197c327809505ba02643c787f91b6e170446742dd825e0f646d741158cce0b746d98161092e04546d7847904ce0c5c3018269006e) (ReplayFast.packedGroup 6 0x57403785b50bb616942de86950006599433185610bba5c3409189ef0ff6047c374881502f21522026c00d01b601bc28e865b02c2184422392d5009a000c208822902ca07fc2184165809a4b542d286630d2e1094123829d07dd058600680db02ba003c2da85a524224b540a2804d005e000c24f86630d2e10941238233161610dc3fe857b219e1ba42a4869f08862c5a0aec265017e057432d951f0c2210b413584992baa0fca0aec0bf04e2035206dc00d0b6a02fc0ae96650cbe158424f88df01b613720aec0410cb602fc001800d0b6a08cc9d784dd042616bc136920f0f261f344618160801b003425241318832196a006c00d0cb601bc2ed813101aa05742ec8669017e2e3c0b0c6670bb9057609880d502ba16e42e0865f072613720aec13101aa003432d93d9172a1aa2098c00d0cb6183c20c85bd0d86462a091c60f08321b0c26a400d80de176c0c9800d2b0a551c42285d9023e44bc2b0400d80de176c2c4819301da003409181890bb2056c50684af141d048e02080d5001e005424f406f894a01e42da806f0cb60104091843b0262551c27d8149093e165c284849308ee198c0ae41318a12124c23b89a501bd048e037865b008201e42b080d5108a000c06f914101c619943ff80bf0f124b0a037c509092611dc03789a5093d01be03785610072124c94680bf2622281406a406f80de0abc001406f8b2e142423b806501be5c7c3c180e300de08cc33280be8027004c9b4411988ee07ac2a341058bba129407a953e81cf1a2433a84cc81bf002c24f80df0002196a06fc0e70016037c082841907cd041633480e7801601e406f84950006039c32686670972040e071843281cf002c06f849f000617ec2fc827122be0f9a06fc0df00f2039c8f4861081cf037c23b85970a12000c07180e723d218e430d971f2589039e8f4852281bf127c2cb850908ee000c03c810301be039a081c0312c7e08cc34684c10f0649da073c0910d861a3a070c39926a2446206fc0a90949019e2fc83f08017002c08280e10006039c32d8067089201e406f800301ce196c07081050016019c26040df80f2000c2c780c181c608b2033d14101521ffc22a879500f251dc267400b893e0384073865b117e038424f80e70cb609c42fc800325021e4c2bd861710a647b408280670b76002a033c65b0a3a1ac435986830c86134431f807905460e7c09792f1050658aa005c0e70cb6000c07082712286039c32d80e100064a043c5849f0bf20464281810504e247b43c9910d02461f34098878f239200c48f880c1025e0fdc1ff816505a605840e780df06321eb4033800b02ce1f841c8810302d1059e09780fc80cf140c21580310116019c3b981a7096653b20b2c271228d0306073865b01c2000c940849f04e21e4c3e6813101820f548a34131854a089c16b40c181c2127c00180e70cb600c413885f923e204640b3810523da4a043c9878b221a048c2bd86170f1e472442987cd039e066c3f787eb10de04c4169816500160304033833f0631059624f80e1020a039c32d800304e200c42fc91f125021e4c3e688530af6185c0cd87eb10de04c416991ed0f1610ac045910d02461e3c8e4877502ca1f5a0cdc49f01c217e4073865b000647b494082710f1e472401891f10dda101419f823100dd059e082849f01c217e4073865b000647b494082710f2615ec30b878f2392214c3e6803123e21bb443987ed026210141698165867e01ba08cc49f01ce041432d800301c209c42fc91ed25021e4c3c5910d024615ec30b878f2392214c3e6803123e21bb437586f30fd2206c43a8131054e0a9408c804722864b0c19f877a82c30b4c1ff877b01bf037cae241318bf20b641eb82d68247196c17a966705360b54343828306ca25e208cc0310efe206c3f58233228e450c03382a7054a0cfcb548404820b127c07080e70cb6000c252848b0a0217e412640e18006039c32d8031093e035407081050232048c2448005025207642b241238cce11e42a88123091e0a2c5ba85810df9048e2458501049a17dc119848b0a0200c42c0945515625c8c3fe87f50ffe1ba4132877910221e2431792c30b72218c2fa86331abd046633480d4820b041433380d4820b177407080e70cb6000c08281190a3e08bc24d96570b8217b208cc5830a0200c4591410581c2035424f80030aa2180c14381d316ea19a49eb80bf04660dc2070c0d501c2176a073c041042102ce11992c30f960712001c003083d027636a8219220d02560b68d628007066c0018d7e80b30d14b22400380b236ec0018095025e322c04e88691b5d02560b0809521e636dc08c816501321e4489c80b32c8a37aa059c16103ee36da04ac0032972027402c80951b6e05846e084c702ca029c6de409d80b20aaa002c501087d000e02c8005013a099c6df8db5040636ec14c86f50bf255bc30c8003107d02760028dbf1b6e016404e819b0166039c132828f243a2f3a073c19b000a02740658daf058e47dc1ae805902ca039c6c88d871b1e362437a93f307f204c41ce882481cf066c002809d019636bc02c816681970b1c8fb8497245a0b2405d816d2202181c1b640b382ca066c04a8e211c0a365428081330232041202ccdb70166048c06590b500b2080c0738dc08407027464240e79b6e02cc09180cb02c242d483c8059884e))))) (q (q (q (ReplayFast.packedGroup 6 0x504491882b5223a02ec011816d2f3216ac38b8211101a05540f942118d3e114c4068155151e2a442728a9283bb1bc43768f9881f31b042eb80f881fb000497e800102763f0406081ef092e0ae42f18d171f8e03f40ee81932462085a0eec0011a2e07747609241208107760008fc103ba49040b68ed301760a8c16f41dd9f82135c2d590490b0229fa07ec001018204ec7e08fc7092e345c0be873103de5044001808b01fa3ecc0ee90490ece414207ecfc103264cbc2d590d70aae04bc0ab80fc8183000409d84970572504400190b508ee4b8c0ac97a901823f040fa82111daa414c99790e08423000409d8fc125c642d424b8d170422085e7608e7f09ae175c5da84af2efd0846000813b092e345c7e0847702b217dc85a94110006022c108904109ae175c52187e5176a154cbb54211800204ec7e090b52822000c07185890459009638f84d7004a54220c4c0ed1481040e2c385931ecd0306000849708ee056497190b502fa04ec39881ef2822000c06095391f4a00d40818ecb1da2157497e8ebc820700043609539092e0ae4bd494110006040c877904f01c64cbc034818921b9040e00086c12a72125c15c97a92822000c081904b01c6038403490d90313453c40997e2820754e437e40c18002040c2c392e3216a07bca0880030e8a03040c4410380024b8c85a813b1c9e0004a0880030152040c81a42039cf202a481a400781c6080c75e80071da1080e071932f154243720c4c1891cf9080685f80a91d8107fe000805b02f602da0fbc1f508a5001e26b800683eb4bf4000417d8002125c15d817d017507be2e5800083bf04cc018830c83bb000424b8d1483b32b2c2de85c12105073e000847b29d6253405141c794b2295c39d8a32833f000415a8368831340e4054904e822f06240058079022e085a0cdc4af0336204c27289d28337139c27589cc831300040058117094201e40c480b7003253acc1191088313000c005811700f2062407184cb03023d840cd8aa300ea3d6cb5d842503e9066e03c818109963d940a78f5f184a24da0c4c001001612840cf94eb003202e40c4847b2466028c03c8117088a0b840e78a731656132c0768fcd0336071a0e7c00b08f6067cadd41c589ca28720cfc19f00f203b42578918833f0004265800b022e01e40a78075154603b423d84a129be10940cf8a45148e071450d81cf3052163cba641cf80ea2a8c03c866b052a28a4c1481df0b1e164c84341c58002091c68182f2833f00040058aa300f248c40cdc0ed000622841238195846624420c4c0790329002e03c8117029a14940058cac822f05e43008000801701e408b800b1ec1045e03c80910312053408b812f0b1e610c49a419581da24320c4c09102f1045e0058fa08187197c7dc400b8002024403c84cb0016000ca7a8cf9029a030c0088fb90cbe4f6c7db40c3898e24da005c00b00e300e403c9719086a1ffc3ca8859032e33e409d8f5c801701e403280ed01c63f7c0c48ca11946077409d8fbb1f0e1674a938f7700e2000426487270a2a05fc250811f193e045c92a800b01860e941d1840f04022a1a0c4c0e3012233e48aa407780021454149817f094251942be80770b3a1b8c9424179800201e49589787101d05a61388bb082cb0004163816482cf060c2704165800212840bf80ba82c328b4504819f144d05765cf8000827700040bf84a1264904c609884c500f204ec2cb947f1c8104ee03c97188263131403c9719000253d40018035094211dca00875502b21ba408f85f723c5048e00084a10aa214748f481052ac204b40004105808202d407dc001094214242cb920b00f203ec04d89f5280213140829303246e3a0c7b48f6b1eba34e47ad410580f2000c0828e4106ea3d72082c59708ee142403c971b1cfa5cbc73d40fb88ee01e40a580db10c103d6000859708ee340ca6f40df9706459ca0040db8002165c23b84a10a1201e40a589c30332098a06ac73516662d3c2ca883510de58145ac87570ae24a4205fd0271cde33dc81240b5800211dc5aa807911c2558491c88cd084a091c22998292942094c7ae800301da08cc51087bd237a2b22056c0010b2e11dc2508509063d01060008041009a142423b8b9e809b0004026847709461da2026c001009a477a037c09b080e1202026c0010946340c92b404180823ed2024c0a92089010603c8f64801f1144001400d84520122005c1ef032a02b40d181a51415000603780010016037c32f86650cc6000c03c85b501aa177405f84a50db24504bfb85af0ff6196c8bd913925421762005c00100f216d400680410cb6197c334800b001e4f64252400f8b7212942e080fb09b900360008079001a19ac33185b501aa02fc24f800b001e196c13894150949003600080790b6a03542ee84a50b7a1bb42c888210017047c097804c8003002c32d847b008201bc00084a501ea176c06a805917c2047c3fd95472272000c63f85af2b6e04ec26e9453017d002e252806f016a002c06d865f0019036e3308418816b129403785db0af2166c004856108a216042808001099603d4b3a8ba50b6a16a4af2810480df000405a404daa8e196a006c4a5017e58fc06a4001801a19a4252800d000217840984001894a003428e84190cb6000424f400d894a02fc00680db02ba013406a8461001a036c02680d50072) (ReplayFast.packedGroup 6 0xc404880b0ef21e24070809b209e40fc8258ced0306061419b866b20a2175c36092d90be616e4112839b05e2067a070c001000e5044001800b0062018688c90bc809306247e18faf0002504400180370a0e0a443358fc4806f000400580c12822000c7fd8497006e345c801932f1e8a08640c4866b0e62401c0129008806f00040608ffb2822000c005803100f219947a280e1200d001e00080c10136056c0248497057206240038cc71ffe401c3359009006e3fec030900303065e8a030c001092e19ac23b800b0182504400185510b0e1c7c26b932f1a2e2dfc5ee85a51e8900de00080070182125c3359009013601240c49007198e0ae4a08800300be1bdca508feb006e511c7a2960d062a1c7c0718928800f000497e8006806f0004024809b0dee52840c4849700be1b5415c8feb2d22113ca5786750d9a32d418a94472822000c82580eb21e1001e0008497057201240ad809b000e060c0c283370cfe1adc0c68d66800f00040c494110006001c6b68d611ae6141c148866b1aed001e00082b50002125c68b809b0092062415c80c12822441c05d81570eb20e84030866b2c7a340c51d857f000e00dc82540078002062400580912822000c2839433207e001c86f40498cd63f140248079025a161c7de412d800201243328079092e056c09690e321d2157497e90d2825b000424b812c80930004332849702b65044001800b0062030415a92fd0176114c1479561009243a407090d2825b04b437f415b8182002c22c815b01823d520adc00b025201e47de80012822000c0058031000900de00080c12822000c801820321b600da009c1210025045649d8211121900dea9b800b800248c400581ef1ca1002e00082b50002002c10c866b0c1e062404d8079092e0ae4a088003220e528400c805b0372073c08a82eb221208b41178037046a0e5c212829d302209d414f8227028e056c11c86ed0461089e0e683d1095e16944d1975f174d073e000849701765284335800b0432062404d80790572504420a81b526ee073c117411580020bbc1329231006f00040dc94a1001619ac30781892822000c12481cd023e045423b91fd053e089c00094110006002c335818900f208b43778036822b0004a088003001619aca50818900f208b40ad82390dda04542de88d284930004a088003001619ac0c48079045a12b42d2815b04721bb401bc037022908e6005866b031201e412641b98002125c05d94a1220e002c03c8219031219ac398809b0572504400181b9036606dc0e7822f26ee0d6468192571392056c58785870e720452117c2fb18a10866000849711a9062614a8000822b3ac41b08ecc80c3000424b80c10f82441a01bc001084e504400191410fea0454117400b8002086433280610492002c23b866b092e00dc5bf82390182504400181891cd239f4bd88ebe8313000c38f82d11cea161c36080e3106612bc0c4421980c20924332866b047203047358ed51cfe5ddc76040618002092401b800b08ee1994335809b0472125c15c80c100be3faca5086d50d420a3c151969100c21754bd4829309fe0a947358ed51d6e023c2fc8218854b00040058477092e0ae433280370182017c3508feb01360a3c36a969100c25ea41499535095e58f465a94a1062a098c124866b16fe161c4ea85371051092600080370cd6026c11c849705720304a088003189639e47e0824900be3faca5086d5051e0c54b1e86c12d22038c2c988672a6909260008239006e1994766941100063aecbc58eb0845f000406094110006085c73082d11cd1085eb4c96e91d7d05f676a82171d9d00de000800b2ac250443bb400b8472002c01b415b8002199433580c12822000c7358ed51d922e64760403780021994335823901825044001817d2d4208bc124815b006e39ac76a808f0a0e5e4a01bc001090a10a411c80c12822000c1688e691cfa00dc76342498002199404d84970572030402f8feb29421b54350828f2d2254d403084ab053508be00086650cd650440018fc11d9a3b0c37683611d6105f600082390cca183ca0882a7045e4bf40be422f80021994335849704720a9c15284ab16fe12bca088003045e09241558e771cfe39f42c18b1285570004332866b092e030411c82a7054a12ac5bf84af2822000c11785bf0492183c1558ed5291e4bf40ad42ab8b162c2c584919f22962a72153c0010cca19ac11c8497018250440018e8b1d1e39647368e911d120a742fc871f0a0e161435542a5800209243079411000616fc11784b48493000424b82b9018250441728249051e02ea0adce611cea3ae475f815b024a17e4245930f103a43ec760429d9d163a3c74882d11d0d0a6e00094af0b665b2c1494299845e25b214ac0c1056d0a3e19093fa84df00042fc805f093a1c7c32342678e661b7c617426380020b9ca5041abafe606aa12dc90d123e069448b424d80025044001824d04b602a4763978b1d71096e12d90b8845b3ac41168eb684b7430416890c4844f089c75b424da18e02a47644239a4620002118c0012822000c05483611ca508b61168eac822b17dc08a422d85a23ad2113cec12f163b5210cc48b084e1f62108c1a71265080e877839921b105f667d8ecc8277280c50084e7140d03f6101904a818319ac3328001092e05f409d81f51a2e03f4060873103de)) (q (ReplayFast.packedGroup 6 0x165c284971f2525124e03c8235056a4efc1664491aa32583405d434389160d0a1cec17f04c60e7412c80ba891f056c012448d83a244ca244c4790c060a4a243c48b2f4d0db600182c706d90c5e0c6831684ff09fc57444858b622e0a241c6631f8112060c983fd0586258a0cac0e303290416071819307fa0b0c50c40fb8a121afa003c007020902fe00380fa816b001c05f4095800e02d2000c095000111c62ae800088d316b400044658bfe0002231c66f0001118628b800085270a4c0004033800e00cc0004459800e146222ac6ff000103be07780008413082400040cb8002001c065445196aa000212ec25d0001112e39280008893345c00041d183a20002106c20d000102c600380b0888f48b40004443800e37ba21fd1cb000110e65f68000886f44ac000443396da0002218c0070fe110ae003888c8853001c9e04423800e1b9a165c2cb000110863508000883f001c64843fd800e0ff220ed4b90001106e003886a84bf097c0004419800e118a20ac00708d1104600388b487c3001c1f0440b800e11c21ffc00715150fde00389f487e7001c20d43e387c600020c3c18700010fc6465800087df3f3c00043edaab200021f5d3e500010fa600392fe87cf001c7c043e5800e3e3a1eed0b5000103fe00380fe87b74c2c00043d9800e2282066c0cd00010f5ebf18000879f1b5400043cd881600021e5d40700010e9eb738000874b54d400043a3996a0002044c08900010e7e8ef8000873b4ac4000439ba6ee00021cbd2c700010e4e6818000872332bc000438d8e3600021bed20900010dc6914800086db48dc0004369a48200021b1d4df00010d7ea50800086bb57240004345800e577a1a1d5b500010cf6a41800086673fac0004331901e0002194c85f00010c7e3ac8000863348ac0004317800e475a05cc0b900010c36003866c8617001c66840bd817a000217dc00719a90bd60038cd280bb0174000405b80b60002179c0071d390bc6003902485df001c85542eb800e408a173c00718710b960038d2885c3001c69242dd800e348216ac00721510b4e0038e9885a3001c7c342cf800e4082166c0071f050b260039026857f0afc00042c7858e0002161c00708410af600384228577001c20e42a1800e0a8215cc2c300010ade003901e856b001c7c242af800e346a122c0070489092e003824a8487001c121405380a60002123c007048d0aae0038e80854f001c82f42a5800e417214fc00720b50a760038f6e852b001c8304291800e402a05dc0bb000102de05b8000850b441c000417f82fe00020b6c16d000105c60b8800082f705ec000417582ea000213ec0071d3d09d60038e6e84c712840004255893a0002126c4970001017e02f8000845b038c48b41e3800e3e2a0c2c18503c608b457e41678002059c68b42498ad2042cb65423984721394274891e84732764279891c8337066c4ec89cb09e2277211ac0071eb908c60038f8c845f2c342768b06845b13a4581422784ca5a3c0e241c7838e089c52e8747146d089e39c87411469088695280008433001c2108ad10509084611080008407161c589410182020e62100c26912b507de2df826b159107d65828b1b0aaa2c2a0f7c0071f11072600381c883cf079c5118a1706fa28520c1c001235e060cb1141e7944a287c50e8a170aaa46541af41e389e613b457d41cf800e149c84f90a521520b7c85341c5800e3aa20dcc3590629027600084970139067e3728af8831b000402e8215220d06262c485811ced061650d81c5143d056e0008a7704aa02ea090c9251242179c49140fd924a247c275891c81d70cd4197818a81c3001c119888c818300048be910681534a740004061800e0f3465583ce80a3001c7224049800e40741ba8e72800f00042e58006802714d40d9882880170ca400040078002001c00580c12822004c0c481e70092014403085011fde07dc37f40618002030400581e71fea17e4024808b2822000c3f28fed04de19ac7fb40518002001c00981890092002c0f3808b2822000c2838fa70bf209f47cf826f0cd63ea2024c0790016079c7d14037895e2f02009c66b0002002c0038091018250440018013006e05bc0fa8051009208049e8903a80a30004060800b02de504400180312066500c85c40498002002ca0880030116030402894771e8a40c40248505056e2074b60903880a30004a088003001600c4060878b0f1e1e4440091c922720124b8e92a12856115c9688fec8093002c06081e2806f02a40054013800e002c054800108ee125c00580c12822000c0098ff71e8a038c01b8ff1265e3fb415e8feb1fea2dfc1d08aa08027000424b978d002500de0008477092e504428481852ac2165c028883108a6098c3a440138002001ca088013006e1ddcab040378002002ca088003006202447e0908d01f9004e00980370b12199481c40378002141ca088003001600c4a1980370242038c83e4037800240c415e903880270004283800b0116504400185f904fa004c818826f2075004e00094110006002c0188012800f000497e81890092001c01b8079219100de00080072822000c0058031006e1e2c3c78801239201840754037800200dca088003001600c407095cb01d504b600084970b2e14241c640eb80025044001904f073240fa070c001092e0ae402480c12822) (q (ReplayFast.packedGroup 6 0xa4c05c864b06ee01da00ac50f08ee0a4c05c80150c960c343ae8076802b008401380f50b4600540108027017a01da08ec64b061903d605c850f08ee0a4c129850f08ee0a4c1268053016e05ec05c80f5007e095c0169381020e046207ac1c530224a4205ec24d08ee1b6c287829300a602dc0bd816d01720b0c4ac87130ce219e4353869b0442094c12b80bd1c8e033c0838541005a01ec1b140bd86b6090411f81c480ef0084013850f08ee0a4c1268053016e02e41298257061a168c1b182f70a9646c4576802d007e01ec0e29811145e2d3c2768b4a80c7003c1d2402788ee093402980b702f607f4271402180c6008402983cc8043018c28a817f053e061c0b28079017a0b1408e82092b8211dc0768c350036008401382d106fa1cb42288077087203d40a581618e06499a0a5d1e908ee1144ae082d10b2e500407388a904a64e040e2875b02c103d603c8e40817b045c031817f04c611dc228825901ea02f2031c20d022e01e4249814b0a12165c18b80630ea1124e08b85090b2e0c5c24e847704c620a424980630ea6256224fc079017e39ca031c47708a214242cb83170dbe018c38288f2892701e40a5c14b0439083608b850904c611dc93484510c1247a42498079041a30f461d8c4d0862313a106c14b0419127603c811701da124e05c84770b2e5584228800f0c960e0c0ccc47708a2165c03c814b0332036c479438d838a0a8449740f386a203ca162c17f092502e612680530171092e0428aad000507f6007800a82f309341c6865f03f903c60b282c502f1019603280f081db0194076424780ca092a121c0650485020e03282468007020c0014085810a000a040c0810005021e043800281d303a4001423f847e000a03fc07f000501f603e800280f701ec001403d807a000a01fc03f0005014e029800284bb0974481449b88e6136a10cc1930431066e257819a8933183c45c420fad4e083a059c0b30161004e29c801288e3161c238420d8b2e14420aac20d02a901ce0398a6684e75e0c1394201840202c20fbc22b03ed0406118810083c308ac0f0449788ee218224ad1bd1ed1124e03c9806889b1474226448f979202c2242d143016111a68a380b088cb13e405840b58a3a02d21cec39d16fd06e635a81b8825b11dc0964461846249da227c46b08c90e0e1318382886318f4058442b9a960b3220fd385016110562e982cc881342c416643c3a58602c21d6c2312b150eae1189162874308c489243778c4a1212124c5350491087623b89c280b7016c10e433d8ba202c2111c05d04450c5e13185728107014c041408580a60212040c0530101082628a820885a3098c1bb42af84c6482a153c2b92ca90a7e131920c853b0e8c6b04299874634c2143c3a31a0109d603c817f1e8908c611980b0843f017c12a844e84370e8c6a141e387460aba0a0c2751cf609ac73640c9869e0af2056c707052e02b4a0097e723620cf205ac2cd0aa2001a058c0b1016a032430f84248193032416685c100ca02c41238299019302c414e40b5856a0ccc166813b0baa41540f182b5066604ec10d823106be087c2ea80b105460e8c166809b052a03243338141054e002cc1391412e5e17e425783610ffa0994374885304c2190431f934509161c7415280b5081e0f2a064c0b1056a0ccc09d81e307ca0c343608479001603242c38593050d032625781e30baa0322143c29100f20a92118c1e31506199c15a835f0d7a481c2ea80b100ca0b341238231054e07244c842318b7a45048ff85ee82830ad41af94b1059a481c2ea80b108ee12ac82a982b054e0a7c2de84c7174d04ee02f824d0281044e2de85c1054d02c615a80b108f20d7c199805f049a197c11882d108e615b4227914d295e4c541438689022618bc09d815e85a30ad489980b08463093432f959503fb44cc199805f0ada143422784370d0102c615a84470161078e22382b482830f5c22784ab0ada609a058c2b506be0ccc1d1805f049a026c91c82bf016201e41e683cb028211dc90c85970a125ea4186844f09b215c40cc814b152a0fdc20786c50ee10506058813b80f201940768460816b1dc41c483e481630ad41af82bf2472017c126806505a211dc00580b107e2143c0ff877d01da5ea41298259089e231425f93750322050405a95ff062e081205ac4af03c502c615a82d108ee002c1af82bf2472017c12683cf066601940fe818b07420a3c21580d9082a113c9bd86570bbe19d407386cd01620a0c5d9820507560eb4257854881630b340a580b5027602c402841fd856a0b4423b835f24720ccc0b885a5061a11640fe856d26ea609c2a2854704a61d740d981e39556014420f81e283fb116415a805f03a60d7c199817103d600b41f3809b07460afc186840908ee09341e7844f0cae177cc1383c3272207f411886e9038508c616681e306c208c20f5c47700be0934bf381eb089e195cc1342d1a47211a41688431059a00d400281ee88d30ad402f83f100ca132c21580ed07b2246a230c07909960f64215891a88a70934234860d0dc20a4a1cec37708c108ee1ce823a8883093439a848e856b114c028847b056a110412f823088830b34bc5844103c6458414e4453859a0ad424981ef08a65d541684453892607bc15a8065265e08d4229845489270ad402582cd00f208d424982d108ee) (ReplayFast.packedGroup 6 0x1d0438f806f08461212046c66700f242442c3908a80e7011423b807304be032a039c073006a01140f7951f04ca3f7402281ef2a3e484400c828504a216940a284772ffe48e4061844500f209340eb817500e602c410b87350b7a08cc0468ad715c229a458d837b0e41085e022847703de48e4bff80731efa3f1c87a8f9a83df01cc0c980b10652012a065c17b019505d623b824d08a6198c3974073808a05ec0c980b100e6012c750821681870c3c1a58b5080e7011423b951f2422006414282530526017412f825105123e6403c923904ca093418c8175028a02c42d2809b04620234186827301860e6c11181cd00e601b41ac85371601030e14e8d0d03c235ca046c2d106aa4ad202cc231026609b436b808d08d1011602c80c30cbe0114063c0111f71011602c80c300f2014c1f8824d08f2199c0fe865f008a02dc0ab80b90546031c2c681ef05ce2dc457984711c9d0b9e2638e4f0dba392a0f7c58d098e00e498084030ffa214c0f7800529923fe4802845708ba594a0f7cb7115e611c47a940c79f82031c76a8ec119b24d549e240c78b02131ca6a84031ff9030e126805908f201e4333815b018e3ed47dd85870b9e1c7c06140c78326031c02580590462132c33384c710ba123c4b3812900860b441ab83f10656274a063c04500b3016403c80c708f60da4bff83c103d23edc01a80051f7907a61b4847b049a014c05c803d016e44240b8824f04a600b465b8292818f01647288059018e3eda004c0091ad9031e263805910b204a426589bb0726031a0e4c425010607244b640c787e23d52042d239083a032a02cc2f90136093426380850162014c05c80b702ae05c406381e900b21a64a2083e70fea1fec408913919b22674b2281e307ca047c2d48413039a03a411041e980f207ba063c24d010a02c402980b702e2055c05c82f900f2026c13180c70442078ca6a82dc818f021405882632472093402980b702e202e404d82e70441021617c84c70326026c126838d24720d0c02980b904c602dc0b88085073e088462883df087d0216126819305f2131c1c692390686014c05b815707e200fc1318079007209c426580c7010a003c21a8a710fea04a4579881119b23d4a063c24d016e05c41f883cf0c1e026c0c6839b0ce219f433f85c9018e07a42de8b4487db093402980b702e20fc41d5c03f04c602e404d81d304420e96b66802c871b0be42638193071a0e941f680590687012c138839880b30be41f685010b02093402980b707e2055c02c8be10fea204466c8af30756003c1a1405980b20be21f6c3ed007a53ac08f805887db11ecbff85010b0200d455886f51ee10e9617c838d098e1a6469c83a508f6097cbff8f9a874b0be41c684c728821fec89c96450fea204413583a51a72064c126839900a602dc66d83ab95e6111c5b8438d898e01e41c68d39075602e41638fbe875734e4135819300f246ec025847b04be3efa1d2c19306d20fc40298399a376012a1c6c0791ef10be60c982f901620e34025847b04be48e4a26438d85f20df6058832984e2085a17cc0b900220b1c7dc421781625444080c78f23921e4c3e68231020104c65d8885882030b5c8fd808d8546010c142406d8ada0fba025ce41016201c4046863102620844126804b08f2199c22993a7089201b475d959f1d8101b608093c30d823f02025c0b100e2390401a808d026208c410b8ebd009604041cc880310161fdc3c4843509ea01b210bc0352d4e4c44b9782171d0e0e9c22142c59d8a3af4baa8eca842f18c401a84270bf24c448a08ebb1cc2085c3fa41d7857205d405d413182623944098808d0c620c342d483a3075616f42ea81d707ae12ac229413186be0ccc04686310cce04c42d28179226608cc04184730ada04eca578a8301ce2c02098c05f07e20234318848c811b394c2238e530262079475c865f1d865b1c04641e5a74e1152098c131088e394a098c51d03ca5d54a2a84c7058a1ff43fd865f0af644e4098848283cb3afca2a84c70ff6197c89c8ebd0cc60792154c58d156104c676582f9055213fc282826506520574a7b8e6482471544020407180f201c472040f181e20082038c12300f202c41ba8071237601e40988f6880e347a403842fdac86065a091c123022d017602e82bf0509088e1f184170735075e11891410ffa1de42fa86bd0ffe1e242bd83ab0baa075c01a824d0136088c06e80cd06fa01b46e683d700961ba41b08ebe84470eac2ea81d7013608c48a087fd0ef217d435e824d07da05c417e8dcc83af0afc0c681d704450bf68a087fd0af602c43748dc505fa0d8430a861d0bee0994135826103a63a3a1bec4af0136093406e80cd00da010c0258285016e10fc15f8dcd274e1ba485b813a85a3063412342c59d8e3b34baa8ebe84c700fc131429f8ca6099a131c0e902fd0906808900f20265d5480a420d810606540584209899610940c0982915fd064623d85a9274e0d8a0c3c035299105fe11f808082f7115408e93a682cb064c28e844d099603b4b5d891a80131abc5fd8009053904961268505286e04940ab944b00a602da0a5c34f048d0476223845881eb4114b539012817b0a4c244811c80ef014c12680b7017220341c6803f010a49ac0c88077049e094c01680c7022212ac23a4077a48a0e32013c24d1739005600a850f08ee)))) (q (q (ReplayFast.packedGroup 6 0x1394526404d800611dc1cf830d28021d5411d934a8057000c03984770016014c1cf8363005e0c34007824d016e017405c809b0a3a060c015855108a20e0c11d80b5079607c424f860b04a6096405f8199081e1d4c1ba80df0792035481b8309304900be6768c3319c20bec678827120f100ae23b8053073e114c0058363001e060c060824d016e017405c809b00e6000c0468425019600bc03e800300560b3417882b705220c2c16482f5041d00ae0019829061a03cc026802b206e413c81f81e1202d0136001982908ee1d7451e828f2e2e013415081c70ec100ae00180f308ee5d741508253052e00ac14940f386ea0502015c4c50a723dac53585f9234a00ac98890108197002c23b805306c6003c0608003049a026c05c805d011a10949e483cf016e030c12b81592ae60a3cb698080818700b418d84bb23620bb4147408d80a602dc01f81d3063605fc11f8aed17b101ce01e942f08fe0284029824d017202dc129824f08a2035c2104027807e05fa005c0530b460e7c1868003800601cc03a800b274e0934ab08449137a11f4333865f073a27241b180270c0612240ac85330a6a26ec49a808d051e25242ad919b1ecd023636784e7138901ce00180b10006199c12680270cbe183c1af83332b2a180c8f4825d00ba0a2c128813b051e18b4123823305862a0c24083d2804f01bc0018231004e01e432f847d049a199c2d2845501960e749d38083226625d4061896a804f000c03a800b00f2197c23e824d0cce16940658231073a3f048378083040225d44b5862d0e7225ca001c003011a01e47d1800300f211f40fe824d0892014c1e7865f04ce02342d286671f3e3e9ca848fa8800711f40fe802717360a9c5ca91e90c061c3c029809b08fa093433380b9052602dc21084490a1a142c1478003066a0ffcaba84af22f25b6c29c8126804f014c32f847d0c0647a4013824d0cce02e4108829300ba114c05b83cf0842444c1619345051e55cc00183350d9e09142578081003a01cc187862a8017002c029865f08fa093433380b903fa02dc1e780f3025a03ec0378105095e009c001d573051e000c043803f2da5041632f824d0cce002c23e81fd00a602dc079812d01f601bc1e78105004e049eab9828f0d9e20a2082c00b08fa07f4029824d016e03cc333865f025a084407d806f02fa0e7434f84890a1e14dc21083ff071103ee7568eb11d6a11c475b40f3849a1aecc1680fb02ce12dc225404180d20ffc079400b824e095423e860302b247a4005806f0096199c118805f0cbe0d7c19983cf02760a3cab9843700820412005c6671d6e08c4058812708fa002c36084af02f2390420085932be505e6093847d001612bc33382550cbe0e7475b8eb500f205e475880830405049e09380351c91049e725865f075a394a091d5510ada0bda026d035000e39e2020c215048d001e23b851d0122085c02084510a1201c4157805306c60f34091800f000e0e0c333844b030623ca020c06f0136339c026904b08ee1474020904d0c060a4c286850b024e312480a82eb06ea2e6c2dc869503c2065a093c06f049a11dc10b804d209608bc7a28f97024e444c22d9014845f0bac1ba8ce70a1e056424d971a809b013403782eb06ea00e47ee904c842f01bc2cb8f66832f07f481e406788ee01bc0cb87930af60dd4b5586e90bf246ec262878b084e5ba40338f450b464c4c7b684991ebd022e400962f1ec5019e01c808b084e019c2459416802f005c674421380de012c1ba839883eb1d74b08415d889e05720f8c509062d07be1f182bc819f026c12683cf2d2202da064c3e3019101be022806f02ea02e416380ce838f2d2c2aa8b5882eb00f490840cf808a0f74037808d08b205d406741b7849a014c05b8171075505d61268053016e05c41e7809b038a01740ba40cf808a1154037808d08b2093402980b702e2003c03c8449079e16941ee809b00ba033c0bac263007e074c1d2839a819f109415080cf169e2d2c8b484e509da2d5c5a295ef145d033e2de950a811b09340378053016e01e40228455001e112405c85a50cce023403f91530912142c0f782e300260732046c04500de0234244850b00ba169432f8667049a01e422a800f0892014c1e7847701720a7c05b809b03de4e440ba801d049e020407481b3036e56bc18a80cf053234fc58e8f9682eb1224126806f00a60f3c02285a50a1607bc9c883dd016e05c465b808d0a1a180c32f866708aa003c0608079089211dc05c829f005a01ec9ac86290c5a07c40e383e502ea06120e3c24d00de014c05b80450b4a122428683dd0c06142c0f793590c5a01e422a800f079e11dc05c829f08920304333865f011a4e440b88cb7005a01ec31481f10a9206d413f8389038e0bfc0fa838509e613b45e385e9178907d61f3822b1ee107c629c869f0d5a07d40f88f970b0e30443608b1517d107c6360837f17de17a45c481f116f507d67e08f9d07ca05d40f381f506fe179c11741ef84f25f7a046c24d011905d61158f7e80e7026c12687090c42189c2db84da80df01cc03a806e819711540bc93a680df064c0588045009601cc9d7824d00de0236109911280df122412681d700ba08c423b80790cce056c2d2865f0136020c4b58975011a0cf4143839b064201bc7e080c38aaa01b44b4406f8462020c4ba896b00f2) (q (ReplayFast.packedGroup 6 0x28c00f802512261024750804b004201342d1891f0b120fa47cb404d85860ff448b4025803e002c00a80b108ee028c0018c351d4200944bb892f00560134161897b070e3e6442d9028809b005423b824d0b460d8c4c18393016e13dc4c481f50a961524554850f051e28f2012c00b002a02c423b80a3000630d475080250b46260caff8068804b002c00a80b108ee028c0018c351d4200ac12682c3092e215c4bd815b1312263439f903b09ea084a00fc00b002a11dc051801f004a30d4015804d00e601ec03e82d112b501f6005801501c101ee00a83091eb501ce05881db045208040c6834904850136005801508ee028c00f8c3501620094039804d03b608a4041820080e7168c383898307a24c14034c4f71311013623b80a3003e0094497802b12ee14741b7833b06061f4c3d5813501ee01341e8870d00d21b244c484f7130614f453d4069849a0054034895b06ae262427784f71302260c2cb828f07dd01a611286c706b50136126801503de0d4c4c484f709de13d44c1898112fe165caa883ee8057038c005401f803e244a012c015001630d400580b1002a038c1ba401f803e08c4005401f921a017423b80a3001602c400a8911003e09c472080250b46052c12d40259c8209340648917034a01a200fc911121a11dc051801f0006394200fc01500063da4b5784770136093400a80030a1e0a5c666836524d203240628ca90e0100560058455274e0934001801500de075c02e81d300f2009423b829300da142c0058455002616941ee809b00be0e8c08e833306be087c1cd830d268a0c9c0b894af082e19d40f58f91099a007c015854903ea066a015c53b0385009600a800300de01e42338473004a017c2d29239050a047419986570812094c10f81232aa207d42a381b3155500960f2800a802b01bc0018fa5002a3dcc005807908fe0934a8f921100320a14129829300da097c229802b03223e8c7d38f9f004a3ea2015c00b016208a403c847f00060934a8f921100320a14129829300da05141b881710b4a075c12f805d01360e8c09d833701060c34a5784170cea039c97281cc802b10ac00580b10006109400a8e85010605ec15081f6802b002c05881012501004e22393a6801702e415f800b00f205d4009801b0112000c037803f00a6093405b847703fa504c0b8845500f60f3c05c85a5013600540e6930510522ef411184072df2256405e88f9268a0a841bc8f90802b002c03c801308ee07f4029824d016e504c22a807b0b4a00540fa85431051005600581750026000c12685a500de051c7c8803f0542014c05b8477033e06d403c801506e6198c13940158006014c1cf830c8027002c03c8053049a11dc2d280b9016e0f3c0fe9413053e0054015804d00e607343b88013017901ce001800b005602040c680b9054601bc7d28053049a0f3c4a9807908520d3c1cd80851a92086c16f8d50809b00ac005807908ee07f4029824d016e504c2d28015105202e429b85431b8a02f2015c00b00a6093405b817100de0f3c05c85a512a603a40d9802b009a046464c809c809b2ef435296d5150900ae00580530006093405b8325036603a400a80b908ee01e41e7829f0b4a254c3b88549061a2ef416540158016014c12680b70b4a07d400a95ef0366152200ac00b01720f740408357036e5b4a005c0530006002c039824d013611dc05c805d016e0e7c186802b009a01f400a84510a120abc11d83cb04a6009cc08808d016a030c056c983015a244a05ac40f01b5005603e804d0056002c23b8363001e014c12680b7017201cc0018449002a10840609811011a032c05a82530526034c7d291a504f6162411c893b0a722732069c2392375032e00180c384e25c4205acbb71306244c98280ad834e25ea046c1130599005603e800b0172026c12681ff002a088433f86b5177a2ce200ac477001601cc0018053073e0d8c1868297017209340ac8259002a094c287800f0892114c03e804d01360c8c01380b5038a1314065801b0236047c5388fa504f626344c18555130101f6029824d079e02dc039800b00fa030cab9407d88ee0d8c03d800300a60e7c18680b908a208ec12b802d015a036a026c003001611dc029839f061a093405b805d0172026c039804d08a21424157823b0796094c12c807d064a0d2c06d83f7079101f6001800b08ee0134228860b01be02e412c825300a6093405b8509055e017404d83cb00560e7c1868073004e01f40e283f7081e0f24aff8644809b00ac001800b08ee014c1cf830d01720934039804d0a1e0a5c0ac926904a6095c061808d22ce0ddc17b40c38172093423b815904ae143c934800b06c6003c224800300a60e7c18680b700ba026c2a6807b018602d2046c003011a00fc0bf938104160c4c17b408d838a01f649089e1130a068c0d382a1127a0eec4d8404d80a6093405b828f0016108400183cf2ae6034c05f804d147a1912026c00b08ee014c1b1824d016e108400183cf2ae6003c06980bf089201f2015c003001611dc029839f06c60c34007824d079e02dc04d8073005e00ac0268449016a1084ab980d3017e0304c14808c818300fc62940bf80a610940f6803f01010236126809b08ee000c186802f011a02d67e8815909860582046d57300fb01f45eb8bcb09d2294a03ec07d148e13b45e2407d89e6) (ReplayFast.packedGroup 6 0x1cd4b0886c10e9e00dc43e8ead0f6e06c40fe40378d823ad439a843b04220dac01b80f880db000c374800b04ca093439a8079008a01b4038807d01fe01a4219848909fe021407d800303a1021600182cd001609a4837906d20e63f542c6871f025214b441288190d821d2a03ec735001601b403883a70e6a002c1328069061a000c1268735001601b4038804500f2029498a83b30752236cb088a7c80e3000c022807904ca093438b840b08f21b6c8c2919129560fc4038406d80f209941b4967d028601c2033c24d00d900ae1a981ee804301e435b807c8017000c005824d0e6a008403c802b07c6132c03383bb036a06f40e082bb07de05aa033c02b0042002c0338003049a0f8c02282cd00f21cd4144847b24660dc404f82bb05d2056c0dd803d06a602d47b98229051a194495540678042019c00180451c91019e0018021008a3e840018021008a01e47d180030b1a0084022800b00ce3e9414580030a02093401583e30042011439a82bb1f221bc40ef8ad304c63dca033c0030a0216340108045193200ac00587350c1e1bb4ab58067081a3e4415081df07d9019e001824d07c6011403c809b0e6a0e6c16583eb09223e9c0dd94ac8057019c2568021005601e412687350152025203ec2cb0921019e015802100f2093439a815b0a7e008401580670ce619dc39a8079049a056c03e89c713921cec4d4407d800601e41c9828507e2146c05e40678e6a1b1a015c02100161cd401580030d360934217862d2b1e12b42fe402b80061cd4126802100f20294022800b085e18b48c9805505120ec4015806700a602e405b817109be01f425684ab11b6222c5c6407d800618b402a825302bd019e00180210e6a002c2179193076200ac144862d008a3e9402a824d00f2029437482cd00ce057c2fb8619107e211c400879525023abc72f8eb12c5e1414756844704de3ad2033c4ad0e91008600580850042000c08b800308f60a2412687350b56056c05a80948043000c042800b0e6a019c01085ab020602d403e80b1016626ba03ec07d012502d600191928167000c39a841107fa0fec051d02d098e084a010c00300420544051402180420cc2033c08500ce002a04ec0b10802075203ec07d0171019e04e8735049a02cc01083af00ce1242059c09d049a1cd405180a9892245fc03340a380060cc429280a2814b582468980ba8147000c2658933126e0f642008180813b000c39a8093078a027408b85aa813b000c39a809d07b206042008749126626bc36581a3122d027600184cb13ae26ac3a089cc8127000c39a80930b56025604a89b9136e1ce44d74095812a27ec3a389e8812b1cec3a089e68127000c01083310a4a022e4a289330e76250a042c00b049a1cd41a282c303de0ef41a980850112000c26587350b5602940ce85931ec902260018116810b000c08b8003049a07bc1a8835307fe16ac3698685149e2ce203ec24d0e6a194c248407b80061492039c2c307fe04f4c2b40718006093438b871508f2180c0af400b8016093439a807100db01b40ad4071895625f2036c24d073a1ca441886530ade02ea005c00b095e25f2034c0a900460e7a015c16d196600aa033c0ef073d00ae1c8816d08d602da010c00300f2055200fc323065e0af200ac3bf0585002e4c1898d0e7a1d0439c898912f646844c540078b7e418a001c00b0042001c232800b000e0054010801f023e000c0158783078500ae3c694b71ca1001e01580068043008400f806702923922033c0070016038c01082cd00063e9400a8ea307f202ca00ac00700160054014d23901da0832010c00300423e92012c27122850086166800b25021e3c8e48461000f00547b08015004a001c02f8029001602c400f84770136093400a80030042390491c825f01da017419983cf012a0a3cb488243043e177c119926901ce09240c2402186fa002a003c01500063da423b8015000e390412f8f6b001602c400a80071c8248e40104007802a002c01a801f023e024c003808b0f1500a600580b1003e11dc1268015000604fc0ac8e411ed200a43048f6a809b11b4a898fb2804b000c7b4401f802a002c076801f0016038c01280150016390400f8477009a3d84038815d1ed5013600580b10c62005400580032d7644f47b0802980ce001a012c01f001602c423b8015000648e412f96bb227a3d84010d6a71eb5007e00f800b009a008448a831100490086026890d003e005401083870052245a010c04d004201a4b08892500da002c48c801307ed01b63608f9c80d3005400580030e0e3e642329028809b243423b824d002a249c10e8069122a0e5402685a306c6152c2a483930a1e01b405b828f147a03f2026c477049a0054005815b125201cc026891680e71b4428e83390e760c1a034c21d124e0084486801f08ee093400a851d00e601a41b7838f0586245a039c21d08ee093400a85a30cc60d8c2a583932bfe14341e780b729160fcc3b8406982b6215c49489250e6e1b443498f9d0df20ed4436891723060d04a4d4021801602c400a824d0042013448b840100063f142328fa8809b0324012c2311221008600f8477049a005400587350b460d8c48f825b072600a41f1875b050a02dc2a58aa902460fcc49484730a1e24740c58251051e155420c8bb305a204dc0f3401f801602c423b80150006))) (q (ReplayFast.packedGroup 6 0x20cc148b17161613c457f402f885a000c38c86770b9a1ba412697250156012c7a2847b047607fc0768b38803f014c1cf801f006e024412680b7017200ec1508253049e00fc060802d005e010423a8111196d0106029824d016e00fc05c809b0956092a01dc003003a007c01b803b0266024421696508077000c0298011073e411a01bce410057000c23d803d013e053c011c053049a02dc05c847b007a028404f8253021611d200fc00b0cce3db200ec00b1f3a0074498836d205e007c738837520f240a200fc01f20510076814801d003f11ec03a8f9924720f6c80696a7205d007600180a32051005617e82b48017000c0058015003a00dc132824d0e6a007c884967d00ea006401e80b70162045c0398023027a042424a8bf707fa26dc0ee838120c9008e00187350016005400e803704ca007cb3e824d2212006405b811700e60a1423d814f051e008c17f83c904b20d9c1498ca50a35008e001801d003e002c1329109022e093400c80b7002a00dc39a967d00e611ec033853e803f000c005801d003e005401b814d0a4a0224005826500d2005400e8037049a1cd4248952f0056022a00fc00b003e099439a80690619007e0058015003a00dc12687350c06008c05b83cf003d008e132802300a60984058808304660d9424080ae803f0054005826508f2180c317823b0e6a019c244824d03fe007401b828102164eb4030869d0586007a01bc00304ca01e4022802101fe102c23c8603091210cc667862e8043000c02282cd00ea05cc20a8bf720e1007600e80210016099404d824d00ba075c01b86b500820e6c1ab8204806f1cd4005826503a600ec00a853f0042002c1328735006e52ac1f092470006002c1328021006e52ac92e873503a600ec00e804522ca005402d82e3187e0edc1d391a72a5d00de39a800b04ca074c01d801d22ca00da00ec0210016099400a824d0e6a0124027801d007614fc0f780c915b1013e02480210016099400a824d0e6a074c01d8207019214fa024c0210016099439a89708043002c13280150e6a074c01d8021133d010635a834d07350086001805d001609948b2809b049a1cd41f18021008203241a78079008a0e6c15d82cd187e19ec33f83a704e2146c2448d4c8083000c12683e30e6a002c13281d300ba01a404d9245068e0f840f7826100f201141cd84671a92086c6a886bb0881008639a800b04ca074c01d803f03f6008201dc06900ce1b8cad34021801609948b2801900420d4c00a82310fbd00de001824d016e005402283f1037606d446d81f28043000c12680b7002a026c39a81ef008a0fc40dd81b50042236c8a581f2803f14fc00ac01f0016099400a806d006e459472040378e6a026c005826500ba00540e9803b003e459401b80508077000c196832f063a0ae41ae962d0e2d00de00184010016099400a916500da1cd401b803b05861c5c98a848900820434499403b8016099403480150e6a55dc18640378006002c1328735080200548b2806d049a08643b5814d0a4a24cc01d80c907724c546e88204803f000c036800b003e02c41ba827104ca00548b280370a4a000cad08041800655dc4064037800601b4005801f01620dd42008265002a459439a803705861c5c10c8933262a043424440378006007c058803700da52dc3c987cd001609941ba8401002a1cd43b5803b262a491c38882a30d461a9ca4482da806f000c005801f016209b40368375080209c400a81db006e42bc8618301262a05bc01dc3b3075224ca01bc00b003e02c4036823d06e9007e0058265002a459403686e9049a014c05b8157003e0b340248271006e16440978ce30f6248bc296853109fe122422640378006004403490c4803f002c1328037003e01a403e401f801601b401b803b08021cd4b08801f0b26010200fc0030d76007c1c5812a8083000c00a8037001601b401d84010082131404d803f0172093402980b70496003c39a961102ae013c0d58cf903fe0f34271819a809f037427a8081019226d2020c24d00a602dc0ab83cf007e026c98087fb0f6a06bc06e8081004e063406083368077000c1ba82ce806f00e41268053016e002c03686e9006e0dd4263858d08062d6c13a82ea806f1ba42c8812f0a9e04bcb4d4015800601b40058265049a1cd401b91092cfa01d400c803d002a1c5c05b83cf0162045c8bd957300763da41358f5a807702c4200822c806f000c005826500d21ba401b8055008209f415582d30076131c03882f3009e5102038c48909fe0aa2020c00300aa00dc005826500d201b4374873500e2122427f808500760aa473b8ec70b26004461a8041013902160018e6d1d12164c20084c70a5235e4412407180aa390c005826b1ca10156005826500d200dc042805500da1ba403880b1104e01f202ac0030e6a0154472806d0dd2002c04980f3269a149a049c003023e1cd4058841b00fa0cc4263858d0b562732042c0370072002c132806900da1ba424484ff0126021400182692e160dd2049c03900da1ba40058071010b02c4154807d8006004416a4071800609a41ba94b7269a1e4484287b50362004201bc00300da1ba4005824d0e6a0b3402480ff08161004244803704d241b42c982b1025e06fc02985ab0ad202da01bc00300160994034806d0d220b34036800b0092164c23c84010dd2) (q (ReplayFast.packedGroup 6 0x36006847b04be0c347d2800d2472020c058823300de005c2578f690006003491c8083016208cc0e4804112d5005e000847b06c61dbc573400d80063acc76282f3009600ac00b800d1d1900ae00180011d8a3acc0258ecb0b0a038c162945506661fec0ab87b5035d005e00192391d66012c76280f1024a399a009c001010608cc4b1400780063abc2328ec48003000400b8007005600dc0098667002e02c401980032c7e3eda01bc0130cce000400b8007016200ac019963f02c900ce00b80130cce001c00081931ca230d4232402b8006064c34884cb01da038c48d975f260e1e3c00cd1c908c1001e0018001002e09340c9811701620fe491c805d000e0a248bd910900320f3c05b828f2ae6090c0ca400780ea48e47cc80b101061094119896d0b7a001a00bc0010326005c00ec01d0055005e0098667000600cc00b80ff006e5d7c0b483d8806f000c00b803309960224000800301fe10944e7808d03b260442de974304d21ae48444017800600dc2658033049a014c05b81570172000400b82c7084a00ec4e689cf0083163c0ec403b8002321c150804113ca13d401d40418006109400081a509e225044f683c503b214844fb40178006005c126800100a602dc05c80dd0afe132c0ab82c7055a00ee001975f00ae031a00bc003006e132c000819300760534292890d002e24da01dc003006e132c05c803b04a6543201dc0010076010448981a1125d010601d803300260fd415084af0172021c3b196d306925b6a01dc24d00a602dc08584ad052500de0018033049a014c05b80b90026026c000819307ea1ad417f803700ba010401d82530542011c3af96db029a042c1cb829306ae12a40434047800602e4009824d00a602dc01980010326026c01b82ff008200ec12983f5008e05342928114808f017405c82c70d6a093402980b701360e5c1ab86c5084a021c00785e327924e2425582928083004c1268053016e00cc05c82ff0eba000c0e2800103260fd4b6d8227029900ee00184cb0002064c1fa897f07b20fe448980ad03421d7c49796f3087900debac81b88067002c0008193049a0224019803f00a602dc05c809b058e074c02e802d020e043c8ec80630bc600dc18286b5037205fc1cb4037800600040c983f5101a068427e82830c160f1c4ae81f9061257fcb1281208067014c05b80c10841007e0058e548027000c00580130042109c00083e507fa39547dd847b022e0a2455180751f823dfc7e2825f0a0209ac2e18fc7110e121a009c0030016007c00940318006002c009401f8006002c01080010df63eea009c1171f810006001800b002601140008fa8802f13d44a040018006005c0488013008a0b3404d824d00f20fd433385a90002014c05c80b702e2007c0d98033099600c41128081010e00fc0078449047208ac4e6906d0b0241ba019c091059a09c407f8d4d04c60882018c00300a60fc40a984cb049a02dc0d98171017216a4022809b00f23264018818d063e0d5c59c8aab0d0a0f148f082b2806309340438185001e112200fc0030026000402980450b520fd40e680e9049a02dc0b880b90136326411040018006004c2d48017008a0fd4018816d0002072c636801e8063000c0098667008a3e940018013008a0b3400b82710122236c98387930f9a08c420f82d705460d7c7cf401f8026005c983878f239200c412680dd003e06cc93080b6803f09340668231125a0d5403240178006004c0228017003e07a40c8802180163ea200fc0030016004c0228e310006004c19992390042132c1af836908f60114166807906c6111c007829b0466020c09d82532cfa2b1456381b309e6284a00bc00b0006004c02280791d5e3adc75886670b523e9400b805f07e2397c2c0801f073e3ad200fc33302ae0d7c1518501091617e400f889b1579007e245882b1096157cb3b84d30baa087a00bc00b0006004c0228ead1d6e16a403c8eb11d5e093422484cb2ebe5382009c003046a004c00b8e4108f601d4551811702ba45ec7a28f611ece023c2838f691eb64db47b540179ec2007c019800b046a0dd4a88878f23921e4c3bc803100260dbcb97823108d20f0c00b91bb00d60f5419f8047080a1fbc0bb96b48067002c0018235003e0dd4a88878f0ff24504a2a9049208a1974823401f9ec2007c05c8033058e00ba019c237046900be0018011208d007e0098e41003b11ec01e89a6802708d4001801f003a004c0198f61006e01d491c802f00820124001800b0076410c82440498016414c2ce904c8083002c828859d209500ee9fe934f108500be2bf8003005e413c8238699203100be00180f50a0200ba019c00b0066198c81d4033803e00cc00180378302084a019c47b07b500be01a8187071e2ac2009c0030016007c0179049207600cc263821308f6004c1b14033803e00bc00e80030016414c81d9049098e515410987fd0ff611ec2bd913906c64ff434590511f82118c01993a6805f007c001801d0cce198c0178037208a40cc2189046806f000c00e842d006e08c4b92804b2472020c1044037885a40dc81c86f527fa08c44238795241e390491c8083084a04e2017c6630cce0934374875d006e00bc36d847b006e01647204037800641148198361208d00be00185cd249e2e0c216802f206e40e49fe8231108e1e549078e412472) (ReplayFast.packedGroup 6 0x4008803f000a001c001817e800f001c00f80a28007001c001800d0016005c00c8001003e006c0028011007e5d64057834b013601fc0e99245005a0a0c0838076800b004c004800500e1002600c800f059a09c46a64005802e003c0448b1f002600e40048271000a0b72004c00f003202240044013802e003c64c8071163e4542008c00f0032005c0038013002204bc00a80c7046a3d6c7b48d39058e3daa008c0010006005c0098011003a0e7c017401d8006003c1cf80ba802b005c056800e8027004c00a801b0032005c01040158046004e00c800f296e1e3c3c887f90f6a0054009913700c1004e0448017002601b40228589013d005600a800f0032022400b94b70f2244e400e84c72c8a38b482585c32029005600b80190036003c0098025296e1e443da80f3002a02aa012c00f000e0004044801900720094163807d098e009c00282ee804f001c0008089001e0b1c03e8277054a029c14a40258002000c0128011073e022a012c00f0032022401c80990f2244e426396451c5a0a942e182ee803f032c0064017801a000c1f8400d8036007c03780b5002e007c0378f730032003c00d8017003e01bc07f82cd02c61e4c3e6800d2fa9008e000800300220e7c039401f80360064007800d002e007c16680ff018a008c027822b2b11008e00d8019001e007c0628017004303fc7b0801d801e004c2c7801d012d007e00580030002001c006801b001e006400b8089051e3164067806300f6007c163885d01a1007e007801908de29c426380b2802f002c000801f0046008465e801707da03aa00bc017001e086c034859d0cc6117c6a84023803e008c42d800e8047003c0038271058e008416682e503c60034160401f8032003c00f80211a9a027466382e100de04941ba4021800e000400580c101460224131828e803f00647d28019001e01bc81580b714e1006e048800f8112006c0078e4e8037001c000800b000600f4884824f03d2008c06b80bc801f004c003801f0036003c7568cd9105a201416393c51d69003e005800100c6003c1eb80d909be1a24a588006803701bc06680010016030c010800f004a0284615801b064a025200dc0010032009c040801b007e02fcc0689ce804f002c0008019031a0294013834f084a6034047402580de007c03d82e68043005c0058001000602840338ba50eda0c945d58087147206341a784ef019e2e8a00fc003000200441cf808c803b463404f40198cce005e0038013002e0b1c014802100de02a400c812f031e1e443da809f0b0a00c200cc02100de019200bc017003e48e40644017800e0b1c010806f002e007400f8001005202a4134802501ba021c112800d0152451400c4029800200440424025815209a4010806f00ca004c00c812f231a017a00ec0010039005e00b80070002003c16380210152009402a88df007500960548269001a02a400c87930f9a015a00cd5110041005e00382c700ea0c3200ac58f013d004e0ab800a801b0a8c003400b80060102003c0010171000e0298001801a004c15a80010006001c940878f2392002c03592cb008d002e006837d000f000c0008013056a00340038049006e449c02a4007800e064c01440078002006423d825f000e000c0008013056a003403780512d4e0162001c013056a003400192810f1e001c03791c90002002a003c0010041000e0009239003d00060448013056a003400080031c92004c9d382b5247208cc04180168007001ca2a87ff0f12009401a806f00260ad400694530742118473a92390005004e058801500560e8c003800d04620004009804b1c8201e42d48eb10b0225ac049834f05a1004e118802b001a183c91c805d084a020c009896d01a66092015c00d0c1e000400c847b04be0c3200cc04b006d005600a80190f650056003858f01c6016c0ab8332800f0054006860f004a00cc0718006804b02c4000800c802b003430780b1247210940598233010625b2006c00d002a01d4026802b01c6163c01294550ff61ffc3da878900b65a040ab80430081013603a804b004b199c01b400180020092005c00b0099026e04d824a81a7093404d82228007000c1204077800601da068c003039d03360018188819709340ff40c980163dfa063c003030100460018010818b000c0b740c380065d9205ec24d084102ee0018c74816f000c5d840b58006236a059c00303b102be04d8314815b000c06840ab8006149a054c00b07c9029604d83968147026c11040a18006132a04fc001035902760018d66812b00044d54093800226ba047c001172502360018ec68117000c16a40858016000c876407380064312038c003194501b6001908080d7002c85f406980063512033c001171501960058f6c80c3000c7db405f800206a202dc001035d0166005905280af000416c405580163b02028c00b2035013e001906c8093002c7484047801641d2022c0032025010612680b68077002c76a403780163ada019c00300963aba015c0030016199c03a8ec8802b00340158015001a02c401980e5001a0054019800105623d82019c0030016199c02290bf0666055c0b68ff7046233f200ac0030016003400a8667008a3ea200ac03327a200cc21d80151ec100ce006802b8016000c3338fba801b000c0158fa502620032015cfa500de003400195a11ed1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h72 h74 h85 h98 h104 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7387,(R u1 Z3 1)⟩,⟨Z929,Z4912,Z929,Z929⟩,⟨Z1626,Z5958,Z1626,Z1626⟩,⟨(R u101 Z2734 101),Z6830,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3976 u8 8) u72 72),Z7552,(R Z188 u72 72)⟩,⟨(R u85 Z1125 85),Z5125,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1941 101),(R (R Z6176 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2938 121),Z6947,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z642,Z4700,Z642,Z642⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5387,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z6368,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,Z7076,Z3194,Z3194⟩⟩,⟨⟨Z766,(R (R Z4805 u8 8) u72 72),Z766,Z766⟩,⟨Z1509,(R Z5663 u36 36),Z1509,Z1509⟩,⟨(R u44 Z2436 44),Z6715,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3351,(R (R Z7227 u10 10) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3745,Z7428,(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z4946,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,Z6022,Z1656,Z1656⟩,⟨(R u120 Z2781 120),Z6876,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4032 u8 8) u72 72),Z7655,(R (R Z296 u69 69) u72 72)⟩,⟨Z1147,Z5178,Z1147,Z1147⟩,⟨(R u101 Z1999 101),(R (R Z6210 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2976 121),Z6981,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z673,(R (R Z4745 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1381 91),Z5411,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z6476,Z2341,Z2341⟩,⟨Z3233,(R Z7118 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z789,(R (R Z4840 u8 8) u72 72),Z789,Z789⟩,⟨Z1526,Z5744,Z1526,Z1526⟩,⟨Z2471,(R Z6738 u98 98),Z2471,Z2471⟩,⟨Z3390,(R (R (R Z7251 u10 10) u74 74) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,Z7460,(R u65 Z67 65)⟩,⟨Z1032,(R Z5020 u36 36),Z1032,Z1032⟩,⟨(R Z1788 u36 36),Z6066,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2829 u56 56),(R (R Z6902 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4255,(R Z7754 u98 98),(R u1 Z421 1)⟩,⟨(R u85 Z1187 85),Z5292,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2109 121),Z6272,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7008,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z707,(R (R Z4765 u8 8) u72 72),Z707,Z707⟩,⟨(R u27 Z1401 27),Z5473,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,(R Z6534 u98 98),Z2371,Z2371⟩,⟨Z3274,Z7170,Z3274,Z3274⟩⟩,⟨⟨Z819,(R (R (R Z4862 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨Z1543,(R Z5780 u36 36),Z1543,Z1543⟩,⟨(R u52 Z2557 52),(R (R Z6762 u10 10) u74 74),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3496,(R (R Z7286 u10 10) u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7510,(R u65 Z129 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5066,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6111,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2889 120),Z6923,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u44 Z574 44),Z4592,Z7796,(R u44 Z574 44)⟩,⟨(R u120 Z1231 120),Z5357,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2220 u108 108),(R Z6312 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z742,(R (R Z4787 u8 8) u72 72),Z742,Z742⟩,⟨Z1470,(R Z5546 u36 36),Z1470,Z1470⟩,⟨Z2406,Z6592,Z2406,Z2406⟩,⟨Z3303,(R (R (R Z7192 u10 10) u74 74) u98 98),Z3303,Z3303⟩⟩,⟨⟨Z898,(R (R Z4883 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1580 91),Z5841,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2644 u116 116),Z6794,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3591,(R Z7333 u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7396,(R u1 Z8 1)⟩,⟨Z933,Z4922,Z933,Z933⟩,⟨Z1642,Z5973,Z1642,Z1642⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6843 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3992 u8 8) u72 72),Z7558,(R Z193 u72 72)⟩,⟨(R u85 Z1129 85),Z5141,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1971 37),(R (R Z6185 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),Z6953,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,Z4727,Z647,Z647⟩,⟨Z1344,Z5394,Z1344,Z1344⟩,⟨(R u101 Z2304 101),Z6382,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3201,Z7083,Z3201,Z3201⟩⟩,⟨⟨Z772,(R (R Z4810 u8 8) u72 72),Z772,Z772⟩,⟨Z1513,Z5699,Z1513,Z1513⟩,⟨(R u44 Z2442 44),Z6720,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3359,(R (R Z7233 u10 10) u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,(R Z7434 u98 98),(R u65 Z32 65)⟩,⟨Z1001,Z4957,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6030,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2792 120),Z6883,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4048 u8 8) u72 72),Z7676,(R Z321 u8 8)⟩,⟨Z1158,Z5185,Z1158,Z1158⟩,⟨(R u104 Z2048 104),(R (R Z6224 u10 10) u74 74),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2980 121),Z6989,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,(R (R Z4750 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1385 91),Z5425,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),Z6488,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3257,(R Z7132 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1530,(R Z5756 u36 36),Z1530,Z1530⟩,⟨(R u104 Z2481 104),Z6746,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3449,(R (R (R Z7256 u10 10) u74 74) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,Z7478,(R u1 Z91 1)⟩,⟨(R Z1039 u116 116),Z5026,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1813,Z6082,Z1813,Z1813⟩,⟨(R u120 Z2834 120),(R (R (R Z6907 u10 10) u74 74) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4516 u36 36),(R Z7760 u98 98),(R u27 Z518 27)⟩,⟨Z1193,Z5321,Z1193,Z1193⟩,⟨(R (R Z2164 u98 98) u108 108),Z6285,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z3100 u116 116),Z7026,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z717,(R (R (R Z4774 u8 8) u36 36) u72 72),Z717,Z717⟩,⟨(R u91 Z1422 91),Z5481,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,(R Z6552 u98 98),Z2378,Z2378⟩,⟨Z3283,(R (R Z7176 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1548,Z5793,Z1548,Z1548⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6769 u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3875,Z7520,(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,Z5082,Z1107,Z1107⟩,⟨(R u101 Z1894 101),Z6125,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6930,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z608,Z4624,Z7840,Z608⟩,⟨Z1238,Z5366,Z1238,Z1238⟩,⟨(R u44 Z2227 44),Z6337,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3158,(R (R Z7050 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z750,(R (R Z4791 u8 8) u72 72),Z750,Z750⟩,⟨(R u85 Z1487 85),Z5587,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2412,Z6666,Z2412,Z2412⟩,⟨(R u120 Z3307 120),(R (R Z7199 u10 10) u74 74),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z910,(R (R Z4888 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1590 91),Z5851,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2651 52),Z6800,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3613,(R Z7343 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,Z7402,(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4931,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z5986,Z1646,Z1646⟩,⟨Z2762,Z6850,Z2762,Z2762⟩⟩,⟨⟨Z247,(R (R Z4008 u8 8) u72 72),Z7566,Z247⟩,⟨Z1133,(R Z5149 u36 36),Z1133,Z1133⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6189 u10 10) u74 74),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2946,Z6958,Z2946,Z2946⟩⟩,⟨⟨Z657,(R (R Z4735 u8 8) u72 72),Z657,Z657⟩,⟨Z1355,Z5401,Z1355,Z1355⟩,⟨(R u101 Z2313 101),Z6398,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3205,Z7089,Z3205,Z3205⟩⟩,⟨⟨Z776,(R (R Z4820 u8 8) u72 72),Z776,Z776⟩,⟨Z1517,(R Z5714 u36 36),Z1517,Z1517⟩,⟨Z2451,Z6726,Z2451,Z2451⟩,⟨Z3376,(R (R (R Z7238 u10 10) u74 74) u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7444 u98 98),(R u1 Z36 1)⟩,⟨Z1006,Z4963,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6042,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,Z6889,Z2806,Z2806⟩⟩,⟨⟨Z326,Z4092,(R Z7694 u98 98),Z326⟩,⟨(R u85 Z1175 85),Z5199,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6232 u10 10) u74 74),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6996 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z687,(R (R Z4755 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1390 91),Z5443,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z6500,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3262,Z7139,Z3262,Z3262⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4853 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,(R Z5761 u36 36),Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R (R Z6750 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3470,(R (R Z7263 u10 10) u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7487,(R u1 Z104 1)⟩,⟨(R u85 Z1070 85),Z5035,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 Z1851 104),Z6096,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2840 120),(R (R Z6914 u10 10) u74 74),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4548,Z7782,(R u91 Z548 91)⟩,⟨Z1202,Z5334,Z1202,Z1202⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6301,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z3106 57),Z7034,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z721,(R (R Z4778 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1426 91),Z5489,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2382,(R Z6564 u98 98),Z2382,Z2382⟩,⟨Z3291,(R (R Z7182 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4871 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,Z5800,Z1552,Z1552⟩,⟨(R Z2592 u98 98),Z6778,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3566,Z7304,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3881,(R Z7528 u98 98),(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,Z5090,Z1111,Z1111⟩,⟨(R u101 Z1899 101),Z6148,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2930 121),Z6935,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4652,Z7847,(R (R Z615 u74 74) u108 108)⟩,⟨Z1254,Z5372,Z1254,Z1254⟩,⟨(R u44 Z2235 44),Z6344,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3174,Z7056,Z3174,Z3174⟩⟩,⟨⟨Z755,(R (R Z4796 u8 8) u72 72),Z755,Z755⟩,⟨Z1501,Z5606,Z1501,Z1501⟩,⟨Z2427,Z6702,Z2427,Z2427⟩,⟨Z3313,(R (R Z7204 u10 10) u74 74),Z3313,Z3313⟩⟩,⟨⟨Z918,(R (R Z4893 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1597 91),Z5861,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6805,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3619,(R Z7357 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,Z7409,(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z4941,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,Z6008,Z1652,Z1652⟩,⟨(R (R Z2777 u38 38) u56 56),Z6871,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4020 u8 8) u72 72),(R Z7646 u98 98),(R Z272 u38 38)⟩,⟨Z1138,Z5163,Z1138,Z1138⟩,⟨(R u101 Z1995 101),(R (R (R Z6196 u10 10) u74 74) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2953 57),Z6976,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1377 27),Z5406,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z6458,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3209,(R Z7108 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z781,(R (R Z4826 u8 8) u72 72),Z781,Z781⟩,⟨Z1521,Z5736,Z1521,Z1521⟩,⟨Z2464,(R (R Z6731 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3384,(R (R Z7245 u10 10) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R Z7451 u98 98),(R u1 Z42 1)⟩,⟨Z1021,(R Z5012 u36 36),Z1021,Z1021⟩,⟨(R Z1737 u38 38),Z6056,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2824,Z6896,Z2824,Z2824⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4112,(R Z7735 u98 98),(R (R Z349 u69 69) u72 72)⟩,⟨Z1180,(R Z5268 u36 36),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z6245,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7003,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z700,(R (R Z4760 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1395 27),Z5462,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z6513,Z2362,Z2362⟩,⟨Z3267,Z7161,Z3267,Z3267⟩⟩,⟨⟨Z810,(R (R Z4858 u8 8) u72 72),Z810,Z810⟩,⟨Z1539,(R Z5767 u36 36),Z1539,Z1539⟩,⟨Z2541,(R (R Z6755 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3479,(R (R Z7281 u10 10) u74 74),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,Z7503,(R u65 Z118 65)⟩,⟨(R u85 Z1083 85),Z5041,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1880 37),(R (R Z6102 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2847,Z6918,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z557 91),(R Z4564 u36 36),Z7788,(R u91 Z557 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5349,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨(R u121 Z3136 121),(R (R Z7038 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z726,(R (R Z4783 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1430 91),Z5498,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,Z6580,Z2392,Z2392⟩,⟨(R u120 Z3298 120),(R (R Z7187 u10 10) u74 74),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4876 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1565 27),Z5818,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2601 52),(R Z6783 u98 98),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3574,Z7315,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z181,Z3888,Z7534,Z181⟩,⟨Z1115,Z5106,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6165,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2934 121),Z6941,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5379 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6357,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3181,Z7068,Z3181,Z3181⟩⟩,⟨⟨Z760,(R (R Z4801 u8 8) u72 72),Z760,Z760⟩,⟨Z1505,Z5642,Z1505,Z1505⟩,⟨Z2432,Z6710,Z2432,Z2432⟩,⟨Z3326,(R (R Z7210 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z924,(R (R Z4902 u8 8) u72 72),Z924,Z924⟩,⟨Z1620,Z5910,Z1620,Z1620⟩,⟨(R u37 Z2703 37),Z6824,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3635,Z7365,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7389,(R u1 Z4 1)⟩,⟨Z930,Z4913,Z930,Z930⟩,⟨Z1628,(R (R Z5961 u10 10) u74 74),Z1628,Z1628⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6833,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3980 u8 8) u72 72),Z7554,(R Z189 u72 72)⟩,⟨(R u85 Z1126 85),Z5127,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1958,(R (R Z6177 u10 10) u74 74),Z1958,Z1958⟩,⟨(R u121 Z2939 121),Z6948,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z643,Z4704,Z643,Z643⟩,⟨(R Z1328 u10 10),Z5390,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u37 Z2281 37),Z6377,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3196,Z7077,Z3196,Z3196⟩⟩,⟨⟨Z768,(R (R Z4806 u8 8) u72 72),Z768,Z768⟩,⟨Z1510,Z5674,Z1510,Z1510⟩,⟨Z2438,Z6716,Z2438,Z2438⟩,⟨Z3352,(R (R (R Z7228 u10 10) u74 74) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3746,Z7429,(R u65 Z26 65)⟩,⟨Z985,Z4950,Z985,Z985⟩,⟨Z1657,Z6024,Z1657,Z1657⟩,⟨(R u120 Z2783 120),Z6877,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4039 u8 8) u72 72),Z7657,(R (R Z297 u69 69) u72 72)⟩,⟨Z1148,Z5180,Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R (R Z6212 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2977 121),(R Z6982 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z674,(R (R Z4746 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1382 91),Z5415,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z6482,Z2342,Z2342⟩,⟨Z3234,Z7122,Z3234,Z3234⟩⟩,⟨⟨Z790,(R (R Z4842 u8 8) u72 72),Z790,Z790⟩,⟨Z1527,(R Z5753 u36 36),Z1527,Z1527⟩,⟨(R u104 Z2475 104),Z6742,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3441,(R (R (R Z7252 u10 10) u74 74) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7474,Z88⟩,⟨Z1036,Z5021,Z1036,Z1036⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨(R Z2830 u56 56),(R (R Z6903 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4288,(R Z7756 u98 98),(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z5297,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,Z6273,Z2112,Z2112⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7022,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨Z711,(R (R Z4766 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1402 27),Z5474,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,(R Z6536 u98 98),Z2374,Z2374⟩,⟨Z3276,Z7171,Z3276,Z3276⟩⟩,⟨⟨Z822,(R (R (R Z4863 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1544,Z5789,Z1544,Z1544⟩,⟨Z2560,(R (R Z6763 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3539,(R (R Z7290 u10 10) u74 74),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R Z7512 u98 98),(R u65 Z130 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5075,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6113,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6926,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4596,Z7834,(R u44 Z583 44)⟩,⟨Z1232,Z5360,Z1232,Z1232⟩,⟨(R Z2221 u108 108),Z6314,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3144 121),(R (R Z7044 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,(R (R Z4788 u8 8) u72 72),Z744,Z744⟩,⟨(R u85 Z1475 85),(R Z5548 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2407,Z6598,Z2407,Z2407⟩,⟨(R u120 Z3304 120),(R (R Z7193 u10 10) u74 74),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z906,(R (R Z4884 u8 8) u72 72),Z906,Z906⟩,⟨(R u91 Z1584 91),Z5844,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2645 u116 116),Z6795,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3596,Z7334,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7399,(R u1 Z9 1)⟩,⟨Z934,Z4926,Z934,Z934⟩,⟨Z1643,Z5974,Z1643,Z1643⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6845 u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3996 u8 8) u72 72),Z7559,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1130 85),Z5146,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1972 37),(R (R Z6186 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2943 121),Z6954,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z648,Z4732,Z648,Z648⟩,⟨Z1348,Z5397,Z1348,Z1348⟩,⟨(R u101 Z2307 101),Z6390,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3202,Z7084,Z3202,Z3202⟩⟩,⟨⟨Z773,(R (R Z4811 u8 8) u72 72),Z773,Z773⟩,⟨Z1514,(R Z5708 u36 36),Z1514,Z1514⟩,⟨Z2445,(R Z6721 u98 98),Z2445,Z2445⟩,⟨Z3372,(R (R Z7235 u10 10) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3752,Z7435,(R u65 Z33 65)⟩,⟨(R u52 Z1002 52),Z4958,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6036 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2793 120),(R (R Z6884 u10 10) u74 74),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4080,Z7679,(R Z322 u8 8)⟩,⟨Z1167,Z5190,Z1167,Z1167⟩,⟨(R u120 (R u104 Z2049 104) 120),(R (R Z6225 u10 10) u74 74),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2981 121),Z6990,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,(R (R Z4751 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1387 91),Z5431,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),Z6489,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3258,(R Z7134 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4850 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1532,(R Z5758 u36 36),Z1532,Z1532⟩,⟨(R Z2484 u108 108),Z6747,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3456,(R (R Z7259 u10 10) u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,Z7480,(R u1 Z92 1)⟩,⟨(R Z1040 u116 116),Z5029,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1814,Z6084,Z1814,Z1814⟩,⟨(R u120 Z2836 120),(R (R Z6908 u10 10) u74 74),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4520,(R Z7762 u98 98),(R u91 Z541 91)⟩,⟨Z1194,Z5322,Z1194,Z1194⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6289,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R Z3101 u108 108),Z7028,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4775 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1423 91),Z5482,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,(R Z6558 u98 98),Z2379,Z2379⟩,⟨(R Z3285 u56 56),(R (R Z7177 u10 10) u74 74),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4868 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1549,Z5796,Z1549,Z1549⟩,⟨(R Z2589 u116 116),Z6773,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3547,Z7296,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3876,(R Z7522 u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z5083,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z6127,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6931,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R Z612 u74 74),Z4628,Z7841,(R Z612 u74 74)⟩,⟨(R u120 Z1240 120),Z5367,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u44 Z2229 44),Z6338,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3166,(R (R Z7051 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z751,(R (R Z4792 u8 8) u72 72),Z751,Z751⟩,⟨(R u85 Z1493 85),Z5591,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2415,Z6672,Z2415,Z2415⟩,⟨(R u120 Z3308 120),(R (R Z7200 u10 10) u74 74),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z911,(R (R Z4889 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1591 91),Z5852,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2656 52),Z6801,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,Z7405,(R u1 Z16 1)⟩,⟨(R u91 Z964 91),Z4937,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,(R Z5990 u98 98),Z1648,Z1648⟩,⟨Z2771,Z6853,Z2771,Z2771⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4011 u8 8) u36 36) u72 72),(R Z7633 u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z1134,(R Z5150 u36 36),Z1134,Z1134⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6190 u10 10) u74 74),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2947 57),Z6971,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,(R (R Z4736 u8 8) u72 72),Z660,Z660⟩,⟨(R Z1356 u74 74),Z5402,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2316 101),Z6449,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3206,Z7092,Z3206,Z3206⟩⟩,⟨⟨Z777,(R (R Z4821 u8 8) u72 72),Z777,Z777⟩,⟨Z1518,Z5719,Z1518,Z1518⟩,⟨(R u44 Z2454 44),Z6728,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3378,(R (R Z7239 u10 10) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R Z7447 u98 98),(R u1 Z38 1)⟩,⟨(R u52 Z1008 52),Z5005,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6044,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2817,(R Z6891 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z346,Z4096,(R Z7696 u98 98),Z346⟩,⟨(R u85 Z1176 85),Z5201,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u57 Z2074 57),Z6233,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6998 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z691,(R (R Z4757 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1391 91),Z5448,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,Z6509,Z2356,Z2356⟩,⟨Z3263,Z7144,Z3263,Z3263⟩⟩,⟨⟨Z804,(R (R Z4854 u8 8) u72 72),Z804,Z804⟩,⟨Z1536,(R Z5762 u36 36),Z1536,Z1536⟩,⟨(R u121 Z2525 121),(R (R Z6752 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3471,(R (R Z7264 u10 10) u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,Z7488,(R u65 Z115 65)⟩,⟨(R u85 Z1072 85),Z5036,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6098,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u120 Z2841 120),(R (R Z6915 u10 10) u74 74),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4552,Z7784,(R u91 Z550 91)⟩,⟨Z1206,Z5340,Z1206,Z1206⟩,⟨Z2170,Z6303,Z2170,Z2170⟩,⟨(R u57 Z3112 57),Z7035,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4779 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1427 91),Z5491,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2385,(R Z6566 u98 98),Z2385,Z2385⟩,⟨(R u120 Z3292 120),(R (R Z7183 u10 10) u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4873 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1554 27),Z5805,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6779,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3569,Z7308,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z175,Z3882,(R Z7529 u98 98),Z175⟩,⟨Z1112,Z5091,Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z6151,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2931 121),(R Z6936 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4656,Z7848,(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5373 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2236 44),Z6345,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3175,(R Z7058 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z757,(R (R Z4797 u8 8) u72 72),Z757,Z757⟩,⟨Z1502,Z5632,Z1502,Z1502⟩,⟨Z2429,Z6704,Z2429,Z2429⟩,⟨Z3317,(R (R (R Z7205 u10 10) u74 74) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z920,(R (R Z4895 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1598 91),Z5862,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R Z6819 u98 98),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3620,(R Z7359 u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7410,(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z4943,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z6010,Z1653,Z1653⟩,⟨(R Z2778 u38 38),Z6872,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z290,(R (R Z4023 u8 8) u72 72),(R Z7647 u98 98),Z290⟩,⟨Z1139,Z5175,Z1139,Z1139⟩,⟨(R u101 Z1996 101),(R (R Z6197 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2973 121),Z6977,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4742 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1378 91),Z5407,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,Z6460,Z2325,Z2325⟩,⟨Z3210,Z7112,Z3210,Z3210⟩⟩,⟨⟨Z783,(R (R Z4827 u8 8) u72 72),Z783,Z783⟩,⟨Z1523,Z5737,Z1523,Z1523⟩,⟨Z2465,Z6734,Z2465,Z2465⟩,⟨Z3385,(R (R Z7246 u10 10) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R Z7452 u98 98),(R u1 Z45 1)⟩,⟨Z1026,(R Z5013 u36 36),Z1026,Z1026⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨Z2826,Z6898,Z2826,Z2826⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4128,(R Z7736 u98 98),(R (R Z350 u69 69) u72 72)⟩,⟨Z1182,Z5279,Z1182,Z1182⟩,⟨(R u121 Z2100 121),Z6249,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7004,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z701,(R (R Z4761 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1397 27),Z5463,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2365,Z6525,Z2365,Z2365⟩,⟨Z3268,Z7162,Z3268,Z3268⟩⟩,⟨⟨Z813,(R (R (R Z4859 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨Z1540,(R Z5771 u36 36),Z1540,Z1540⟩,⟨(R u52 Z2542 52),(R (R Z6758 u10 10) u74 74),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3489,(R (R Z7282 u10 10) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,Z7506,(R u65 Z125 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5044,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1883 37),(R (R Z6103 u10 10) u74 74),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2858,Z6920,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z558 91),(R Z4580 u36 36),Z7790,(R u91 Z558 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5350,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2214,Z6308,Z2214,Z2214⟩,⟨(R u121 Z3137 121),(R (R Z7039 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z728,(R (R Z4784 u8 8) u72 72),Z728,Z728⟩,⟨Z1446,Z5500,Z1446,Z1446⟩,⟨Z2401,Z6582,Z2401,Z2401⟩,⟨(R u120 Z3299 120),(R (R Z7188 u10 10) u74 74),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z883,(R (R Z4878 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1566 27),Z5820,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z6787,Z2639,Z2639⟩,⟨Z3575,Z7317,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z182,Z3891,Z7536,Z182⟩,⟨(R u85 Z1122 85),Z5115,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6167,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2935 121),Z6943,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,Z4672,Z622,Z622⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5382,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6358,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3184,Z7070,Z3184,Z3184⟩⟩,⟨⟨Z761,(R (R Z4802 u8 8) u72 72),Z761,Z761⟩,⟨Z1506,Z5644,Z1506,Z1506⟩,⟨Z2433,Z6712,Z2433,Z2433⟩,⟨Z3327,(R (R Z7212 u10 10) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z925,(R (R Z4903 u8 8) u72 72),Z925,Z925⟩,⟨Z1621,Z5942,Z1621,Z1621⟩,⟨(R u37 Z2712 37),Z6826,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3637,Z7367,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7390,(R u1 Z5 1)⟩,⟨Z931,Z4914,Z931,Z931⟩,⟨Z1629,(R (R Z5962 u10 10) u74 74),Z1629,Z1629⟩,⟨(R u101 Z2738 101),Z6837,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z3988 u8 8) u72 72),Z7555,(R Z190 u72 72)⟩,⟨(R u85 Z1127 85),Z5132,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1969 37),(R (R Z6178 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2940 121),(R Z6949 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z644,Z4723,Z644,Z644⟩,⟨Z1329,Z5391,Z1329,Z1329⟩,⟨(R u37 Z2285 37),Z6378,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3198,Z7079,Z3198,Z3198⟩⟩,⟨⟨Z770,(R (R Z4807 u8 8) u72 72),Z770,Z770⟩,⟨Z1511,Z5677,Z1511,Z1511⟩,⟨Z2439,Z6717,Z2439,Z2439⟩,⟨Z3353,(R (R Z7229 u10 10) u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3747,Z7431,(R u65 Z27 65)⟩,⟨Z989,Z4951,Z989,Z989⟩,⟨Z1658,Z6026,Z1658,Z1658⟩,⟨Z2784,Z6881,Z2784,Z2784⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4040 u8 8) u72 72),Z7673,(R Z298 u69 69)⟩,⟨Z1155,Z5181,Z1155,Z1155⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z6221 u10 10) u74 74),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2978 121),Z6983,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z675,(R (R Z4748 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1383 91),Z5417,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z6484,Z2345,Z2345⟩,⟨Z3245,(R Z7128 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z793,(R (R Z4846 u8 8) u72 72),Z793,Z793⟩,⟨Z1528,(R Z5754 u36 36),Z1528,Z1528⟩,⟨(R u104 Z2476 104),Z6743,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3443,(R (R (R Z7254 u10 10) u74 74) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,Z7476,(R u1 Z89 1)⟩,⟨(R Z1037 u116 116),Z5022,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1800,Z6078,Z1800,Z1800⟩,⟨(R Z2831 u56 56),(R (R Z6905 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4308,(R Z7757 u98 98),(R u65 Z450 65)⟩,⟨(R u85 Z1189 85),Z5318,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,Z6276,Z2117,Z2117⟩,⟨Z3091,Z7024,Z3091,Z3091⟩⟩,⟨⟨Z712,(R (R Z4767 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1404 27),Z5475,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2376,(R Z6548 u98 98),Z2376,Z2376⟩,⟨Z3277,(R (R Z7173 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1546,Z5790,Z1546,Z1546⟩,⟨Z2574,Z6764,Z2574,Z2574⟩,⟨Z3543,(R (R Z7291 u10 10) u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7516,Z141⟩,⟨Z1095,Z5076,Z1095,Z1095⟩,⟨(R u101 Z1891 101),Z6114,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6927,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4600,Z7835,(R u44 Z585 44)⟩,⟨(R u120 Z1234 120),Z5361,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u44 Z2224 44),Z6325,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3149 121),(R (R Z7047 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z747,(R (R (R Z4789 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨(R u85 Z1481 85),Z5552,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2409,Z6654,Z2409,Z2409⟩,⟨(R u120 Z3305 120),(R (R Z7196 u10 10) u74 74),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z907,(R (R Z4886 u8 8) u72 72),Z907,Z907⟩,⟨(R u91 Z1585 91),Z5845,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,(R Z6796 u98 98),Z2646,Z2646⟩,⟨Z3602,Z7337,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3661,Z7400,(R u1 Z10 1)⟩,⟨Z935,(R Z4927 u36 36),Z935,Z935⟩,⟨Z1644,Z5975,Z1644,Z1644⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6846 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4000 u8 8) u72 72),Z7560,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1131 85),Z5147,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1973 37),(R (R Z6187 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z654,(R (R Z4733 u8 8) u72 72),Z654,Z654⟩,⟨Z1351,Z5398,Z1351,Z1351⟩,⟨(R u101 Z2310 101),Z6392,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3203,(R Z7085 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z774,(R (R Z4812 u8 8) u72 72),Z774,Z774⟩,⟨Z1515,(R Z5709 u36 36),Z1515,Z1515⟩,⟨(R u44 Z2447 44),Z6722,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3373,(R (R Z7236 u10 10) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3753,Z7438,(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z1004 52),Z4959,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6038,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2794 120),Z6885,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4084 u36 36),(R Z7688 u98 98),(R Z323 u8 8)⟩,⟨Z1168,Z5191,Z1168,Z1168⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z6226 u10 10) u74 74),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2982 121),(R Z6992 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z685,(R (R Z4752 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1388 91),Z5432,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R Z6494 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3259,(R Z7135 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4851 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,(R Z5759 u36 36),Z1533,Z1533⟩,⟨(R u57 Z2499 57),(R (R Z6748 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3463,(R (R Z7260 u10 10) u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,Z7481,(R u1 Z101 1)⟩,⟨(R Z1041 u116 116),Z5030,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨(R u120 Z2837 120),(R (R Z6911 u10 10) u74 74),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4528,(R Z7766 u98 98),(R u91 Z544 91)⟩,⟨Z1199,Z5324,Z1199,Z1199⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6293,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7029,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4776 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1424 91),Z5485,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,(R Z6560 u98 98),Z2380,Z2380⟩,⟨(R Z3289 u56 56),(R (R (R Z7178 u10 10) u74 74) u98 98),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4869 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1550,Z5797,Z1550,Z1550⟩,⟨(R (R Z2590 u98 98) u116 116),Z6774,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3550,(R Z7297 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z7525 u98 98),(R Z165 u36 36)⟩,⟨Z1109,Z5085,Z1109,Z1109⟩,⟨(R u101 Z1896 101),(R Z6130 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 (R Z2907 u116 116) 120),Z6932,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4632,Z7842,(R (R Z613 u74 74) u108 108)⟩,⟨(R u120 Z1242 120),Z5370,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u44 Z2230 44),Z6340,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3172,(R (R Z7052 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z752,(R (R Z4793 u8 8) u72 72),Z752,Z752⟩,⟨Z1496,Z5596,Z1496,Z1496⟩,⟨Z2421,Z6680,Z2421,Z2421⟩,⟨Z3309,(R (R Z7201 u10 10) u74 74),Z3309,Z3309⟩⟩,⟨⟨Z913,(R (R Z4891 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1592 91),Z5854,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2662 52),Z6803,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3615,(R Z7353 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,Z7406,(R u1 Z17 1)⟩,⟨(R u91 Z967 91),Z4939,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,Z5994,Z1649,Z1649⟩,⟨(R (R Z2774 u38 38) u56 56),Z6855,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7640,(R (R Z270 u8 8) u38 38)⟩,⟨Z1135,(R Z5151 u36 36),Z1135,Z1135⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6192 u10 10) u74 74),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2950 57),(R Z6972 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4738 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1357 u74 74),Z5403,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2317 101),Z6450,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3207,Z7093,Z3207,Z3207⟩⟩,⟨⟨Z778,(R (R Z4823 u8 8) u72 72),Z778,Z778⟩,⟨Z1519,Z5732,Z1519,Z1519⟩,⟨(R Z2459 u40 40),Z6729,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3380,(R (R Z7242 u10 10) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R Z7448 u98 98),(R u1 Z39 1)⟩,⟨Z1016,Z5010,Z1016,Z1016⟩,⟨(R (R Z1734 u36 36) u38 38),Z6046,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2821,Z6892,Z2821,Z2821⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4100,Z7718,(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),Z5202,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2086,Z6237,Z2086,Z2086⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6999 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1392 91),Z5452,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2359,Z6510,Z2359,Z2359⟩,⟨Z3264,Z7158,Z3264,Z3264⟩⟩,⟨⟨Z806,(R (R Z4856 u8 8) u72 72),Z806,Z806⟩,⟨Z1537,(R Z5763 u36 36),Z1537,Z1537⟩,⟨(R u121 Z2529 121),(R (R Z6753 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3472,(R (R Z7278 u10 10) u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,Z7501,(R u65 Z116 65)⟩,⟨(R u85 Z1077 85),Z5039,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1878 37),Z6100,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2842 120),(R (R Z6916 u10 10) u74 74),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4556 u36 36),Z7785,(R u91 Z554 91)⟩,⟨Z1212,Z5341,Z1212,Z1212⟩,⟨(R u44 Z2171 44),Z6304,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z3118 57),Z7036,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4781 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1428 91),Z5494,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,(R Z6568 u98 98),Z2388,Z2388⟩,⟨Z3294,(R (R Z7185 u10 10) u74 74),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4874 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z5806,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z6781,Z2594,Z2594⟩,⟨Z3570,(R Z7310 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z176,Z3883,(R Z7530 u98 98),Z176⟩,⟨Z1113,Z5093,Z1113,Z1113⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6158,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2932 121),Z6937,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4664,Z7852,(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5376 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2239 44),Z6353,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3178,Z7062,Z3178,Z3178⟩⟩,⟨⟨Z758,(R (R Z4798 u8 8) u72 72),Z758,Z758⟩,⟨Z1503,Z5636,Z1503,Z1503⟩,⟨Z2430,Z6706,Z2430,Z2430⟩,⟨Z3321,(R (R Z7206 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z921,(R (R Z4897 u8 8) u72 72),Z921,Z921⟩,⟨Z1606,Z5890,Z1606,Z1606⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6820,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3632,(R Z7360 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R Z7424 u98 98),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z4944,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R (R Z2779 u38 38) u56 56),Z6873,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4024 u8 8) u72 72),(R Z7649 u98 98),(R (R Z294 u69 69) u72 72)⟩,⟨Z1140,Z5176,Z1140,Z1140⟩,⟨(R u101 Z1997 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2974 121),Z6979,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4743 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1379 91),Z5409,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z6469,Z2329,Z2329⟩,⟨Z3211,Z7113,Z3211,Z3211⟩⟩,⟨⟨Z784,(R (R Z4836 u8 8) u72 72),Z784,Z784⟩,⟨Z1524,Z5741,Z1524,Z1524⟩,⟨(R u104 Z2469 104),Z6736,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3386,(R (R Z7247 u10 10) u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7456,(R u65 Z62 65)⟩,⟨Z1027,(R Z5014 u36 36),Z1027,Z1027⟩,⟨(R Z1786 u36 36),(R Z6062 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2827 u56 56),Z6900,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z4156,(R Z7738 u98 98),(R Z352 u69 69)⟩,⟨Z1184,Z5282,Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R Z6256 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3052,Z7006,Z3052,Z3052⟩⟩,⟨⟨Z705,(R (R Z4762 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1398 27),(R Z5467 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6526,Z2367,Z2367⟩,⟨Z3270,Z7164,Z3270,Z3270⟩⟩,⟨⟨Z815,(R (R (R Z4860 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1541,(R Z5774 u36 36),Z1541,Z1541⟩,⟨(R u52 Z2553 52),(R (R Z6759 u10 10) u74 74),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3491,(R (R Z7284 u10 10) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,Z7507,(R u65 Z126 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5056,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R (R Z6104 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2887 120),Z6921,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z565,(R Z4583 u36 36),Z7794,Z565⟩,⟨(R (R Z1227 u8 8) u56 56),Z5352,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),(R Z6309 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3138 121),(R (R Z7041 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z733,(R (R Z4785 u8 8) u72 72),Z733,Z733⟩,⟨Z1447,Z5502,Z1447,Z1447⟩,⟨Z2403,Z6584,Z2403,Z2403⟩,⟨(R u120 Z3301 120),(R (R Z7190 u10 10) u74 74),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z894,(R (R Z4880 u8 8) u72 72),Z894,Z894⟩,⟨(R u27 Z1571 27),Z5822,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2641 u116 116),Z6788,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3579,Z7318,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z183,Z3892,Z7537,Z183⟩,⟨(R u85 Z1123 85),Z5116,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1939 101),(R (R Z6169 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2936 121),Z6944,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,Z4684,Z639,Z639⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5383,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6362 u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3192,Z7071,Z3192,Z3192⟩⟩,⟨⟨Z764,(R (R (R Z4803 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1507,Z5656,Z1507,Z1507⟩,⟨Z2434,Z6713,Z2434,Z2434⟩,⟨Z3339,(R (R Z7213 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨Z926,Z4904,Z926,Z926⟩,⟨Z1622,Z5954,Z1622,Z1622⟩,⟨(R u37 Z2714 37),Z6827,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3639,Z7369,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7395,(R u1 Z7 1)⟩,⟨Z932,Z4918,Z932,Z932⟩,⟨Z1635,(R (R Z5964 u10 10) u74 74),Z1635,Z1635⟩,⟨(R u101 Z2740 101),(R Z6842 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3989 u8 8) u72 72),Z7556,(R Z192 u72 72)⟩,⟨(R u85 Z1128 85),Z5136,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1970 37),(R (R Z6180 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2941 121),Z6950,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,Z4724,Z645,Z645⟩,⟨(R Z1330 u10 10),Z5392,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2291 37),Z6381,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3200,Z7080,Z3200,Z3200⟩⟩,⟨⟨Z771,(R (R Z4808 u8 8) u72 72),Z771,Z771⟩,⟨Z1512,Z5691,Z1512,Z1512⟩,⟨(R u44 Z2441 44),Z6719,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3357,(R (R Z7232 u10 10) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,Z7432,(R u65 Z31 65)⟩,⟨Z995,Z4955,Z995,Z995⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6028,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2790 120),Z6882,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z300,(R (R Z4044 u8 8) u72 72),Z7675,Z300⟩,⟨Z1157,Z5184,Z1157,Z1157⟩,⟨(R u120 (R u104 Z2045 104) 120),(R (R Z6222 u10 10) u74 74),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2979 121),Z6986,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,(R (R Z4749 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1384 91),(R Z5421 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,Z6486,Z2348,Z2348⟩,⟨Z3247,(R Z7131 u98 98),Z3247,Z3247⟩⟩,⟨⟨Z796,(R (R Z4847 u8 8) u72 72),Z796,Z796⟩,⟨Z1529,(R Z5755 u36 36),Z1529,Z1529⟩,⟨Z2477,Z6745,Z2477,Z2477⟩,⟨Z3446,(R (R (R Z7255 u10 10) u74 74) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,Z7477,(R u1 Z90 1)⟩,⟨(R Z1038 u116 116),Z5023,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨Z2832,(R (R Z6906 u10 10) u74 74),Z2832,Z2832⟩⟩,⟨⟨(R Z455 u74 74),Z4328,(R Z7758 u98 98),(R Z455 u74 74)⟩,⟨(R u85 Z1190 85),Z5320,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2128 44),Z6284,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7025,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z713,(R (R Z4773 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1421 91),Z5478,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,(R Z6550 u98 98),Z2377,Z2377⟩,⟨Z3280,(R (R Z7174 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1547,Z5791,Z1547,Z1547⟩,⟨Z2585,Z6767,Z2585,Z2585⟩,⟨Z3545,(R (R Z7292 u10 10) u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3873,Z7519,(R Z162 u8 8)⟩,⟨Z1106,Z5077,Z1106,Z1106⟩,⟨(R u101 Z1892 101),Z6115,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6929,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z596,Z4612,Z7836,Z596⟩,⟨(R u120 Z1236 120),(R Z5363 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u44 Z2226 44),Z6332,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3150 121),(R (R Z7048 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z749,(R (R Z4790 u8 8) u72 72),Z749,Z749⟩,⟨(R u85 Z1482 85),Z5553,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2411,Z6664,Z2411,Z2411⟩,⟨Z3306,(R (R Z7197 u10 10) u74 74),Z3306,Z3306⟩⟩,⟨⟨Z908,(R (R Z4887 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1586 91),Z5850,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2649 52),Z6797,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3603,Z7340,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R Z7401 u98 98),(R u1 Z13 1)⟩,⟨(R u27 Z941 27),Z4930,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,Z5982,Z1645,Z1645⟩,⟨Z2753,(R Z6847 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4004 u8 8) u72 72),Z7564,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1132,(R Z5148 u36 36),Z1132,Z1132⟩,⟨(R u37 Z1974 37),(R (R Z6188 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z656,(R (R Z4734 u8 8) u72 72),Z656,Z656⟩,⟨(R Z1354 u74 74),Z5400,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2311 101),Z6394,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3204,Z7086,Z3204,Z3204⟩⟩,⟨⟨Z775,(R (R Z4819 u8 8) u72 72),Z775,Z775⟩,⟨Z1516,(R Z5710 u36 36),Z1516,Z1516⟩,⟨(R u44 Z2448 44),Z6725,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3375,(R (R Z7237 u10 10) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7442,Z35⟩,⟨(R u52 Z1005 52),Z4960,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6040,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,Z6887,Z2804,Z2804⟩⟩,⟨⟨(R Z324 u8 8),Z4088,(R Z7691 u98 98),(R Z324 u8 8)⟩,⟨(R Z1169 u21 21),Z5192,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6229 u10 10) u74 74),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z2999,(R Z6995 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z686,(R (R Z4753 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1389 91),Z5441,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),Z6498,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3260,(R Z7136 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4852 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1534,(R Z5760 u36 36),Z1534,Z1534⟩,⟨(R u121 Z2516 121),(R (R Z6749 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3469,(R (R Z7262 u10 10) u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3822,Z7486,(R u1 Z103 1)⟩,⟨(R u85 Z1069 85),Z5033,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1817,Z6094,Z1817,Z1817⟩,⟨(R u120 Z2839 120),(R (R Z6912 u10 10) u74 74),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4544,(R Z7768 u98 98),(R u91 Z546 91)⟩,⟨Z1201,Z5326,Z1201,Z1201⟩,⟨(R (R Z2168 u74 74) u98 98),Z6294,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7030,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4777 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1425 91),Z5488,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2381,(R Z6562 u98 98),Z2381,Z2381⟩,⟨(R Z3290 u56 56),(R (R Z7179 u10 10) u74 74),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z852 u21 21),(R (R Z4870 u8 8) u72 72),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1551,Z5799,Z1551,Z1551⟩,⟨(R (R Z2591 u98 98) u116 116),Z6777,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3551,Z7301,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3880,(R Z7526 u98 98),(R (R Z166 u8 8) u36 36)⟩,⟨Z1110,Z5089,Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z6134,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2929 57),Z6934,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4640,Z7846,(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1248 u72 72),Z5371,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2233 44),Z6342,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3173,Z7053,Z3173,Z3173⟩⟩,⟨⟨Z754,(R (R Z4794 u8 8) u72 72),Z754,Z754⟩,⟨Z1500,Z5601,Z1500,Z1500⟩,⟨Z2424,Z6688,Z2424,Z2424⟩,⟨(R u120 Z3310 120),(R (R Z7203 u10 10) u74 74),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z914,(R (R Z4892 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1596 91),Z5860,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z6804,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3616,(R Z7356 u98 98),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7408,(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z4940,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z6006,Z1651,Z1651⟩,⟨(R (R Z2776 u38 38) u56 56),Z6869,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4016 u8 8) u72 72),(R Z7643 u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z1137,Z5158,Z1137,Z1137⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R (R Z6194 u10 10) u74 74) u98 98),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2952 57),Z6973,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4740 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1358 u74 74),Z5405,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2320 101),(R Z6454 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3208,Z7094,Z3208,Z3208⟩⟩,⟨⟨Z780,(R (R Z4825 u8 8) u72 72),Z780,Z780⟩,⟨Z1520,Z5735,Z1520,Z1520⟩,⟨(R u104 Z2463 104),Z6730,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3382,(R (R Z7243 u10 10) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7450 u98 98),(R u1 Z41 1)⟩,⟨Z1018,Z5011,Z1018,Z1018⟩,⟨(R (R Z1735 u36 36) u38 38),Z6054,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2823,Z6895,Z2823,Z2823⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4104,Z7721,(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z5261,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2093 121),Z6238,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7000 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z699,(R (R Z4759 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1393 91),Z5458,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,Z6512,Z2361,Z2361⟩,⟨Z3265,Z7160,Z3265,Z3265⟩⟩,⟨⟨Z809,(R (R Z4857 u8 8) u72 72),Z809,Z809⟩,⟨Z1538,(R Z5765 u36 36),Z1538,Z1538⟩,⟨Z2537,(R (R (R Z6754 u10 10) u74 74) u98 98),Z2537,Z2537⟩,⟨Z3475,(R (R Z7280 u10 10) u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3833,(R Z7502 u98 98),(R u65 Z117 65)⟩,⟨(R u85 Z1081 85),Z5040,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z1879 37),(R (R Z6101 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2845,Z6917,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z555 91),(R Z4560 u36 36),Z7786,(R u91 Z555 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5346,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2175 44),Z6305,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z3132 121),(R (R Z7037 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,(R (R Z4782 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1429 91),Z5496,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z6578,Z2389,Z2389⟩,⟨(R u120 Z3295 120),(R (R Z7186 u10 10) u74 74),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4875 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1560 27),Z5817,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2600 52),Z6782,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z177,Z3886,Z7533,Z177⟩,⟨Z1114,Z5100,Z1114,Z1114⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6162,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 Z2933 121),Z6940,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,Z4667,Z618,Z618⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5377 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2242 44),Z6354,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3180,Z7067,Z3180,Z3180⟩⟩,⟨⟨Z759,(R (R Z4800 u8 8) u72 72),Z759,Z759⟩,⟨Z1504,Z5640,Z1504,Z1504⟩,⟨Z2431,Z6708,Z2431,Z2431⟩,⟨Z3322,(R (R Z7209 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨Z922,(R (R Z4901 u8 8) u72 72),Z922,Z922⟩,⟨Z1614,Z5894,Z1614,Z1614⟩,⟨Z2700,Z6823,Z2700,Z2700⟩,⟨Z3633,(R Z7361 u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,Z7425,(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z4945,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z6018,Z1655,Z1655⟩,⟨(R u120 Z2780 120),Z6875,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4028 u8 8) u72 72),Z7654,(R (R Z295 u69 69) u72 72)⟩,⟨Z1141,Z5177,Z1141,Z1141⟩,⟨(R u101 Z1998 101),(R (R Z6209 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2975 121),Z6980,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z671,(R (R Z4744 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1380 91),Z5410,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3219,Z7115,Z3219,Z3219⟩⟩,⟨⟨Z787,(R (R Z4838 u8 8) u72 72),Z787,Z787⟩,⟨Z1525,Z5742,Z1525,Z1525⟩,⟨(R u104 Z2470 104),Z6737,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3388,(R (R (R Z7248 u10 10) u74 74) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,Z7458,(R u65 Z64 65)⟩,⟨Z1029,(R Z5018 u36 36),Z1029,Z1029⟩,⟨(R Z1787 u36 36),(R Z6064 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2828 u56 56),(R (R Z6901 u10 10) u74 74),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z406,Z4180,(R Z7740 u98 98),Z406⟩,⟨(R u85 Z1186 85),Z5286,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2106 121),Z6269,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7007,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z706,(R (R Z4763 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1400 27),(R Z5468 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2368,Z6528,Z2368,Z2368⟩,⟨Z3271,Z7166,Z3271,Z3271⟩⟩,⟨⟨Z816,(R (R (R Z4861 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨Z1542,(R Z5776 u36 36),Z1542,Z1542⟩,⟨(R u52 Z2554 52),(R (R Z6761 u10 10) u74 74),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3495,(R (R Z7285 u10 10) u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7509,(R u65 Z127 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5062,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6105,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z6922 u98 98),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z570,(R Z4584 u36 36),Z7795,Z570⟩,⟨Z1228,Z5354,Z1228,Z1228⟩,⟨(R Z2219 u108 108),(R Z6310 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3142 121),(R (R Z7042 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z739,(R (R Z4786 u8 8) u72 72),Z739,Z739⟩,⟨(R Z1469 u21 21),(R Z5545 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2404,Z6590,Z2404,Z2404⟩,⟨Z3302,(R (R Z7191 u10 10) u74 74),Z3302,Z3302⟩⟩,⟨⟨Z896,(R (R Z4882 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1572 27),Z5840,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u116 116),Z6790,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3589,Z7319,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z187,(R (R Z3975 u8 8) u72 72),Z7538,Z187⟩,⟨(R u85 Z1124 85),Z5121,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1940 101),(R (R Z6172 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2937 121),Z6945,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z640,Z4688,Z640,Z640⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5384,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,Z6366,Z2276,Z2276⟩,⟨Z3193,(R Z7072 u98 98),Z3193,Z3193⟩⟩,⟨⟨Z765,(R (R Z4804 u8 8) u72 72),Z765,Z765⟩,⟨Z1508,Z5661,Z1508,Z1508⟩,⟨Z2435,(R (R Z6714 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3341,(R (R Z7214 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z928,Z4910,Z928,Z928⟩,⟨Z1623,Z5956,Z1623,Z1623⟩,⟨(R u101 Z2732 101),(R Z6829 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3641,Z7385,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
