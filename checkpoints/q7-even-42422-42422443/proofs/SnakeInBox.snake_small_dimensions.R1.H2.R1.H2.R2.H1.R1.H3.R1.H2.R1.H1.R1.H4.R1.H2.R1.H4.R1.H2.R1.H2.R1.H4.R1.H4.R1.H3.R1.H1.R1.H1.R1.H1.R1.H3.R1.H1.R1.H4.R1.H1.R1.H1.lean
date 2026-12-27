import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s30075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 1035951072684589152) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 7084387492795500675124) (lf 16040714383) (lf 16040714383)) (node (lf 16040960235) (lf 90170288537626) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3391845) (lf 1269899) (lf 1269899)) (node (lf 12416622761) (lf 1080987066072563736) (lf 12416622761) (lf 12416622761)) (node (lf 1549291054145634328) (lf 8265105231896812109908) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 132507057856721) (lf 140753461313646) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404369013426366930962) (lf 878288799225069596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401632412) (lf 1080989265364287516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 122610245099679) (lf 90169349013516) (lf 122610245099679) (lf 122610245099679)) (lf 16846250171)) (node (node (lf 95119098552453) (lf 1116999921649516590) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514274869385) (lf 9298113868637915480104) (lf 110514274869385) (lf 110514274869385)) (node (lf 134706081079493) (lf 8117504219226196017166) (lf 134706081079493) (lf 134706081079493)) (lf 70926889590849))) (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1135033563021803622) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353737) (lf 1144024268998164538) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127639725) (lf 114360215797796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1216014783430770703) (lf 3162479) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 104466222637210) (lf 9297915703657241051164) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846119067) (lf 1080990369707769956) (lf 16846119067) (lf 16846119067)) (node (lf 1859795) (lf 8781713131959281877052) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 878294296917508126) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114341567) (lf 8264979101420431556638) (lf 17114341567) (lf 17114341567)) (node (lf 8657838175) (lf 127552744914956) (lf 8657838175) (lf 8657838175)) (lf 141304224768221)) (node (node (lf 6912598055) (lf 963877535123947578) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 6862999537914772619308) (lf 876623) (lf 876623)) (node (lf 128108608643271) (lf 1818718) (lf 128108608643271) (lf 128108608643271)) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 11363716799950966136868) (lf 6862900447727854010392) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241820741) (lf 1080987068756918336) (lf 6241820741) (lf 6241820741)) (node (lf 9298240007367613317292) (lf 114362363281476) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977645) (lf 6862999529118679597084) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890977949) (lf 120955406614536) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114357) (lf 8781650092559614853200) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613777367054) (lf 954870334661230632) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 6862972514117985091624) (lf 140750441906360) (lf 140750441906360)) (node (lf 6913040483) (lf 8781713105571002810380) (lf 6913040483) (lf 6913040483)) (lf 9445872513900345131196)) (node (node (lf 92919941079177) (lf 131954483134528) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925259) (lf 9371810775139363586092) (lf 1925259) (lf 1925259)) (node (lf 1621361843598295080) (lf 122058407919676) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (node (lf 1564839) (lf 7896044216647034552344) (lf 1564839) (lf 1564839)) (node (lf 122060220809414) (lf 131956429357152) (lf 122060220809414) (lf 122060220809414)) (node (lf 140203773485231) (lf 129756331606096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 103916399599773) (lf 9298023790048298139676) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 6936714436824497684488) (lf 1826911) (lf 1826911)) (lf 140754200461496)) (node (node (lf 15235080355) (lf 954870334929666092) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 8412580081105698816040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 122055320911886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 140204578824415)) (node (node (lf 368677) (lf 138551888470140) (lf 368677) (lf 368677)) (node (lf 5436465167) (lf 9298276000423524368428) (lf 5436465167) (lf 5436465167)) (node (lf 136905372803273) (lf 120960238452816) (lf 136905372803273) (lf 136905372803273)) (lf 3211535)))) (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 103365704188044) (lf 1117015862219309152) (lf 103365704188044) (lf 103365704188044)) (node (lf 22549241934) (lf 9150422829054728552500) (lf 22549241934) (lf 22549241934)) (node (lf 16846282987) (lf 120956614574106) (lf 16846282987) (lf 16846282987))) (node (node (lf 147337511141389) (lf 3424615) (lf 147337511141389) (lf 147337511141389)) (node (lf 12953526425) (lf 9150296715071022415900) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 1135039061720793172) (lf 6241869907) (lf 6241869907)) (node (lf 1085498367919587536) (lf 7674728330355460833316) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120407194837147) (lf 878307490923020316) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592315) (lf 9150620974244193681436) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 114358605185036) (lf 140202699579551) (lf 140202699579551)) (lf 70926889607277)) (node (node (lf 99517413499013) (lf 109964250480692) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 1080987067146305576) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041039229124) (lf 8707863079980758712334) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 14167680481138641207360))) (node (node (node (lf 1597579) (lf 3408183) (lf 1597579) (lf 1597579)) (node (lf 130853629116558) (lf 138554572365948) (lf 130853629116558) (lf 130853629116558)) (node (lf 8855446076609906966728) (lf 9150593969139103825978) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104396091597) (lf 129753378816036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842271574514024582) (lf 3309935) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 137451705688218) (lf 900814493943431196) (lf 137451705688218) (lf 137451705688218)) (node (lf 68725718605853) (lf 1144050660901109880) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131109) (lf 8781641078763290329156) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 878307491057238046) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 1008916278297755678) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313297) (lf 8117306059743079727116) (lf 70925010313297) (lf 70925010313297)) (lf 139105067049149)) (node (node (lf 11745419427) (lf 1116994971498381370) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 1080962878158569516) (lf 1679555) (lf 1679555)) (node (lf 131407143526599) (lf 2097280) (lf 131407143526599) (lf 131407143526599)) (lf 141304224555201))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 8264898033328603856920) (lf 134702591025317) (lf 134702591025317)) (node (lf 120960574963908) (lf 1117024661869101120) (lf 120960574963908) (lf 120960574963908)) (node (lf 13503516619794991923246) (lf 129755526299716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311917) (lf 9297969746852769595420) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890928845) (lf 130851011411976) (lf 123709890928845) (lf 123709890928845)) (node (lf 16443547861) (lf 8707863122861712195676) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 1035935127954047016) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 6862999535715749363752) (lf 1614019) (lf 1614019)) (node (lf 15772459235) (lf 107761669537806) (lf 15772459235) (lf 15772459235)) (lf 9445872510601273245884)) (node (node (lf 128104447385737) (lf 1135014321366990912) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 131954818514988) (lf 15906513101) (lf 15906513101)) (node (lf 128108608659625) (lf 140750105870396) (lf 128108608659625) (lf 128108608659625)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1515577) (lf 9297996766251510611992) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 131956697792612) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372026984762366017710) (lf 129757136912476) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268885128) (lf 878304192119652376) (lf 10268885128) (lf 10268885128)) (node (lf 106115557138589) (lf 1135017067730141212) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364418591) (lf 9445471630853560107016) (lf 69825364418591) (lf 69825364418591)) (lf 8523849851)) (node (node (lf 55528357437477) (lf 1026927928967725100) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 9371810772940340330536) (lf 1630279) (lf 1630279)) (node (lf 130307766132963) (lf 140747018862606) (lf 130307766132963) (lf 130307766132963)) (lf 1153061709118554302)) (node (node (lf 3020201997) (lf 1026937276360065108) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 8264979110216524578862) (lf 7449862223) (lf 7449862223)) (node (lf 9150666052579048063176) (lf 130855843250256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162395)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 1062952877763625100) (lf 1144037459983581280) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448521) (lf 9371810779537410097204) (lf 14027448521) (lf 14027448521)) (node (lf 1639370194860933164) (lf 130852219371546) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11611119757) (lf 3228009) (lf 11611119757) (lf 11611119757)) (node (lf 16711622809) (lf 7084306414808068325404) (lf 16711622809) (lf 16711622809)) (node (lf 14967087323) (lf 9150612004428334268512) (lf 14967087323) (lf 14967087323)) (node (lf 958563) (lf 8781541981979301953572) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 963877533110681628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 9372062967922403770396) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 140746884644876) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889361469)) (node (node (lf 8412526040113757855906) (lf 131954483036212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044949476249747652) (lf 1080989266169593896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9003074083391570215076) (lf 107762474844186) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304359002305))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362461229) (lf 1135043458626453624) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 9298276008120105762874) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 108864268189756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026907785) (lf 3391859) (lf 14026907785) (lf 14026907785)) (node (lf 35738222026781) (lf 9150359765465805717532) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 9445363544462503018504) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566549) (lf 8781587036667273412678) (lf 8389566549) (lf 8389566549))) (node (node (lf 120956816408716) (lf 131954482855966) (lf 120956816408716) (lf 120956816408716)) (node (lf 8657575997) (lf 8486511167091189219358) (lf 8657575997) (lf 8657575997)) (node (lf 141302345490641) (lf 9445615748240659480588) (lf 141302345490641) (lf 141302345490641)) (lf 141304224653533)) (node (node (lf 8486285992611741450374) (lf 109964250579008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 8264979109117012951084) (lf 1695939) (lf 1695939)) (node (lf 1044962122311188646) (lf 114360215797796) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 141303419248833))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 134153036562613) (lf 7822194189957278826520) (lf 134153036562613) (lf 134153036562613)) (node (lf 134155184283844) (lf 9372062987713613070400) (lf 134155184283844) (lf 134155184283844)) (node (lf 140203907735787) (lf 120959567364166) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810909) (lf 1080966175619760156) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218653) (lf 107761266884616) (lf 139103322218653) (lf 139103322218653)) (lf 8658034793)) (node (node (lf 999903581552459926) (lf 1135014319756378152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 1080962877890134056) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 127552879132686) (lf 15772442787) (lf 15772442787)) (lf 14093889002893577404478)) (node (node (lf 1044936279962468488) (lf 117661167542358) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758931085) (lf 8265096202707324796972) (lf 13758931085) (lf 13758931085)) (node (lf 136904835915977) (lf 127556503011396) (lf 136904835915977) (lf 136904835915977)) (lf 3326217))) (node (node (node (lf 10268778631) (lf 3227993) (lf 10268778631) (lf 10268778631)) (node (lf 8120639541) (lf 1144024266716463128) (lf 8120639541) (lf 8120639541)) (node (lf 8120967255) (lf 1117019164847833190) (lf 8120967255) (lf 8120967255)) (node (lf 9372022478413690945710) (lf 129757271130206) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12349284488) (lf 963877532842246168) (lf 12349284488) (lf 12349284488)) (node (lf 139101174472861) (lf 9371909845535072895004) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424395685918) (lf 8191345235418162102280) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8523833403)) (node (node (lf 88255274378863047984037892) (lf 1116999921515298860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 1035937876733116456) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307497681061) (lf 8117414147233648443406) (lf 130307497681061) (lf 130307497681061)) (lf 2105473)) (node (node (lf 4094009381) (lf 1144030866671910996) (lf 4094009381) (lf 4094009381)) (node (lf 14966989007) (lf 1008916279371497518) (lf 14966989007) (lf 14966989007)) (node (lf 9150666052579047833768) (lf 129757136912476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 385039) (lf 1117018065000661092) (lf 385039) (lf 385039)) (node (lf 14027432137) (lf 8265006138411358617658) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091627) (lf 8781641055673546145818) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 11585104751533025091610) (lf 8412471988117571960860) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967070931) (lf 1144046261780856928) (lf 14967070931) (lf 14967070931)) (node (lf 2007267) (lf 9445732855025110859812) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 8264898036627138740254) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 114852675792889672658419772)) (node (node (lf 8412526040113757855876) (lf 878307492936286266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1044949476249747592) (lf 9298275998224501112872) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61029808365639) (lf 1605700) (lf 61029808365639) (lf 61029808365639)) (lf 141304358904033))) (node (node (node (lf 4630585349) (lf 3178813) (lf 4630585349) (lf 4630585349)) (node (lf 167130062766124) (lf 5829873772398985314328) (lf 167130062766124) (lf 167130062766124)) (node (lf 14430134419) (lf 1117002671636545600) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167084) (lf 129754989428796) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13959807112) (lf 3375481) (lf 13959807112) (lf 13959807112)) (node (lf 68723570860085) (lf 8264925057125391384604) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 103363220307976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 7852433461) (lf 8781713137456840015942) (lf 7852433461) (lf 7852433461))) (node (node (lf 120958896808076) (lf 878296496611885096) (lf 120958896808076) (lf 120958896808076)) (node (lf 1153027620231151800) (lf 900814494748737576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 8781641047976964751372) (lf 140752589668572) (lf 140752589668572)) (lf 139104664527037)) (node (node (lf 7046766629) (lf 1008913531800387648) (lf 7046766629) (lf 7046766629)) (node (lf 1794243) (lf 8265006130714777223212) (lf 1794243) (lf 1794243)) (node (lf 57731273498665) (lf 130852890460196) (lf 57731273498665) (lf 57731273498665)) (lf 9482770506746634698944))) (node (node (node (lf 9597689991) (lf 3260743) (lf 9597689991) (lf 9597689991)) (node (lf 1396149973103722518) (lf 6862999526919656341528) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 5839052823) (lf 1008923977697722454) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735759) (lf 130855172161606) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642899) (lf 3277185) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187741) (lf 7896071240443822080028) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976811344028) (lf 127552476479496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 136905641238713)) (node (node (lf 303139) (lf 878304193461829676) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 8486340035802906968104) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930430971941) (lf 90169483231246) (lf 59930430971941) (lf 59930430971941)) (lf 141304358985951)) (node (node (lf 1342130966160048162) (lf 16107765899) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695823) (lf 9150593961442522431532) (lf 1695823) (lf 1695823)) (node (lf 132506789388457) (lf 120959567364166) (lf 132506789388457) (lf 132506789388457)) (lf 3260685))) (node (node (node (lf 110512261243017) (lf 3277151) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 8265105198911463276568) (lf 3825541145) (lf 3825541145)) (node (lf 6510256153) (lf 139654084493438) (lf 6510256153) (lf 6510256153)) (node (lf 141303419363561) (lf 130857453863016) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 50029859659795) (lf 131954482806808) (lf 50029859659795) (lf 50029859659795)) (node (lf 139100905906333) (lf 9150593952646429409308) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162911) (lf 8781695088973470040072) (lf 123710025162911) (lf 123710025162911)) (lf 16980598971)) (node (node (lf 99517413499043) (lf 1008913530592428078) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 1144024267790204968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 8191237152325639897102) (lf 130307766132901) (lf 130307766132901)) (lf 70927023808609)) (node (node (lf 7315365933) (lf 1117010368419266646) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 8486511175887282241582) (lf 16040714439) (lf 16040714439)) (node (lf 893035) (lf 140752387571806) (lf 893035) (lf 893035)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 131956428857440) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8264979113515059462196) (lf 1712209) (lf 1712209)) (node (lf 15906726115) (lf 103364428267546) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 9150593950447406153752) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248956256280) (lf 9150548947436481200212) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 141303419347153) (lf 7231970443788607258660) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10404369013426501148690) (lf 878294296783290396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298010295745849426076) (lf 9150611967044938924060) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202699612319) (lf 103363488743436) (lf 140202699612319) (lf 140202699612319)) (lf 16846119099)) (node (node (lf 125905692598437) (lf 1135014320159031342) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035271) (lf 8265105207707556298792) (lf 128107132035271) (lf 128107132035271)) (node (lf 134706081079461) (lf 8560280120191559106574) (lf 134706081079461) (lf 134706081079461)) (lf 70926889394241))) (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 1144040762276560998) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206729) (lf 8265105217603160948794) (lf 15101206729) (lf 15101206729)) (node (lf 139104396091621) (lf 120957285662756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 3211631) (lf 10671480967) (lf 10671480967)) (node (lf 137451705696443) (lf 6641602571436743295004) (lf 137451705696443) (lf 137451705696443)) (node (lf 9224371956933029675162) (lf 1117024664285020260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 137455329886418) (lf 7674737355146901635140) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1279072875734867994) (lf 878296495940796446) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 12819325103) (lf 8486340030305348829214) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329681) (lf 129751768203276) (lf 70925010329681) (lf 70925010329681)) (lf 141304224768189)) (node (node (lf 11342766243) (lf 1008908580441292858) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 7084360466799689891884) (lf 876635) (lf 876635)) (node (lf 131407277777095) (lf 1900648) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751809))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 1387172460931514421) (lf 6862945483724127797272) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 121510330785989) (lf 9150593972437638709312) (lf 121510330785989) (lf 121510330785989)) (node (lf 1957999) (lf 120959433146436) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977629) (lf 7084360458003596869660) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766869) (lf 122054918258696) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549861) (lf 9445732879214366670928) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421577519247) (lf 1008898684836642856) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 1080959579355201576) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1163278) (lf 7181492323) (lf 7181492323)) (lf 9445872513900345000124)) (node (node (lf 128104447402149) (lf 1116998270033264704) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478226382986) (lf 963880282963492908) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132506789404901) (lf 127555966140476) (lf 132506789404901) (lf 132506789404901)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 3342667) (lf 13355901063) (lf 13355901063)) (node (lf 1564823) (lf 8264979098121896673304) (lf 1564823) (lf 1564823)) (node (lf 122060220809366) (lf 1117015866312949856) (lf 122060220809366) (lf 122060220809366)) (node (lf 140203773452463) (lf 140751448047696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 878296495538143256) (lf 1677910025) (lf 1677910025)) (node (lf 139100906021037) (lf 1026930676673052700) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 7674584199774221926408) (lf 69825498701911) (lf 69825498701911)) (lf 136905574121656)) (node (node (lf 124255955353763) (lf 963877534184423468) (lf 124255955353763) (lf 124255955353763)) (node (lf 8412634141899923931268) (lf 1080969474959999016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 127552879132686) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 140204578824383)) (node (node (lf 499757) (lf 139651400097918) (lf 499757) (lf 499757)) (node (lf 6375989319) (lf 9372062976718496792620) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803241) (lf 122059750096976) (lf 136905372803241) (lf 136905372803241)) (lf 3244303)))) (node (node (node (node (lf 286727) (lf 3244331) (lf 286727) (lf 286727)) (node (lf 129754989961380) (lf 1117015865977405536) (lf 129754989961380) (lf 129754989961380)) (node (lf 184724396580942) (lf 9297996781644673400884) (lf 184724396580942) (lf 184724396580942)) (node (lf 1126030764565946594) (lf 122056126218266) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1206988891270258692) (lf 3457383) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16711688377) (lf 9371657643955939688476) (lf 16711688377) (lf 16711688377)) (node (lf 8255152219) (lf 1144046260975550548) (lf 8255152219) (lf 8255152219)) (node (lf 1153054011731837136) (lf 8117450188125295378468) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 120407194820755) (lf 109964250284060) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592303) (lf 1117024659453181980) (lf 4362592303) (lf 4362592303)) (node (lf 140202699514015) (lf 120955675049996) (lf 140202699514015) (lf 140202699514015)) (lf 68727732019261)) (node (node (lf 125906229502117) (lf 954870335466537012) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 9150593959243499175976) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041039229092) (lf 8781650056275731136526) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002361))) (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 130854635823246) (lf 138554572824700) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167571) (lf 9298167921729048674362) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 130852890460196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722761) (lf 3342703) (lf 9597722761) (lf 9597722761)) (node (lf 1548349) (lf 8264916049926136627228) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 1144052859924365436) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131093) (lf 9445723865418042146884) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730843) (lf 109961767116830) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 131954818400286) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 8707601870102859120652) (lf 8657838161) (lf 8657838161)) (lf 141304224719085)) (node (node (lf 15503515811) (lf 1116999922454822970) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 9150395803058917769260) (lf 1794253) (lf 1794253)) (node (lf 131407143297191) (lf 103365099356196) (lf 131407143297191) (lf 131407143297191)) (lf 141303956250849))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 134702859460773) (lf 1080956279746527256) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 1135039060378615872) (lf 134155184283858) (lf 134155184283858)) (node (lf 13503584176538449985582) (lf 130855037943876) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 7084387479601361141788) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 8191047997842755108872) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 8781650099156684619868) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 131952670171176) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 15369789603) (lf 114358739402766) (lf 15369789603) (lf 15369789603)) (lf 2089087)) (node (node (lf 828755251310133384) (lf 1144019867797536832) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027432077) (lf 1117002670294368300) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803303) (lf 114362363281476) (lf 136905372803303) (lf 136905372803303)) (lf 3178761))) (node (node (node (lf 1188972292462395396) (lf 3260753) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543157) (lf 963880281621315608) (lf 4362543157) (lf 4362543157)) (node (lf 6510272597) (lf 1117018065336205412) (lf 6510272597) (lf 6510272597)) (node (lf 8855513644349823500462) (lf 130856648556636) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12349284502) (lf 878307490654584856) (lf 12349284502) (lf 12349284502)) (node (lf 139101174472885) (lf 1144024266984898588) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664186958) (lf 8560136001704948105224) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8389615707)) (node (node (lf 55528894308389) (lf 131952939196460) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027664488512300269574) (lf 954873083440300072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474425541) (lf 6936714440123032567822) (lf 128108474425541) (lf 128108474425541)) (lf 1153061709118423230)) (node (node (lf 7315234853) (lf 131955624009812) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 8486340039101441851438) (lf 6375989263) (lf 6375989263)) (node (lf 9150666052579048063144) (lf 140751448047696) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 1144037463741677664) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 1144024268595511348) (lf 15101206735) (lf 15101206735)) (node (lf 1639378441399517228) (lf 140747824168986) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 13758734477) (lf 3309929) (lf 13758734477) (lf 13758734477)) (node (lf 9150449853405299277976) (lf 900812294920142876) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 9150621011627589025888) (lf 14832853203) (lf 14832853203)) (node (lf 1007715) (lf 8191291207615796346916) (lf 1007715) (lf 1007715))) (node (node (lf 8043618172539944263818) (lf 1008913529384468508) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 9372080982320913285148) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 84671790792716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 68727329366109)) (node (node (lf 8412490009117514285188) (lf 1116999922052169780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 936859236700815496) (lf 1080990365681238056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9003074085041038983332) (lf 140747824168986) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304358969585))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 4362461225) (lf 1144050654123114616) (lf 4362461225) (lf 4362461225)) (node (lf 14698586323) (lf 963880284305670208) (lf 14698586323) (lf 14698586323)) (node (lf 130307497500845) (lf 120958896275516) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9530605704) (lf 3473779) (lf 9530605704) (lf 9530605704)) (node (lf 68723839311931) (lf 9297933718055750565916) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 78074452492296) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389566517) (lf 8707854103567829532742) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896808090) (lf 1116979578335592478) (lf 120958896808090) (lf 120958896808090)) (node (lf 11806492703664705601592) (lf 9150593953745941037086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141302345474257) (lf 8781541968785162420236) (lf 141302345474257) (lf 141302345474257)) (lf 141304224653501)) (node (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 1080966176693501996) (lf 1794255) (lf 1794255)) (node (lf 1071983720075411622) (lf 120957285662756) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9482770506747171700960))) (node (node (node (lf 2617319431) (lf 3162439) (lf 2617319431) (lf 2617319431)) (node (lf 134152768102564) (lf 8264916047727113371672) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 9372081002112122585152) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 122059079008326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 95509714830349899919622172) (lf 9297996768450533867548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103053717661) (lf 108860778528776) (lf 139103053717661) (lf 139103053717661)) (lf 13872528070710125199416)) (node (node (lf 999903581552459918) (lf 1144021519011135528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1459221260487139394) (lf 7084387486198430908456) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8634112179769926238370) (lf 130851414065166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14093889002893577273406)) (node (node (lf 1044936279962452104) (lf 123158725681248) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906611405) (lf 9150539918246993887276) (lf 15906611405) (lf 15906611405)) (node (lf 136904835915945) (lf 129755526299716) (lf 136904835915945) (lf 136904835915945)) (lf 3178765))) (node (node (node (lf 11342651529) (lf 3195229) (lf 11342651529) (lf 11342651529)) (node (lf 4362543145) (lf 7896161310237346398232) (lf 4362543145) (lf 4362543145)) (node (lf 6510272537) (lf 1144040762612105318) (lf 6510272537) (lf 6510272537)) (node (lf 132507192107241) (lf 130856782774366) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 32437673631771) (lf 1008913529116033048) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996946589) (lf 8412724189696705167388) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025195735) (lf 8560280116893024223240) (lf 123710025195735) (lf 123710025195735)) (lf 17114833147)) (node (node (lf 95119098552483) (lf 1144021519279570988) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466157489772093634) (lf 131954818482216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 125909316706469) (lf 7305793436785970806798) (lf 125909316706469) (lf 125909316706469)) (lf 70927023841401)) (node (node (lf 3020201997) (lf 1008923977362178134) (lf 3020201997) (lf 3020201997)) (node (lf 16040730831) (lf 131954818531374) (lf 16040730831) (lf 16040730831)) (node (lf 9150666052578913616040) (lf 130856648556636) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 909359) (lf 1135032463510175844) (lf 909359) (lf 909359)) (node (lf 132506252353741) (lf 9298023806540972556346) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057873069) (lf 103365099356196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1215997190170861574) (lf 3260781) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105016045559963) (lf 8486258964412544385052) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 9298276029010826690656) (lf 16846151899) (lf 16846151899)) (node (lf 2007251) (lf 8560280145480326545468) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 1116999920441557020) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575611) (lf 6862999530218191224862) (lf 12953575611) (lf 12953575611)) (node (lf 6510338141) (lf 108861046964236) (lf 6510338141) (lf 6510338141)) (lf 114852675792889672658288700)) (node (node (lf 1368103) (lf 109963646165050) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 9372062974519473537064) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13208364209916567371814) (lf 1622086) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304358904001))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 167130062766120) (lf 6862891440528599253016) (lf 167130062766120) (lf 167130062766120)) (node (lf 14698569875) (lf 1135017070146060352) (lf 14698569875) (lf 14698569875)) (node (lf 8855504637150434525356) (lf 130854501072956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13959790728) (lf 3408249) (lf 13959790728) (lf 13959790728)) (node (lf 33539064438813) (lf 1080959578549895196) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441811996) (lf 107761266884616) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980582645) (lf 8191345275000580702288) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 8264916056523206393896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 9445723834631716569100) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 139104664395965)) (node (node (lf 57727112224777) (lf 1026927930309902400) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925315) (lf 1080969475228434476) (lf 1925315) (lf 1925315)) (node (lf 66527500754985) (lf 107764756545596) (lf 66527500754985) (lf 66527500754985)) (lf 9482770504547611443392))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 1564857) (lf 7896017195049270280216) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 1035945575461994582) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203907735727) (lf 140750776959046) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429708439) (lf 3309953) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665325) (lf 8265006121918684200988) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811278492) (lf 129751499767816) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141303956185273)) (node (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 1080966176425066536) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 103363622961166) (lf 57731139018789) (lf 57731139018789)) (lf 141304358887647)) (node (node (lf 1342130966965370924) (lf 16107765955) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 1117024660526923820) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899593) (lf 122059079008326) (lf 136904835899593) (lf 136904835899593)) (lf 3293453))) (node (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639529) (lf 9150548914451132366872) (lf 8120639529) (lf 8120639529)) (node (lf 8120868889) (lf 1135043458961997944) (lf 8120868889) (lf 8120868889)) (node (lf 132507192074449) (lf 140753058660456) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404224882845128286226) (lf 1116999920173121560) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7084401006900703232156) (lf 9298167905236374257692) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862863) (lf 9445777875628221857800) (lf 140202833862863) (lf 140202833862863)) (lf 17114816747)) (node (node (lf 125905692565667) (lf 1026927929101942830) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 7896161319033439420456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644037) (lf 8781532962685419290638) (lf 134705812644037) (lf 134705812644037)) (lf 70927023808577)) (node (node (lf 7315234829) (lf 1135024766928781398) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 1080987067548958766) (lf 13893165199) (lf 13893165199)) (node (lf 7449960547) (lf 129757942218856) (lf 7449960547) (lf 7449960547)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 131956428505155) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580942) (lf 8486340042399976734772) (lf 184724396580942) (lf 184724396580942)) (node (lf 16846266603) (lf 107762474844186) (lf 16846266603) (lf 16846266603))) (node (node (lf 147336437276676) (lf 3359079) (lf 147336437276676) (lf 147336437276676)) (node (lf 16711622837) (lf 7895918118056491204636) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1080987070099095636) (lf 1794139) (lf 1794139)) (node (lf 141303419314385) (lf 7305757420083579682852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 87421711769747) (lf 878300893853155356) (lf 87421711769747) (lf 87421711769747)) (node (lf 9298023808193998979228) (lf 9298185919634883772444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699579599) (lf 107761535320076) (lf 140202699579599) (lf 140202699579599)) (lf 9372081034554964132026)) (node (node (lf 125906229469349) (lf 878304193998700596) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 8412724196293774934056) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497435301) (lf 8707854072781503954958) (lf 130307497435301) (lf 130307497435301)) (lf 70926620958785))) (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 104465350049934) (lf 136355549110392) (lf 104465350049934) (lf 104465350049934)) (node (lf 16174948553) (lf 9150548933142830039098) (lf 16174948553) (lf 16174948553)) (node (lf 132507057823949) (lf 122056797306916) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745353871) (lf 3244399) (lf 11745353871) (lf 11745353871)) (node (lf 1126004373065261210) (lf 6862963500321660567580) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1810525) (lf 1117024664419237990) (lf 1810525) (lf 1810525)) (node (lf 2007157) (lf 9445669822222513602628) (lf 2007157) (lf 2007157))) (node (node (lf 1279072875734867980) (lf 878297595452440606) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12819325087) (lf 9150422816960100646942) (lf 12819325087) (lf 12819325087)) (node (lf 6510321745) (lf 130851279847436) (lf 6510321745) (lf 6510321745)) (lf 139105067180253)) (node (node (lf 11745435815) (lf 1008913531397734458) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 900818893063749676) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 131407277777063) (lf 1933420) (lf 131407277777063) (lf 131407277777063)) (lf 141304224686305))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 1387172460663054372) (lf 7822176175558769311768) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 134705007206597) (lf 9298167925027583557696) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438291503) (lf 122058944790596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 115459056910483) (lf 3187075) (lf 115459056910483) (lf 115459056910483)) (node (lf 68723839311925) (lf 8264952078723155656732) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733455517) (lf 127552476479496) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549845) (lf 8781695128555888640080) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014032031887) (lf 1008913530189774888) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 9150368779262130241576) (lf 565315) (lf 565315)) (node (lf 6913024035) (lf 90169483231246) (lf 6913024035) (lf 6913024035)) (lf 9445872513899808129212)) (node (node (lf 101716168319113) (lf 1116999922857476160) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432133) (lf 1008916279237279788) (lf 14027432133) (lf 14027432133)) (node (lf 136904835916005) (lf 129754989428796) (lf 136904835916005) (lf 136904835916005)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3178833) (lf 13356032135) (lf 13356032135)) (node (lf 1368215) (lf 8486340027006813945880) (lf 1368215) (lf 1368215)) (node (lf 118211594469526) (lf 1144037464077221984) (lf 118211594469526) (lf 118211594469526)) (node (lf 140203773255855) (lf 122060555403356) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3825410057) (lf 878300893584719896) (lf 3825410057) (lf 3825410057)) (node (lf 139100906021021) (lf 131954818383900) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690001951) (lf 8117306057544056471560) (lf 53332690001951) (lf 53332690001951)) (lf 140754200363192)) (node (node (lf 1351717) (lf 1008900883859898412) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9150449844055423057960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678058756990325784612) (lf 129751902421006) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 140203773386943)) (node (node (lf 368653) (lf 963886881576763476) (lf 368653) (lf 368653)) (node (lf 7449731143) (lf 9372080991117006307372) (lf 7449731143) (lf 7449731143)) (node (lf 132506789159081) (lf 127557308317776) (lf 132506789159081) (lf 132506789159081)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3309867) (lf 548871) (lf 548871)) (node (lf 129753983254668) (lf 1135030260728823904) (lf 129753983254668) (lf 129753983254668)) (node (lf 184724396580942) (lf 8265006135112823734324) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941613) (lf 127553684439066) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 3539303) (lf 10537246853) (lf 10537246853)) (node (lf 12416524441) (lf 6346436651858344083484) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 8412724221582542372950) (lf 6241869851) (lf 6241869851)) (node (lf 1153054011731804368) (lf 8781532974780047196196) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 120409073901723) (lf 954870333855924252) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592287) (lf 1135039057962696732) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 129751768203276) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889492573)) (node (node (lf 125906229436549) (lf 1008913530995081268) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595131529) (lf 9298167911833444024360) (lf 128106595131529) (lf 128106595131529)) (node (lf 8707908163813707907236) (lf 1261594) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304359002353))) (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 139654084452478) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107603027) (lf 9150611983537613340730) (lf 6107603027) (lf 6107603027)) (node (lf 132507057627309) (lf 140748495257636) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14026924173) (lf 3482023) (lf 14026924173) (lf 14026924173)) (node (lf 35738222026805) (lf 8412490002516081475612) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 9372081032898448162936) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131061) (lf 8560289157077627813956) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730829) (lf 109964250300446) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325151) (lf 1144024267119116318) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212113) (lf 7231970430594467725324) (lf 123710025212113) (lf 123710025212113)) (lf 141304224719069)) (node (node (lf 11745419399) (lf 1135014320964337722) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 9297969755648862617644) (lf 1925325) (lf 1925325)) (node (lf 1071984270166999238) (lf 107763145932836) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 141303956250817))) (node (node (node (lf 882795696314450053) (lf 3260741) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103366442524836) (lf 9150341748868272947224) (lf 103366442524836) (lf 103366442524836)) (node (lf 134154714497220) (lf 1144046259633373248) (lf 134154714497220) (lf 134154714497220)) (node (lf 13503584176538181550126) (lf 140750642741316) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 33538661785629) (lf 8264979100320919928860) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890928797) (lf 90169080578056) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443416757) (lf 9445732885811436437596) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 131954482937896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 8264952085320225423400) (lf 1728707) (lf 1728707)) (node (lf 15772475619) (lf 120955809267726) (lf 15772475619) (lf 15772475619)) (lf 70927023726687)) (node (node (lf 1044936279962468516) (lf 1144021520621748288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832738501) (lf 1135017068803883052) (lf 14832738501) (lf 14832738501)) (node (lf 132506789404873) (lf 120959433146436) (lf 132506789404873) (lf 132506789404873)) (lf 3211529))) (node (node (node (lf 1188972293469052934) (lf 3293521) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3825639465) (lf 1008916277895102488) (lf 3825639465) (lf 3825639465)) (node (lf 8120885333) (lf 1144039663100477540) (lf 8120885333) (lf 8120885333)) (node (lf 9372026984762365821102) (lf 140752253354076) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 101165338640520) (lf 109964250251288) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557073053) (lf 9298113862040845713436) (lf 106115557073053) (lf 106115557073053)) (node (lf 105784551419033653416149022) (lf 8781496930589865377800) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389615675)) (node (node (lf 55528894341157) (lf 131954482970668) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 1008916278968844328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474425509) (lf 7231862345302922264590) (lf 128108474425509) (lf 128108474425509)) (lf 1153061708313116862)) (node (node (lf 4094009357) (lf 1117009268907638868) (lf 4094009357) (lf 4094009357)) (node (lf 7449731087) (lf 9150422825756193669166) (lf 7449731087) (lf 7449731087)) (node (lf 8855486620552901755048) (lf 122060555403356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375389)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 385063) (lf 1035953271707844708) (lf 385063) (lf 385063)) (node (lf 16174948559) (lf 1080987067951611956) (lf 16174948559) (lf 16174948559)) (node (lf 1639378441399468076) (lf 7231862351899992031258) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95118293049477) (lf 3178861) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 1117024664016584800) (lf 16846135515) (lf 16846135515)) (node (lf 1666398940121808978) (lf 8707800041680603316260) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 8043618171440365453450) (lf 1026927927893983260) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 6862945487022662680606) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 90169349013516) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 68726792364093)) (node (node (lf 8412526037914533249156) (lf 1135014320561684532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560226109437932765320) (lf 1117024660258488360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 1343524) (lf 1892455) (lf 1892455)) (lf 141304358969569))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 4362444841) (lf 1144050657881211000) (lf 4362444841) (lf 4362444841)) (node (lf 14295916691) (lf 1008916280579457088) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 122058407919676) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114358739894408) (lf 3539315) (lf 114358739894408) (lf 114358739894408)) (node (lf 33539064504365) (lf 6862972507520915324956) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 1114120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 7852564565) (lf 8781650087062056714310) (lf 7852564565) (lf 7852564565))) (node (node (lf 990895282651873420) (lf 1116999920575774750) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728441) (lf 6862963506918730334248) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942032) (lf 8560226075896518934540) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224522429)) (node (node (lf 2751782921) (lf 963877535526600768) (lf 2751782921) (lf 2751782921)) (node (lf 1925327) (lf 9150422824656682041388) (lf 1925327) (lf 1925327)) (node (lf 1908841) (lf 127554355527716) (lf 1908841) (lf 1908841)) (lf 9482770506747171700928))) (node (node (node (lf 4764803079) (lf 3211591) (lf 4764803079) (lf 4764803079)) (node (lf 134153036538020) (lf 9150359763266782461976) (lf 134153036538020) (lf 134153036538020)) (node (lf 5839151175) (lf 131955624050772) (lf 5839151175) (lf 5839151175)) (node (lf 140203907735783) (lf 127556637229126) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429659287) (lf 3441023) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187765) (lf 900825489059872796) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811344076) (lf 120955406614536) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141303956283625)) (node (node (lf 999903581552427150) (lf 878297596391964716) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459212463387459588) (lf 900822191330246696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876069) (lf 7674539167076483022862) (lf 1876069) (lf 1876069)) (lf 14093884496544365527102)) (node (node (lf 3959808045) (lf 125357748936804) (lf 3959808045) (lf 3959808045)) (node (lf 14832738445) (lf 8412724198492798189612) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803301) (lf 140750642741316) (lf 136905372803301) (lf 136905372803301)) (lf 3195149))) (node (node (node (lf 13490135177) (lf 3277149) (lf 13490135177) (lf 13490135177)) (node (lf 4362543129) (lf 8265096191712208519192) (lf 4362543129) (lf 4362543129)) (node (lf 8120885273) (lf 136355549610104) (lf 8120885273) (lf 8120885273)) (node (lf 141303419363565) (lf 140752387571806) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 32437539397651) (lf 1026927927625547800) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100905971885) (lf 8486511165991677591580) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862875) (lf 9445723832432693313544) (lf 140202833862875) (lf 140202833862875)) (lf 16980599019)) (node (node (lf 99517145063587) (lf 878307492130979886) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 1117002670025932840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134706081112293) (lf 7674728318260832927758) (lf 134706081112293) (lf 134706081112293)) (lf 70927023841377)) (node (node (lf 7315234853) (lf 1026938375871692886) (lf 7315234853) (lf 7315234853)) (node (lf 14027448463) (lf 1117002670428586030) (lf 14027448463) (lf 14027448463)) (node (lf 1925227) (lf 140752253354076) (lf 1925227) (lf 1925227)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 7449468943) (lf 131956831969382) (lf 7449468943) (lf 7449468943)) (node (lf 15101206733) (lf 9371810782835944980538) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639781) (lf 107763145932836) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1216014782356905990) (lf 3309933) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 138001528627387) (lf 1080956280014962716) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070875) (lf 9372063005305799114848) (lf 14967070875) (lf 14967070875)) (node (lf 2056419) (lf 8781695117560772362300) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575599) (lf 8264952079822667284510) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 120955675049996) (lf 53332690051153) (lf 53332690051153)) (lf 114852565098911132447113276)) (node (node (lf 3154452519) (lf 109964250529850) (lf 3154452519) (lf 3154452519)) (node (lf 647235) (lf 9372080988917983051816) (lf 647235) (lf 647235)) (node (lf 13208337187768711561254) (lf 1704016) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 141304358772929))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 167130062749736) (lf 7084252369413516525592) (lf 167130062749736) (lf 167130062749736)) (node (lf 8043744303020015894674) (lf 1144024269400817728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298240007368015970476) (lf 140750105870396) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 9150368772665060474908) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890978005) (lf 108860778528776) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114405) (lf 8707854109065387671632) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 878307491728326696) (lf 52228882915343) (lf 52228882915343)) (node (lf 140750441922748) (lf 1080958479843557416) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668560) (lf 8781650055176219508748) (lf 140752589668560) (lf 140752589668560)) (lf 139104127525053)) (node (node (lf 7046766601) (lf 1035935129564659776) (lf 7046766601) (lf 7046766601)) (node (lf 1925339) (lf 9150449846254446313516) (lf 1925339) (lf 1925339)) (node (lf 66527500738601) (lf 114361826410556) (lf 66527500738601) (lf 66527500738601)) (lf 9482761497348356702400))) (node (node (node (lf 10134610055) (lf 3162443) (lf 10134610055) (lf 10134610055)) (node (lf 1515687) (lf 9150395792063801491480) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 1117010368754810966) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773485287) (lf 120960238452816) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429642887) (lf 702645114081869848) (lf 14429642887) (lf 14429642887)) (node (lf 103916399665309) (lf 1080969474154692636) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298154428528259072156) (lf 130851011411976) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 140754200461544)) (node (node (lf 11208532131) (lf 109962706640940) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 9150422822457658785832) (lf 125908377182341) (lf 125908377182341)) (node (lf 64328745918501) (lf 107761669537806) (lf 64328745918501) (lf 64328745918501)) (lf 141304358887615)) (node (node (lf 1342130966965354530) (lf 136352864755832) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 1135039059036438572) (lf 6376005711) (lf 6376005711)) (node (lf 136904835899561) (lf 129755660517446) (lf 136904835899561) (lf 136904835899561)) (lf 3326221))) (node (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 8120639513) (lf 8412724187497681911832) (lf 8120639513) (lf 8120639513)) (node (lf 8120967193) (lf 1144050658216755320) (lf 8120967193) (lf 8120967193)) (node (lf 141303419363537) (lf 130857722298476) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10404368998033204142098) (lf 1135014318682636312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401697964) (lf 9371954881531346681884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862815) (lf 78074720927756) (lf 140202833862815) (lf 140202833862815)) (lf 17114816731)) (node (node (lf 125906229436579) (lf 1035935128356700206) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614661) (lf 8265096200508301541416) (lf 114912455614661) (lf 114912455614661)) (node (lf 134705812644005) (lf 8191246159524894654478) (lf 134705812644005) (lf 134705812644005)) (lf 70927023611969)) (node (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 1135039059170656302) (lf 16040845519) (lf 16040845519)) (node (lf 8255299691) (lf 140753058660456) (lf 8255299691) (lf 8255299691)) (lf 3326245))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 130304812884109) (lf 131956429316192) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 1080966177230372916) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040943843) (lf 114359544709146) (lf 16040943843) (lf 16040943843))) (node (node (lf 147337511018500) (lf 3408231) (lf 147337511018500) (lf 147337511018500)) (node (lf 12953526441) (lf 8264852999531353325596) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 9150593983432754987092) (lf 6376104027) (lf 6376104027)) (node (lf 1153054011731837160) (lf 8117414159328276348964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 102815008792731) (lf 878304192388087836) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 1080990364875931676) (lf 1564735) (lf 1564735)) (node (lf 122609976598687) (lf 108861046964236) (lf 122609976598687) (lf 122609976598687)) (lf 2072701)) (node (node (lf 125905424130181) (lf 878307492533633076) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147913) (lf 8486511172588747358248) (lf 128106595147913) (lf 128106595147913)) (node (lf 134705543946405) (lf 9445723835731228196878) (lf 134705543946405) (lf 134705543946405)) (lf 14167680482238421270592))) (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 130854635823270) (lf 136355549569144) (lf 130854635823270) (lf 130854635823270)) (node (lf 16175079633) (lf 8486511182484352008250) (lf 16175079633) (lf 16175079633)) (node (lf 132507057823917) (lf 127554355527716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892837519) (lf 3285391) (lf 13892837519) (lf 13892837519)) (node (lf 137451571470490) (lf 7084324429206577840156) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725987057755) (lf 1135043461646352504) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389599349) (lf 8560280149878373056580) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186381) (lf 878300893987373086) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 963880282023968798) (lf 17114325179) (lf 17114325179)) (node (lf 8657838173) (lf 140746884644876) (lf 8657838173) (lf 8657838173)) (lf 139105067180221)) (node (node (lf 15503532199) (lf 131954483085370) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 8264952087519248678956) (lf 1695949) (lf 1695949)) (node (lf 128108608413863) (lf 1949806) (lf 128108608413863) (lf 128108608413863)) (lf 141304224686273))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447589) (lf 7895963151853741735960) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364932) (lf 9371954901322555981888) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13503584176538450182222) (lf 127556503011396) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 35738221912093) (lf 1080962877084827676) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 129751499767816) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549813) (lf 8560289170271767347292) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076303) (lf 1026927928699289640) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 9297942731852075089960) (lf 581699) (lf 581699)) (node (lf 15504023779) (lf 103363622961166) (lf 15504023779) (lf 15504023779)) (lf 9335178535360133824700)) (node (node (lf 128105521160357) (lf 1135012668542779456) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832771277) (lf 1026930677746794540) (lf 14832771277) (lf 14832771277)) (node (lf 128108608659657) (lf 130854501072956) (lf 128108608659657) (lf 128108608659657)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 104465954029718) (lf 9150422813661565763608) (lf 104465954029718) (lf 104465954029718)) (node (lf 122060220711062) (lf 1035953272043389028) (lf 122060220711062) (lf 122060220711062)) (node (lf 9372026984762366017742) (lf 127558113624156) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261038683667218440) (lf 837753102903230488) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557138605) (lf 1117002669220626460) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701855) (lf 8781388844198808289288) (lf 69825498701855) (lf 69825498701855)) (lf 2056315)) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 9298023796645367906344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304034852) (lf 130851414065166) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 1153061709118554334)) (node (node (lf 892973) (lf 1008922877850550356) (lf 892973) (lf 892973)) (node (lf 5302181903) (lf 6862999539014284247086) (lf 5302181903) (lf 5302181903)) (node (lf 136904835670185) (lf 129756331606096) (lf 136904835670185) (lf 136904835670185)) (lf 3490073)))) (node (node (node (node (lf 286739) (lf 3326251) (lf 286739) (lf 286739)) (node (lf 129754989961356) (lf 1135030264486920288) (lf 129754989961356) (lf 129754989961356)) (node (lf 22549364817) (lf 9298023803242437673012) (lf 22549364817) (lf 22549364817)) (node (lf 68726792429613) (lf 129752707727386) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11610988677) (lf 3211625) (lf 11610988677) (lf 11610988677)) (node (lf 16711622825) (lf 6862945485923151052828) (lf 16711622825) (lf 16711622825)) (node (lf 6376087579) (lf 9150593984532266614870) (lf 6376087579) (lf 6376087579)) (node (lf 1153054011597586640) (lf 7674737337554715590692) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6862900449933387776138) (lf 963856091493089308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523358271) (lf 9298275991627431346204) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 130851279847436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889492541)) (node (node (lf 6641602578041397330052) (lf 1026927929504596020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035209) (lf 9371954888128416448552) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003056068993060733092) (lf 103364428267546) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304359002337))) (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 3154485289) (lf 1135043454868357240) (lf 3154485289) (lf 3154485289)) (node (lf 6107619411) (lf 9150620990736868098106) (lf 6107619411) (lf 6107619411)) (node (lf 139104127590605) (lf 107764756545596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026924169) (lf 3359091) (lf 14026924169) (lf 14026924169)) (node (lf 35738222026797) (lf 1080958479038251036) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 76974940848136) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566565) (lf 8191291226307494019142) (lf 8389566565) (lf 8389566565))) (node (node (lf 103364630364300) (lf 1026927928028200990) (lf 103364630364300) (lf 103364630364300)) (node (lf 1581121) (lf 8412724190796216795166) (lf 1581121) (lf 1581121)) (node (lf 141302345490653) (lf 8781496932788888633356) (lf 141302345490653) (lf 141302345490653)) (lf 141304224719037)) (node (node (lf 15503581351) (lf 1144021520219095098) (lf 15503581351) (lf 15503581351)) (node (lf 1679499) (lf 7084387488397454164012) (lf 1679499) (lf 1679499)) (node (lf 1071984270166999206) (lf 108862657576996) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 141303956119745))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 1098981675520925860) (lf 900814493674995736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 9298276011418640646208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192090855) (lf 114362497499206) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 68723570810925) (lf 8486340029205837201436) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 103363220307976) (lf 139103322218701) (lf 139103322218701)) (node (lf 2039929) (lf 9445777921807710224476) (lf 2039929) (lf 2039929))) (node (node (lf 999886538786652302) (lf 1116999921246863400) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1859779) (lf 8412526037910170271784) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 122055320911886) (lf 15504007331) (lf 15504007331)) (lf 70927023726655)) (node (node (lf 1044928033423917192) (lf 116561655914580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480325) (lf 1144024268058640428) (lf 15906480325) (lf 15906480325)) (node (lf 132506789404841) (lf 122058944790596) (lf 132506789404841) (lf 132506789404841)) (lf 3227913))) (node (node (node (lf 1188972293469052932) (lf 3342673) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3825639449) (lf 1117002668952191000) (lf 3825639449) (lf 3825639449)) (node (lf 5839167513) (lf 131956832010342) (lf 5839167513) (lf 5839167513)) (node (lf 9372026984762097385646) (lf 127558247841886) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101165338640520) (lf 954870333587488792) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472877) (lf 8265105201110486532124) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 8560226073697495678984) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523833435)) (node (node (lf 88253503491431971867082756) (lf 1116987274916986924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1026930677478359080) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497681093) (lf 7674584203072756809742) (lf 130307497681093) (lf 130307497681093)) (lf 1148555359906676926)) (node (node (lf 7315234829) (lf 1135023667417153620) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 1080969475362652206) (lf 14027448519) (lf 14027448519)) (node (lf 9150634525732254580904) (lf 127558113624156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 1138821) (lf 1138821)) (node (lf 516143) (lf 131956697751652) (lf 516143) (lf 516143)) (node (lf 123709085556937) (lf 9298167918430513791028) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057873125) (lf 7674584209669826576410) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 7527046286980775231620) (lf 3195245) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094124059) (lf 8264898035527627112476) (lf 4094124059) (lf 4094124059)) (node (lf 14832853147) (lf 1135039062526099552) (lf 14832853147) (lf 14832853147)) (node (lf 2056437) (lf 8707854084876131860516) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 131954482839580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 900812295054360606) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 103363488743436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 114852675792889672658419804)) (node (node (lf 8412526040113556504708) (lf 1144021519816441908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044945627757707400) (lf 1135039058768003112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61029942616135) (lf 1540156) (lf 61029942616135) (lf 61029942616135)) (lf 141304358969537))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 167128854790184) (lf 1144052856904466556) (lf 167128854790184) (lf 167128854790184)) (node (lf 14698602707) (lf 131954818678848) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368016167116) (lf 127555966140476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13959807116) (lf 3252619) (lf 13959807116) (lf 13959807116)) (node (lf 33539064504349) (lf 7084333436405832597532) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 90169080578056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 7852564533) (lf 8781695123058330501190) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282651873420) (lf 1144021518340046878) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 7084324435803647606824) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095056) (lf 8707854071681992327180) (lf 123709958095056) (lf 123709958095056)) (lf 139104664527069)) (node (node (lf 2751766537) (lf 1008911878976176192) (lf 2751766537) (lf 2751766537)) (node (lf 1695883) (lf 9297996777246626889772) (lf 1695883) (lf 1695883)) (node (lf 66527500755045) (lf 129753378816036) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506747171569856))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 466983) (lf 6862972505321892069400) (lf 466983) (lf 466983)) (node (lf 6376054855) (lf 1144030867007455316) (lf 6376054855) (lf 6376054855)) (node (lf 132507192058031) (lf 129755660517446) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187757) (lf 7822284264148849655836) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265136760400524181660) (lf 122054918258696) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141303956283577)) (node (node (lf 1335331) (lf 878300894926897196) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 8264979106917989695528) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 59930430971973) (lf 8781343811501069385742) (lf 59930430971973) (lf 59930430971973)) (lf 141304358985967)) (node (node (lf 1342104577880981538) (lf 126457260564582) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15906480269) (lf 1080987067414741036) (lf 15906480269) (lf 15906480269)) (node (lf 132506789388489) (lf 114362497499206) (lf 132506789388489) (lf 132506789388489)) (lf 3244301))) (node (node (node (lf 13490266249) (lf 3162463) (lf 13490266249) (lf 13490266249)) (node (lf 8120705081) (lf 9150539907251877609496) (lf 8120705081) (lf 8120705081)) (node (lf 8120967253) (lf 138554572865660) (lf 8120967253) (lf 8120967253)) (node (lf 132507192107217) (lf 129757942218856) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50031738724379) (lf 1035935126880305176) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100905971869) (lf 1080987066340999196) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 9445732839631948070920) (lf 140202833862871) (lf 140202833862871)) (lf 16980599003)) (node (node (lf 125905424130211) (lf 109964250431534) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 1135017068535447592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 8117450176030667472910) (lf 130307766132933) (lf 130307766132933)) (lf 70927023841345)) (node (node (lf 4094009357) (lf 131955758227542) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 1144024268192858158) (lf 14966972615) (lf 14966972615)) (node (lf 7449976939) (lf 127558247841886) (lf 7449976939) (lf 7449976939)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 1117019164512288870) (lf 7449468943) (lf 7449468943)) (node (lf 16174948557) (lf 1008916280176803898) (lf 16174948557) (lf 16174948557)) (node (lf 130307900350637) (lf 108862657576996) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1216014783430647814) (lf 3342701) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 138001394393243) (lf 9150341751067296202780) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 9372081019704308629600) (lf 14698569883) (lf 14698569883)) (node (lf 2056403) (lf 9445777904215524180028) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 1144021518205829148) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575583) (lf 9150395795362336374814) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 122055186694156) (lf 6510338129) (lf 6510338129)) (lf 141304224768237)) (node (node (lf 6912548903) (lf 954870335869190202) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 1080959579623637036) (lf 745551) (lf 745551)) (node (lf 131407277777123) (lf 1802332) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751857))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1080980471687053376) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 108864805060676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860061) (lf 9297942725255005323292) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 114358336749576) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114389) (lf 9445723872015111913552) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399830) (lf 109964250382376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922744) (lf 9150359772062875484200) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589652176) (lf 9445732841830971326476) (lf 140752589652176) (lf 140752589652176)) (lf 9445872513900345131228)) (node (node (lf 89464347826474012186542088) (lf 131954281373760) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794187) (lf 9298023798844391161900) (lf 1794187) (lf 1794187)) (node (lf 1621353597059760168) (lf 120958896275516) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3195211) (lf 11208351879) (lf 11208351879)) (node (lf 1515671) (lf 900822190256504856) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 1144031966519083094) (lf 122609976533143) (lf 122609976533143)) (node (lf 131407411994799) (lf 127557308317776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021045) (lf 9150449837458353291292) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976408625308) (lf 140746616209416) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153058410180968632)) (node (node (lf 15235063971) (lf 109964250415148) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 120955809267726) (lf 59930162274341) (lf 59930162274341)) (lf 141304358756543)) (node (node (lf 1417261) (lf 136352865214584) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1144046258291195948) (lf 7449747535) (lf 7449747535)) (node (lf 128108474212521) (lf 130855172161606) (lf 128108474212521) (lf 128108474212521)) (lf 3162383))) (node (node (node (lf 1171595) (lf 3375461) (lf 1171595) (lf 1171595)) (node (lf 12953526453) (lf 8486511163792654336024) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248956272724) (lf 1144052857240010876) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303419347177) (lf 140753327095916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10404369013426501156891) (lf 1144021517937393688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808194401697948) (lf 8486529180390187106332) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612375) (lf 1146892) (lf 140202699612375) (lf 140202699612375)) (lf 17114816699)) (node (node (lf 99517413531813) (lf 131954482987054) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 1080980470076440616) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474179749) (lf 8707754993589701623822) (lf 128108474179749) (lf 128108474179749)) (lf 70926889590881)) (node (node (lf 59927477723149) (lf 1026943873429831776) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 1144046258425413678) (lf 14966972559) (lf 14966972559)) (node (lf 909419) (lf 130857722298476) (lf 909419) (lf 909419)) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p30075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40b641d87dc8473204c11c502b900e23144084873918e21ca814c0a9204f016405d502389221d6c81150258922408e2978512a04314a4207501f8d8a1d0280ec34907a201242bf8362a01f00d4807501b8a56103a80cc7dd107621bc2075017806a021a80ac40f202708f4808c81910d9403e1d08ff2a01b07dc0fd8ea0a0170a5c71d5009810a1f4c3ea88c5118e1fa43e680fd001201aa803c6d90d45401601a806aa00714947355001918a1fa414b80fe9fff14947214ffd8a4a3472397c04500f51c8e391872f0d453fee02d838106ed3fe611286709e5f06e47974ff794e211f463e4ff5835e089a7f9cfef010d07fe38a81ff02423fc63098eeb01113fbe77586129fdb06f45b94f2d8a4a3992766c035037a3cb240cc87b10313b0e75d8ebf9d7e147c2928ecc9d7f3aec75f851b1d853aee290852b0a4e3aea0d1c34b1dc6099c1bb837903460edc1fb80310872118a7f5c19f03013fa643d889c9fcf0f4404b4fe580960d9228ac28d01dd144628a83b30a213f8e1da83bd0a1d3f8632c865107853f7e06c84629eb70c9c7ad4ee9851e0742517c28304a128a65148a249413056477447df8fbe271e46287ca9387270c4e38a2f14113f7604387d5118e1f34034486390c60e927edc84910cd3f6601e8fd7810e3f5620388d18fba20ec4374831864a0a823f6c83111a21fb40914fd38fae3f4603587cf916e1f3a7e7c28b1f9b17843724fc5844a06bc3334f75877e0edc2898fc50a19233e7ba88ce9f971f847e4c8c7112d3d767ae82429f0301f403f8f809f8f0a447824fc5810201fc18f80db02993f0e2f18fb09f830c843cd833e9f7f03440754fbd81e60a627ddc08100fe3ee612f825b02993ede46888ce9f6b06541064fb380fa01fc05b49c3938e270a7d8c28f0dbd3ebe247813d01f93eb6131833e9093231c4244fab8d7e3d3a7d4c345007a3e7c0424fa78bce3cea7d2c0db1f4710c42324fa1868a021c7cfc3551f3b1f7441d88509f37215c45b87e29f3321dc46288649087210c42288cc903f22fc40f4f9791a220c27cac32904493e4e2e781a70b613e462b486a29f1f0a3c7ab4f8d8bba1b7a7b6c31101e609f40648f6c9f171b0c311873e9f130c7c19f4f87851e1aec2f186de94670cac33549bf940628943c289be9397272c5194f718d8e094a7b6c13f1e7b096479e87f293973db44e54825864e3dc23e3c7c710493e1637987669f0701fc03e80b29f03109c05b4f7f85d609fc7bec6c704a13dee040807f1a863de66d08f77827a36327bac8d1117128a65148781137d200e45688029ee709741124f718102284637f82a89397272c3c28a10917b22fc45e4f6f8d861d0a7b6c7790ef626da7b5c5d7084a1a3a7b4c6f30e813d9e13f8250941b207445d49c7938e28343c089b6938f1dfc3c289c682a7059c6ca414f829e098c0a94d8f9b1e04746df4e0b852e382a7b2c6c70e853d8e3e38842911722b44454f618d7a3d7c12e86de915f1b0414286de8f931f2445786949ebf151c2d84f5d907e2076465881c9eb71bfc3b548278f92209c12c488591a222127accdb30a5236c27abc6bb0dbd3d5636582529ea7037c13347e7823a367a3e2c7c50fcd3d4637f86a2945f1e0c517422b8de61da2114c22904c208aa52ac28d1ea1294652a847714a13d4606a80ec836305740d84f4f886211323a4c49702211d163a486970e892d2e5488b4b056e2d4a7a6c6f9054d3d2e06a8f498862118a7a3c69d0b153be63628746907b096477c883c8b2706ac2a785ae8b1b1a5c34f844a8683163434c859281e311046a640e981e2097c074433d8682096c19e4b6596d22d7c3bc8b649e8b1afc3714f439892329c3bb8ca891271b242c447c38f86224a7a0cf271e52226644c884b916e212a79fc28b0dc93b660248ed89e7b22fc415437786960dda79dc28f0dc928ce5198a090efa270a0e9c1d304c61db2541c651078610dc27f86fd08a3118c131876a8893112434d845094f71a5c34f844683a7118c34f8766839f073c12e81d294ef0a3c3714a7594ea29dc53d846b15053ce614886e494f30a443714a7594e629e42368a7494e711c423b8a729e6f06bc79ac5470b5d3cce35e86dc9e63036c284832d08c61a7c3b54f2f807607cc796c087046e1f5446388129e5723144034f29868a155c01c83568f83021c3eb87c110960d5a793c5570c213c963ec8f23914e21d2790c3450abe00fc1ab4f1f806e06ec035480d8f86203278ec60107853c6e42787fb90f61fea78cc4990d453c5e33b86010c75202646388089e2b015c789c21d013d3c4604f8eed9dda2022787c49d07853ba601d8ee9010d3c3601f8f0b836e3c2602a806a9e0f17fc10d81d89e0b1aec3704f0385120cfa780c8cb1161214e46288529dff1fdc46387cc9dfb17e43084efb84b2206c77cc8d1104d3bde40388c50fa53bd602b809e9de7027c1d081d89de323143ef4eef918a1fa2776c8c70fc13bae44e887b0fb53ba60b887d70ff322dc3fc4ee78ab21842772c4ab0d621c6a771c1a704cd3b8619382a89dbf0c9c37f82a49dbb10040544edb82ee061c0184ed987a20d8a03cc28d01aa119476880ed07ee016c03c83769daf198c76ac1af0b65329665285b917293b4e0d385ae842302441084ed181aa118a0c0c5410b3505ce0b9818100612976135827514b9) (ReplayFast.packedGroup 6 0x6426c7c4330945351e0a182669a5f124c35147c1807a1f02689ceaf07c60f94760482fa08e199a3f5c259108a20ba2f8c8c70fd50f6672e811f1c0d0e762f985f10a8e16ca0ffc349078a0d82001cd9b07ce000c6a380031b3638f41ec906d073a046403f80031b360f9405681ff1c7633b424e81471a26044420e8021005a030c05f84651dba0f0c330851699db363c68b41ffa0da02bc05683d9073a04640018d9b07ca0f1c248852d09ae136c362870719da07fc7b44ced9d4234bc676900d201d0e760018d9b07c60e746e04e9f837a01b271ec3e31b8138e63e687d5918e1f521ced06d015a0e726e3c183039d22761a683c2873b000c68b8d9b20da000c1ce8e39074207ec04487db10f622743098dc70a6238f26e3c3d91b8e07ec04487d5118e1f341d087db10f6227430990090c2215540578ff1085219f433d8e9f20be156456c8e2f19c2402e1a4804b06c52b6601a8ad89d3f3a7c3868e9a9fe31c1c2128ff0a0131c1c20e841f1fe3417471ece3d0e1a38ca1cec0031c72000c68b906d1b36000c248852d07b2371c1e383a103f602243ed887b113a184c3838ff1073a38ba7f8c49109b601fc1a483c3025e18240a38513207a198482a4dc787ca371a758c9b9139a1de44e2487590ea229c4264e118922135a707c6fd0ed5382638a86129ad300d48044b9997322e343bc8b9c92ab096c11347e98eba088c33640039b360f8c6d0906d1b360f941f383d900061fa429689551ad202b46a14d69823232cc7048081093a051c08881130042030c05f8edd08ca088c28b876105451fa63f489551ad2350a704cd5f024233f26b4c1191a2602b46594d13893a051c03f81130a2640f48174cb39966048408f8d129967347408d8e0892ab41dc73581211a491fa608c83c70922136c26b86c51b4e3da475887410d3e1d8482b41ff829207fc3a0876120911d7e49c895b05a708cc4aa41ff8eb6412209ac4650a21000e0018d9b07ce350a001d06d015a366c1f380031aca07fc001875f20da39a469181f705a6051c09a9037067a1d1473f83310e222b82169cd2303ee39a41ec8ff1067a1d1473f83310e2235a20ffc1ff027641b429683c700061d7c6cd83e707b23594691814b028e07dc7078cb31cfe0cc43f48707052e0b4a659ce0f078e412c33e8721054a083c14b8bb283ff41b42968491078e000c3af8d9b07ce0f648118513067a35946918e7f03ee0cc40ff47e9892241e20ffc07f208a02a40128fe12085000e0fc875f20da366c1f383a10fd207fc708813b028e04d481b833d0e8a32cc57086130662384c0018d2683ff0e8467e81ff1abd38460fc83d9015e38447f8c5311fe138461d08e1119aa07fc6574ff18eb619f4289849d026a40d2708c1f9067a1d14659900f1a4e0cc46b4c20f177d32ce38787151cd91fa60fc875f20da366c1f383d90742402c3f48cfd1c2232cc7f8852d09220f1c383870f09aa35a43ad867d08521ecc3dc838f0d7e400614586e29c23019c05947e9827614b41e381f90742051c3f48e110c26227443d87db200141c61a68464a00302bc0448cae9c2314b424883c71c211fa60fc83a1073e1fa4309900f112a400468947e980fe12441ec870720961fa2805c52d092207e41f383d90742408c289900b19fa41c46b4500b878e07e41d080af201632bc8388cdea01701fc19e81f90fd2403c6938331041e256c7f08bba8fd30f64383870f1a4e01bc3f44e118e0e41e23f4c39d1c991d7e6cd83e50ebe41d46ff83e707ca07e409d83a1073e359c73581470e2a38443098895118a1fa480580fea0eb366c1f283e71aa641b46cd875f015a41d283dc25d044d41d61f283e71aa614b424883e5028e39f41e381f907ca41e43839074a0f304bc26d475fa0da366c1f283e720ee366c1f28e7d0ebe366c1f2907903f241d283cc3e50e2a39aa3afd06d1b360f941f3875f20ef02b46a9475f9b360f941f38d531b360f9473e8d9b07ca07e43af90759a4a0e847f8475f87b241b429684910a1e0f1c38384d50e1e144c6cd83e50ebe3a02839c5d70329222645f8888a0e31c3c7f8506f88621a8a56cc1bd1e1122c6458869485a70e7c16948978046064a3fac87d0fe920e623a8ad885a70b4c07f8eef107108e644b88c7047141b66cd83db1b3941763ad905ca0d700f42ab87c0a0d300941e1506790e6219a832c897118e219a82ec7b90f660a2c19b814b0446144c1de866ca097408c0a4904a80df0f3482e406d80de00040365063878a0e24828506184c60cda82ec34920ba13527cfc4450886411a1cec03d073a136c26a8119087e3e7c045505f874200f47938eeb01154176222844320993ac63ad8eb0a0b71ee43d9828b066d416633d8428a0af143406d8464a0a70694113475f8ebe414a82ac0a900420a8c08b5053886201fc232826500ba089c05450518d0a10a2827c29104cd413682383c2a0971244297875b09aa41267d1850ca08f182430386a2a05301fc8144eb19f4a1432757ceb51d620fa47574eb587be0f7475a50458cb6410e1078bba9ed312448118f690a2541060de806aa07f00b41e1503d8eca144a81dc67d20731d6c33650378cfa40d61078aaea0671be415149c7869e1a8a403c9c7100d03f6144833680070e7c44a889d118a21ec3f487db01fa000c04550319e562252817c6ff0545)) (q (ReplayFast.packedGroup 6 0x2344043517d891a20b28bdc5b91e1145e611b80a122ef3bc440851758696152c2a3803106f20ddc1fb8fdea2e714bc26d5171801645228b7c3f71e95452e1a5914aa2db2024783516b87ee0dda8b4c28301d5459e24e8154a2cb00e48224f1183ce0f9c78851638c0219b28b0c357109e21443fd87d122bf05c48aec00b00d540761bf901ca2b71be41524eff9dfe05c278dcf1b02e13c9e0f38f26a1b70f9486d51598fa201aa8abc49b093244d28aac7eb1185454e2a581a902c545462fc882aa29f015c1f3809ca29b17e441650f1871a43c28a5c3f9209945262fc81e703b1451e10c91458bf2076287ec11521fa0442789c3ed1e25450e13886d2a2830994113513f89b6135c36286f50d450c9e37f83270ed144f624b8155064a045289dc8a10e3144e6218844aa26f128424f91358ade160435151338356153c0b151318bee1214415512f81b6119a896c5f70c2144ae075807aa2531b0c2c54f278bf23c9a893c3e91055449619182a2a247055c7835121844602a41968670a23f05240a58266a23b10e4232511b87fe0f0a88cc3c3022a1c0415151178922135288ac45b0879444e0be8030906f0a6441b8694a223096c0a8510f8bfe0762886c05d00be099a81dc3e52075351e0a28d46a21743941e1510980460652883c45d087943d61a590f4a20b01941335103864a0a8a880c6011e1f020478750ff89ba045487ec325206543ee874808494e70fe453950f98432056477950f787ae08140238096a1eb180475750f383e6021a86ac6c121a943c61e785771fcd439e8738ef498b7115c2cb8c5aa1df0fac09e80a0a1db00f40f9855b21d7021c874cf9d06ad439e3f087d5010d439630290e38c061a8a870c36d0426165433550df88ae0daa431c1e50bfe405c8168862a1bb34bc35186050785432603f84010ce618042bc90c8a1b717fc41650d986920f3c1e150d78d42118a868c3cf21a140be30083f90ce640ba85dc3eb2175435614286e0a1a700ac0c950d18b0a402a867c1f3036e38e441450cd850a0942865c36d1f363bd2864c56d2181431e1e7856f0b020d6469784dd0c3a0f0a862c49f0d45430e44388810ac143061e98637113b1cdc3928d2f113a1a8a85fc323206542f656c8e399c72405a85dc13d013942e63e98ef1214142de005836ca16b1cac35150b387a642c6398863691971f6c3e9880d1de2232a857c00b013d42b61e783810b0a3f9a77bcef71e0d42ae85087e10faa0222854c76f0f71429e3e9808aa14b012c2c283669f2315d47c850a38ac22176441885ca143086477a509f8f161d0a84ec3a7076a18ea84dc213046d426677b81d8a0ab0fb482a50978c0219cc31d4f01837a01ac7808354a12b1b345175093891a040206fc45f01bd42461aa8853108d423e2ad835690f305a41ab485989da21e442c508d879e160431f86c506cd422e3628742a113214c3e55087886a0312842c00503b1420e3ad850ca1031c3430a507f82b2076283ec5a306e53c3e1fe8f0ea0f30d8483bc6c90b1541d62aa843f06cd41b63868612a0d73d2c1ba4f6984323da43f0809e9ed320242fc8219105a00440ec4f1184323c447b4505f800a0d5282ec1d9101e218a82ac0511e25412e1de86668adb057c2b65049914e221a41ec275107941162208354a0870574018503d8ae6161c351483d907a0cca81dc59706d940de01e8354a06b115c46d502f8b4619aa811c0510139403e0fd9016a01b0fe41ba456d8ada167c2a9500987f601840544faf80ea0dd27b4c5f90432076a75ac6ff064e0a8a689c21d1de92a0e09e8faf00120272539c5a306ed236e02b836a91b301443e98ef1013d232e04f800b03b123261e68fe6918f0ff47b448c58cb22a0a03cc43100f122fe1ed8408916f0d1483547e988021fa245ac3fd207522ce1fe903c91631b3422648ad88fa29ca1aac34506a90d4e1a2835286af0d141ab436d868e0db243ec5b718e90dae1a3836a908b344c1ed8eb490770ff48114837908a20da402c84510091efe45f87be901f20ec40747fd90761ff23f2c83b0fc920b6463882c8fef231c3fb47f190fa1fc2441c8ad1105229e46588b09143232c4644881919622023f7c8cb0fdd21ee43d88da9123229c46c4877916e2242438c8b710e1215e45b8856905723144154013918a004a430c8c51141217e46288768d2b22d434a485d91661a521d2c861074920b642f83a4905721741d24259905a09623dfc82b04b1004e3df80129deb0f9c77a4fe7808a0d8a7f2c07d1fcd3f3e3d68fce9fbf10e47ef4f8d851e3e327b0c3491fc917162e28f608e9302043a441138102044a087c081021d04560408114822f020408b437b86960dea1b9c34b06e53b7603f8edc815301fc0544a5d84ee2972088c081022110f61a6843c812f01f404b436186920d821bcc34b06f10dd61a583748aa70d3c2a9435f86920d7a1b3c34906cd0d961a4836486c70d241b14ec186923b027c3c79f1f0d3b661a48ed89fe310fc26b4879914e21e2780c8490f993b0602583cd088a161c1b34eaf87f20f0a697c4951a5d215622b83a506d6217c4638854915321ec4544ea18ad615ec3514e5d8e9a192a71ec5f70c95226644c86109c0f11bc03447d190761f423eec7dd107621bc204482980aa40120ccc2590d2a3c044144191838e099a00dc1990036) (ReplayFast.packedGroup 6 0x63a962c12d255d4b0e0948096a583056478350f3807643ca95fc73b0d454ae624883f125714af624c850ca577091c0e3818ea57314b42895177a0aa08748bb502387d6408a95bc219256b4a4c8bbd177046d4abe02392aea567086411b52b1877619c2957c201012d4ab62ff91dea5574634207508980aa4222954c2650395422684488be8c8f058c01844ef80c221b427788a90746191a833d067096d4a9e1dd8030a54b21c44344897802a225a951c0230b260dda950c6491157203c455529f87de0e1494ec05b06ed4a6e2a385aca5330f840288409211346340354f0980aa3c24844903aa52f0a04126529580c229ca949c219013d4a462c185710d4513be1fd886d10ca22a442f84ef09d604ec22980a906f6084c2ca864c881b147420651ab875646aa1b2c04506c94a3e1cd83ef072d4a3618887eaa517067c944c5410b394a1e20080610b520dda8bdc03910ce2194434884910a61f3c8bd8356a50b0f7c205503f8102128414f903e91b70f9c46d52838bf23d02805c3c520154a060f280868bfb17dc2fe90a2a4ff18041e991bd1c1e0f0a93ec57907ae081484b50e180ae3bc442990e1013d49ee0c9801b02be092c35152798c2e187c59e527783ce17e420590650c2149d601c8354a4e70e347f35205878a0df41af48db90a63bc402b88db013a114c90251b1a3620602938c3d3077a186426e526f80aa0db2936c1b700d549ae0fd8086a4d315bc2c08d2f09a93fc608c8ff0a4cf1bec63552658862498e06d8462a4c315e431c525f878a0df41b0525d893a116c92dc0c3087949661e485310d0610a2792cf250115495e362844aa4ab1ccc31c518b892214bc8c5525386fe402a882c063220949461e88360a35304a48d4451580e614526fdc07501d136de6db8dfaa49f046c541524d959a2b6c1568ac4967f1b4459f4bd980920d9a5e8cbd908f62f42925c091041d4916190924490d721ac203524995ae11ec56f4eaf86963aba0ccc5410331491e03083fb06e941f61fc907ca48b0a2419d524381aa1192920c26304b603ba209c37508260fdc29e503fa07e045291fc01522113f7602880351fb948f61e68366a47704548818110a47300ac0ca523787ce236a91ac3e1080d408e09e9022a467132c918c6c50e7d48be27e832d0ed948b621380b7067a14fc915c3d5025a025a8b5c46522d6118a914c4631159489e0258366976f0b1c16682bb18012e865d08ba315460ab45534ba397420ac415b8ba2975f168c335822500c2118c1bd4ba1954a2e841618bae975b489c5df8bad055a2eda913d227175e0ae45d1522785660b145d040d387720efc067c0d3019e00c2034c03900d1489601e8086a4470f8404f522183722e42541ceef1de20fac541521f8aae0d5a90ec6752389486e0dc81b7198948662b48d2ea1f700f487d521780ae471a90ac0d9006131762d4837a94df1b341294a6d9142234a535ca6b18ba29b42388a6e98bb11d42398c6294d73164535847d18b902861f080a0a427147c206c3dd081936de6db8dd321da34328a1c3bd075619d431b4fa18d5a450a780c7c711992c1e2dd8b06991f00f47d04c87806e320e028806a9903018c1bb4a7580723c02456ca75115a3204239846f190d32066418479191d22b623d88ad08ea3202908c5c71ebd483e5b98c690b7a31d2906c7d3010d482e1f9867d085148262fb83df1055481e09d845309e1464e8c9840aa40b04ec2874f259e4a12d2901c8670811480624383dd1059137e02b836c89b313641d584dea3ff14942034fefa05a22aa43acfef011512e643a84b8a3fb0d5443a84b4a3f717e40ee51f980aa0daa8fbc5250882101c8facfdb06a947ce01e8084a3e3067c2dc81bea3df063c0c985d5115d29de3b6876704b61a5c37046418bce29da31cc639075a19028f6c65723d706bc2d751e9893a044a8f3c0310352099a37bc6f50dee0f0a8f2c0a502a90c5e18b8750a3c716dc0c051e1802a008c0cb51df8436076a8eec38700b629ca8edc349079a0f0a775c03b0ab23baa3e0c3450f814766174833aa3af1ba43a851d58d6209d41628242a3a71e34195865b045547463bb91cf861e0cca228c6970d3613dc22851cd8caa1db2638c30d066531ae7f0876898cf0f147f34b7585ee28ba5b8c6c7145d2dbe6338b7516e216dc5b74c6798d616f42dd8c6698d731c42dc8c6aa3970f742028f9909d547261d088690811471e1f08409232a027a8e2c6010c79470e379876aa3831a048dfc3c9085146f624883fd078546ee01d81fd010d46e61ef8408a36f40ec8dad187117d468624291a0a3670ed47f1850d065a1da28d8c15b034207628d7c6010c6d200e4018820a1ff43fc08851ad892246128d5c3bd0c7546a624b84d6a34f1cc43de51a58a5e420a8d1c4970229468638384daa1070ff484140f790121f542fc81ef105a022404380f7000a07721d2c3a5233f3c8c25950e38c8218ec37a90e2a33b096c819519b8aee425a8cbc7d5232e219c20351998c0a180c22284430d45465e02a87d30fae214c3e7806908e60daa8cac7e510dd464e4158864a32307ac2fc85590c2246243fec7fd113d463e4328404a31b1f44437517ba2f60db2504c1e91411462e39884d4a31305640b8518790ae21a28c2c3ff0a1d460e83288bea30300d4775c6111dd6021a8bfc8bf11a3))) (q (q (ReplayFast.packedGroup 6 0x4f029e7c3d5279d3ca679485a3203636a46d086790eb64f5c41d5275996a219c93a884922ca367a93accb51b4a4b141ea8867109249d421f8fc910ca41249f383dd279f1c1c6cb8da10e1e12449e78da8a7cf0f547e483450bf2453482484850e0e137426a81291b2e363438793711b5214bc6d04f299e52368a001d3e7117e10242078003258a149472853e79b3601a6433884924ea21a43e7886510a60f6c8fc846f00d14f964249164a7c70f6c8fb53c180c20fec2d1837b086201fc24893a90eb6117c8a58669032215f436a86cd2781445688a86a2a7c345740b753df82be154a9eec6db0bd54f6e2fa8eaea09317e40f38612885f10bc82453d98a4a103a8b9c49122e54f5e0528668a7ab168c1bd53d383f21c549e8c5f70c254f3e29784d4a79b1d8438250c38a82430c2cd53cb91162302453c8a7110e3faa9e4d0310175417e423905ea78f123490453c588ea27da8a0c26322814f0e7959148a783065401783c30cbe194c2f54e278abe155c71353bf8eb614bc3dd53bd84ba25529ddc2c51419226601f855f03ea2262126c17f05020bcc12653b9807e47da9a5c4092023404411b4fdb9fb64d2a9dbc26102a14ed60e281c104cd4ece0688266a76317e40f5907e9e4f155c2fc81e71e4e001444c53af90da22a49ca51c99e4200fc2af81f51096472444c5031815633fa793cf27206245229d6c323044d4e562ff9394a75700ac0c753a982964e9e1119008a74b3fa477e4e0983f238229d1c03903ce06dc2af9188a7433f7c0184efd83ce3bf2961c3d525854e7e111814b1db906460e18190a73b04a424b84dc836316940d8539b84024d6a9ccc129092e044a9cbd13f07854e5610d8648a7270c7c19b533f87aa4cfa9c8c043041921864308894a71f1cec697511380b201841cb47e78fce36320c6c18d2225434e00c90d2a71b045406190e4a717123408e84b6a713051c76e93878042045a9c2c3ab077a18f2938c3d30c7249c431f53839b3e04846cb4f9d81163e741aa4ecb87be0f7476553818a3a14a467b537f807a23464688408a6fb337c2948cd4a6f714946cf53798a4639ca73ac51d0a5239d29bbc1591e35443e0ac910ea1bb0f4c86e537587a618dc1de84d4a6e70f948fc5371891e20aa893c4870bfe449a9b7c3df1b4d380608e8e00a6db110464750c5894243129b5c7d510dd4da61aa93679fb6103a9b2c3ab26c70ef431f486f90ce1032407c80f10dd4d861cd8376a6bf0074017818ea6bb0ffc054535b848e006a9acc3a7076a18fa9abc6970d3a163a9aac13105f54d4e06d8266a6a30bf40838304a69f1ccc8e14e5d87d239729a6c357260b3f6c2064f1b807e3c6a5dbc6af2609210e3c0884297472edc5d14eeb83fa3baa788c0571e2128361388a0ca5c73ccc971503587ce40d2941c1e72505476613f91d8a3cb0ca48f2534b807e423a9a4c037211d037e03180dea5d30c3c97444df87ce137a945c5b9251549661f8925898bb0fe462e4feb8b723faa44cc89906ad4d1e1ff814b065602a2962c3d525894b4e17492d29f8f1e847e35251809249425ecc3d117b129be1418a6e96eb1b1c5ba534581aa3e8a2b6c6070ad93e3635e8f8ca67b4cf420452d187a64b429a1c25100354d061a583c2a67f125c757533d9fb60d5a278c74d09e14cee13f833ea6731cf499944ed890e13b2519ca330ccd47ce2a385c91da540de1f091f69fe340dc7f891f29fcb01247f2533787023f9a633c38b18cd01a602a8068a66b0f6c9375333892e04ac26e4f9b88ae2c9a78ac05707ce3e6c78a53318d321af4997c5b30bd94cb614886e0a6570f848ff5329807a47da993c3ef06e945c64328ef110ce202410c91712525235646a831690171fe4405436b9c0e0daa992c4bf07854c8e0fd88b6a6430f0c4e3c34d138d41661f99058a2b306f48ac8f28a63f00e48fb531d840a18fa8c8c03723214c6e01b81b721114c6635f86dca62f43843e5504d8692110c25e904ca62b0e242bf900aa62719ac334832d0c124c4627e876aa32306ec8c8530f8f9e21a48ff530d80aa437a985c3cf071215dc1b1486b896a0f74791886aa14b0f3c8525309808a0e041b051a987aa46a278dcf1b06ad43e60db81e100a200dc03587cb1de21f3440490f89de708647795159a2b2214297bc43108c119be17190be8cd319bc1da8668941b4bdc5068fa0a60f0f5c04b50438696019482150df87c6437a701c0d501d519963308665078533b6701813d1c691c6e376871a996732cc67653058592183c38c53038d5216f4980c27b0da53f161e083b700fe3f1411452ff9f2e206a536ca6d0e314bf635f8640a5f71acc121484384ee1a9c15986ed0666210c38c52f98bc63cea97bc6ad0481093e363824ea5eb1e8c1458f04a5e7134429f52f183d6348a977c6bb0db9207e40f8242a5db1bb414c52eb86561db2974c7770ea71ba43a952e786460aa2972c3230cd94b8e013801721aa3cec0ca41db81020b8c7a641019e563bbc0ed81d70746003c08052e18e36228445d52dfa32a43ba96ec6cd1e9d4b6e2aa90faa5b30e0c53952d78d820a1437152d5850a1b0412750e187ce4382969c6cd1ecd4b4639e863ca59f003404f50ab83ca42aa81dc34b069a490a53cc6bf14f13e6e7cd903aa59b098c23152cb834e0732964c2ed06794b1e0218247038a) (ReplayFast.packedGroup 6 0xe0402d9175298d53862aa8bd8a9bf2f647f2863109b9537689a8ed88b1715242c550af83f6086485754db800602d28f4c13923d15366103922aa9af0974a3854d5a332476aa69c01500ca3cd41b154d1828e144aa67c07d24a23e7e7cf94aea99b081ca65c73324395326298920aa98f4cdc83b9308a98b0f7c8ff54c381222a82a60c03501154d7609392aea3170f4c8c5454f80b24d720d5c1ab0a9e16c242cc3eb08ae216491b51398d7e44e2a5fc7ad0baa1b7aa5ec28b0d7a1ebc37053bb8f024eeaa5dc2891c0552e61208803037d52de13782449747175479948a78a82229a5d0c58518cd2b2e5d08ba315962b041578ac295970b0415a8acaa96b2b1415a82cd159952ce301855281db0994076508781ae0414843517b80aa0f6c8bd8408a96344d499b4fa58922420c7d2883aa95f0d241e691bc90bb115442e51098086442403d44fb89f613d41e154ad8b0a012c0c954ab87a61cc490e54a9823a0212a53c43901b2031299ac6bf0dc146d68da933481ef1f54935800701ed07f601d81fd1dd60e8446854a580c20fec1bb506980fe10048348edca947001478354a1889a1352a4fc6e10bd54dde0dc9376a93b4654949549ba372465482a54998c020f4c8de5495879e5252a4bc44b17b152562bb837f06c5524e3998208a9233c1c10d902ba05608daa47d1c70002504aa46c403016d522e04c80b6a9131dbc3d95027a04e3b72a43c3cf0aee18daa42c40301754ec677693b0a90706f484454818432485aa3fc3d321e948d6432923495c32b8415c8acaa8fb100c29b547b8d661c6a983c207260d502e0488138a1c70f4c87187370c71191e03083fb069601fca0583771fbe169c32354798aea4372a3bc6e31159482603083fb069601fc90453a180c20fec1a5807f07364826a0592a3274100360069208a8eb036c80454739e921372a38c54d0b5d51b62bf946ca4330cb48044249849215f400d5183a3064f42900c575243121be900886ea8df051c054546d80960f341b15185893a051c8c2546b8a5e1122a34c73126e9513e1e9944ea32f465c0435467852a519a9c3d3870151519e0a391e8a8cb12740a38110a8c7152430550b78d8e0952452c5f707ca192445188a51012215c85b9144a8c3164c0b190d706f54a863688c94a21f17fc950910e96032c0454e816b158d25a64ab816b12d1517e34f874097ab2e9c59d816b17a95176832912c83d707ac8c448778b7e21dc434545b8a3a347a685c4411a1551661ef83dd1a79515e1829351026151563028768a89b12441e9852f2899514e2269228a8a30c94154544f8e7a5012a26c7311f39512e27c8462a57f1ca495f544995b62bec3bb8afc83bb07741508ba095671a643054aa39c6a36f20eecaa3022a2a9c81982c5156503fe30e84d481f703ec07f800f07460772a23c49d0a19459e8b381149fe311046f848db878e236c29687d3108e3fc29c0c2d9022d4c9e02d8385264d2e9659c816b17494d061ed8406a5b7030c22651e7a3ce06b4133528f87a618e49c292db09b533d69479341072d236e1f8852d11b533c69c08cf10a4633d271acdc90a4638d28cbc3db232d362e1ef8d8aa5b7046496d4e118a5a3842a22c38706e9510e0f48e28a6cf4d9c1ab54418e7a0f4c31f52718e7a49c2a1fc29101d550f6190866ca8770c940aa4fbf85223efaa1cc13b229d50de2668448a86b045406186a2a8670d3c2a683c2a8633c1437086bf09b950bea038e6ea85b04ac3a441b180be06c2a15c7a121a9202e4059188a853128c1e154278e0e3e72a12c70f27a117f62fe9423915221b48dc4f719ee20beaa10c3eb10550de602d8378a83f441422f837aa83b04846fa44b3874612caa0dc4411bb1236e24888daa8331a7c22654178ee630e2875c55521d550561b788aca8270f84468532987b64ca2465c8cb010d42be04387db0fa6203477890af228947d68fa8408a8231f8c42b9034a14f40cc75a87b882030a5c08d8101214d503e3ea88491fe1026e109813b013503b612e80eca81b0f1c299920aa81701841ba4f9d807a135426d843f02323e72a04c4411b3d501624b812b09b50dae02a836aa0a30f1c2999050a22f0f1c2969116a6e7115c5e14e07a6e60154703400380063672a01c86724254e2624e93888007000c01e8da524d61f5443391b91b4e000c6d281fb007a45fca018083280a366aa03c3dd0a3e3f62a02d1dd0175500e001921fa43e3692a00c1c51dc5487e01e926b0fae212c90f8da29e1306f478453ff9a8e40229fec34f02be00c29fdc12f09b14fe62de8b00a7ef125c08b53ed8d8616422fec3df27d917ee2fd85fca7eb09fc13353f390164ec29b8c3e926e14fc614b92aca7df196c33185eaa7db17dc32453eb88a604ec27653e988ca145a9f3c525278e0f7c8c750dfa426461c86f461583f21c5430a53778ab607849bb515d80d21022803c2670322401c2f54f218aaa3bf2001c0031b3920ce40f88329e370cc473147d180723c842af81f5036e214478d87d122b94f5e3d8833ca79f115c4e853c986421db2001d03100064f229e0c701054d4dee2d5837aa4eb110429293688007000c6d291c91b293ca603488be8007369465a800324ea103c9bd840926de10241ee8f29109e3fa4962928308120f741ea804720924f3c20483dd2036368c6d08da90cf2)) (q (ReplayFast.packedGroup 6 0x5382acdc3ef070a10a2accc4cd088d565e2658446ab2b087c01d81e91195549e1e39526a6c301841fd9360ab270fec03092470b9a0deaa9ec5b92a79236646c9016ab23109c6324b6596ca2e643bb87810f063272402c0351e1109ee353827b0ee620144619300ab1f1504ac6c88711021592ac5cefd1f964a4aac4c7811b91561e1be8ed8a0ff204c404907ea2e30f848b88408a76308649d890a0ab0b142419680db0ed61a7c2345583862a0324413510b8b02442aac0c5291c8155fe27f8e0eaafb0d64224557b869a0d241d484db089d2c3657b8b0d1615162e30b858aaaf31c144e35577867e09840e6557596fe12c45cb556d863a0cfaa21c4210a794d8e190876aa54f0c843cb833e9d2f1f9c67f4bfd80864d8a5c0c003016d2a860f79442952b12bc5fe44ad895a4a9c25784ab152912b65c08b8d095a2a8269bc77f0eea2f8a694ce971a6e07d469452a7aada2a5a1e0c3c1254d4bc69788d14aae7125c24980c4aacf010491553638382559a038c0b700e202a2688cdf5023a34429acc3af078218fa7dec3a9077618fa581c3cf06cd2bfe9ac81ed26c6144a54fc3111f792a6e27383190ea52a6654c8a9f16052a6657f8a990b6e2a6a57fc5bb0b7a2bfa958c3b1256154960f6952481df01cc077427b84f606740df4c698efe1dd45884ae7892e1352571cae715c52bce57c8af30b7a2a5a43ec87d18d155c61eb86369e5b147c796556f82be1a8a702ce2f1c86047c702556d96fa12c45c641ed874e0eac289410183da0402ab5c31f02a12c4e3bc8b12aad32be457d877315f94dee03283f926f52c363bf8b0caacf05740c9556587520ee426b52d58d824d0c96a556386f20dd41fc85929c1b38dc706811f1ccd2a967068d211c6e0a5c0f68aa4a83b410c2d74b0796162c1c54e53f78a222a146e053f586424fd25c8cb91029931be1cb8399078a489a43ec87d18dd459e09c93f7025d32963b98b8e95cf2a4c2de8ae6961350746884a9f961216e454f4ca3954216f45874b91a2ce043a578cb91194a328a577c4b1095e279a545c31b05452a165428a8b15de13a457e4a8b89ce13945784a85950e2a142718a8aa3af0dbc232513b8dda0c4c8eb88d303ce44ea116c1a5014a08b28c3d187246d3f6e7ed92129fc7196c1134661877a145c7f18661065614c43b455618c120f0a831c53120c54e2e293870d2715557e32b9008a8bb51748dc40ff87aa466407f8bd8a1070f9c91b950708a60ef484148db8922236aaaeca33238543a601c90e9202d432e02b83e72195556e36e8f330d7618daaacc3e122e2102aaabc809229a086caaac0112291546e0bf951aaaa7132c22455518df61d9a8fec52723f9553e33b91be9e3b01fc2008f1caa9b0a2ca18554b89a20bc43a255498d5a3e8489d88baa7c300dc40988150fee1f3c9f0551599e654546724cf3837206dc6794e159d060a5c70a4f478d2e3d1a622c54b02c5305e60b82ad1889551e27c912eaa8b1a8434e84a2aa870a5c70255418f5e14e2a14c02f02c61a8434e85512851328627e815097270d2caa04b9199422e442db8b92994316f42dd8ca099db33b46ad554187de0f0a1b8cfdf00620dc406e8466aa7f019c077553d82d636d2a9dc26104b6072a8acc03922b11ff60f587fd1df9442e1a49157221554e608f8297151d54de8ab861f21b154d68a7919526814c8639286190e6e4c82a99c60107fa4362a98c66d0cce06bc2d8552f879e4c22a96d45d250954ae82394aeaa531beca7755278a5a54961f88428aa471b147a74edd84463b72a90c43508660452a8fcc830f9a21249a4551d8b7a05ac9dd551b8502093a709c2971c25473e3318f369ebb0a041334c0184d63d748e742bd859e0af460054eb87ea10a27a1c2af05920b046054caba9d63d0c6558c4ca9c70114a714f0b806e3c2aa58c3cf29615466022838100b601ea670cce12a2f06dca8ac1bd1b69338667581b919c153ae3a594eaa9cf1deca73547b857251ea0e1c27518e106c60e181b0a67f020499f48438612210a86dc34721b54b060f092c0a96715c4a5954cd815a000aa5fc28b297d52de35c94b6a3cb0f5ca664249838e092288ec0d123c9322e06d8c8aa09b036488e4baf87f22eba264c4c9209944660409118a18f0d2486341a3a20a068a277c3e909dd44fe1de913e9ed3079c7b4551380723c22a88c6fb0785543e5fd92eb1931543632a850caa171d5c33355098d92112aa83c0570eb60ff4865c66d0cce084c2ca90caaa0b1f5443393d89de700040028ef2a0d70e0402d81c90afe1cbc99b8365074e41aaa81cfdb081149b601b926ca8f315a4a3c549580925252a59c15f0b5252ca643c1b7190d471e10e91c6a6db07949b6487980721f3c425887919053bfe01b8eff19053c3678687cd0f961f3c424885310d20d548fc846b080d5406102863aa9ff28cc11254fd8b4643d4a7dc6671466383aa7cc04926154f9682a93e50fc11a663508699089553de1c49058a9eb0e0c82c474980c602fc1ba80db0e9153ce1b994f199023d22645c4f91e9132261318224987f322461f8777191553be32d94ed86561da274cc7751d313a5e0f981fb1d2d342e6858d04a9d73d0c65594ea845b0ca41164cab8ef632aaa75c773189532ae3c08caaa9d31dd462154e78ee61de462254e58cbe06bca3854e3a66e) (ReplayFast.packedGroup 6 0x142c7818b1d05ae13f43b084fb134a11f447449a38ed613f428489a314c611c453049a388ea11f4611450b86421e6c13e833f05163c0c58e82d714ce142c3b584fd0a1230a42398c248a172c7415583210f3609f419f826905160ce416b8c0905de30c43598f0305da090c40d888513560a1c5ae8fbb04ba097c34e86fd0df6296c61784fb0c861d847f08feb02aa054420f80930c5a30b4051811501763dac00c807a89f71bec37e83210f360cfc7dd93c90a16290213ecb1d05de0b5c15583210f360ce413e84fb134230244d58b25186226a413792fb103628ec34e86fd0df628fc5f689a3185e296c12e8fc0947f1e6c32d93c925e21a2c316911b045128eea77876917da19544d18c2e93430a2c7e048e784de090a282c28b0dc113ee3cd8b1d05ae0c84781827d14ce3f3c52f427d86421e6c781827d0ed21954a77876b163a0bbc17682d705560ce419f8269050e1414473960f1f0213ec23a89a091cf239c5a48b1b18162f9c6028c0301921a9c0ce83150b761dfc8aa86d291cf1ab4121881b11ce2d6458a8b4113470684ac148e78d5a090c40d88e716462fac0ce958291cf1ab4121881b0d9e28fc0cf958308fa2fa2282c6550c8629644748a3b14d2239c52b8a65148606742dd84fb14c62c7c3bf86931f424f2c2cd44fb8ca2109c27d8093204e02da13ecb1d05ae0c843cd83390a0a09c413e8a588a0b2c7416b83210f3614142138f81134623a429f853d28aa1d8434549a388ea14fc29e84f70ec22684a2a868a8a0b1bec37e86e70d3a2c7417782ed05ae0aac190879b0672268c19f825d050e296c2828b1f16622b3a58fc47d163e2992282c3210f362c7416b89a30df61a7437e833f04ba296c1438b210a0a309a4d1c9a308fa239a598c6e70d9e2c7417782ed05ae0aac190879b067228fc2828b1f08fa28ea58fc47d1486296453485bb0d5a1dfc25792e10da5141637d86fd163a0bbc16b82ab06421e6c19c8c0316ae26945318c2b033e4bec60f847510361094611958317d2196c9e4868b0a0a18b41e14b1d8f360cf257ac19f1ed92a265988b8717f2584457a48f7a5e2287c500847d11ed2a1e3458687084a17ba52dc655239a16cc1a583f714830f0c978862d0d1528fe5928b2108fa2902443c03f23e909160cf8feb111a4a3406480cd14b63fac443881d02d61adc1224a399fd6221c40e8a39147e2c7c23e8b1c94731adc0b58241056e2a1c544847d147158460ce8f6c867309fc1738338ac1f13dc9b1560d835e099a9c9c4210bae0e42857cfb927253bb633381af0cd92f8e0d585b1069e00c2348c6010ce6199a2b3c1fb043242bc2fc80050002076477692928ac7158c34885669017202c96041ff808a07fa5dfcbbf17c54b7e96f840cac170f4c4e38d2f1e395826a998f1cabeb0ee4afa56078fb643cab02c1a52765580e1018638a03340648795601992a325c3c08c40abff3f5487955fd8a46103a8bac3cd2612110c222933700b60e0402283bf092a45d435155fb9e664c6491e55f99faa49aaafbc3cd008a0e3493983610ad615ec2218d2f257e136aafad5330c6d57ce22193979a5e4e5a64fd1350c6d327634083ef070646fa623cc9d193e1e0462355f19a5e110c82391daabdf097c12d815497cb0d647a74be18c3a18bc1e14bbf97c22efc3b98bbc97c31dec3bb8be097c72f945e0878117c554ce24983bf076651e28abd1572a6557b613f82870329542e01c933c9f7b57a41018fbc8afb0eec1a7834d076215f42e3950b0d4557ae38f872b138d57a63938739138d41fe83f8236a2c300e48b0510f83c2443aaf3c1b7006e467a938c12d24e1407e37b901eabcb098412d81d0abc70f5404b50eb807a1cf4968863703be43aa931c55b23111fd6280926283030684322818085330c4414c813f0fea20d2af0c31f02a919363a68e5d0c9a0e8c2ca84eb08a60de21afc3c506bd577e30083c90cee556aa10c4872841464e28e84872325577624e8110abb714a4719486b8a3a121c43551818b724602aecc05b070e01ea8bbc1f5036e45daaebc39b250d203e40791b8abab10dc27f84a2aba71bb454f52f187e2107c1e14aa195424bc2ae8c58d17b1573e09591a2ab9b116c1bd522387e212641e14b11a4462c443be8af8a4471dec3c28afc90f3014443c87e32445483601e920cab9701f402083709e2f0f2478b515980a24562793c2191e4d57263688b94ab8f01942d58376a21f086c88755c58b2e086c45255c388021312906d0e12419570636295bf8866112a815d02b2581467e0288c830fbe3c4a44dd19f11353f5e2928fd6819f033c07555bd871a51b2addc5f91c11131626684c509a601baa8fc1bb2a3d132622284c8ab730f146338547298d4c5e98b806a92df1b444b755b7878a0e241b154a383ca528c940485190a240b4adac03d250156ce1cd9246ab631c9c35155af8c0214dc29f903987fa19d481c5325861a3bec96a44cf899e4c92ad6c32b0de6470c115874329321d02ad5c78b238556a614586deab4f0a2c3d79334ab4b0c84707545587a65264a2a84fa80e301c405d53b386524eca96ac6b3058a0902142c28525a9568e266853aab430bcca0550cd8d82433290ac6c1050a094a06ec0dd242945ae218916aa2b70b948ad559faaa23e1431e559da1ee0f542c290a52332134c98e54e1887e)))) (q (q (q (ReplayFast.packedGroup 6 0x90c3e388cd0ee2055414886bf18ae1a6c06881c328f6308463c83250f5631942358c5f1da2490c283910506ee3b8cb0687dd16f1070e35f8c570d7631fc2558c650f5631e20aac6c118261afc62b86bb18fe1a6c53881550ee209340e18c3c849b055453886bf18ae1ebc14141c3858a475440e883f08de070c62f828d165905560aa8c3d14e20b6c1268b2c85b71afc62b869b08de317c146c26f050711e4632426f81b6512a126c6c118261afc62b86bb18fe475441187c504de1af463680c901ce31e497c8b7902d606d499241558d82304c53886bb18fe0a2c79f824d02aa20843e38883119a0a341418f8916590a0e9648282851b16d435e8c6d0d82304c35f8c570d7631fc3528bcf0c1e05b42b085630d26110438e428394e2304c0aa881b1f2e2bacae98c2106360cfa126c2ab0572308418d833a847f17e483f40ef851a03ba049c0a5044901e661e807918260c1c1418bcf01260aac11f8c7f05960acc5758c21145e093434b8b79046644945fb423f96ea268c5758b7905621ada049c283179e01e4609830718fa319404982f5212a08fa049c283179e31f403c8c13012622ec4508c3d18ca1e1463f87b70d4e372416d82f318422bac257871a85070c1c63e80791826024c4618f63187a31943c282770fda0a0c6388333165a0c2c11a8bf72c0a2de23f6c2c9058e31fc5ba8aea860f3fdc632409398ca245461e8c650f0a024c5bc89a5046a2f3a049c4710126317a03ccc7d18ca01e411fc47718ad024e0398a5480f331f461e8c6508fa29c43c2809308e2317c7d089030d5a09dc03c881d107e08fa03cc5b513c609040b281b916f20a349658078847f30f4481878504ee31c41998b2d060e0c2c5fb80a51ee62182049cc7d187a319423e8a7112061ab43c282771176230c40e8f63048231c41998b2d060e0c2c5fb80d102ca08fc4f18515014a44745bc814d0fda059c63c8c6d179e189c10682290126194c787490385860b14575890318fd26a62698ef8920711dc62b847109a61b1448149a588ee4c0c62b8c6d031629ba083c107064a456a4d1c2f52a35249e0bf9296922b11f45384659818e034432c88269207112c2188c5e91c31eb463c486188fa11c45388e0318bd1fb6609816b18fa16f4a8e8c7f0fda28343b8878518ca31e41f2823318e62fdc32b8235179e18ac213868a8fdb547463f82ad058230845e7866f0fbb08cc5fb42e784fe0b9c19b46b7846630843378bf681df03440774659862a2cb22cec6bd297d0f961398541033e05ac35b82411036208444288831fd616742b082330bee0f9411a8e3d10c2184a328c49109b513d63ee8088882b1fb49764341a20a0dea19cc6bf2b510a66a888c6a84fb03cc14c4245a21a02a20aac26f25f5029e0aa80a706421e6c7818b1d05de0bb419c833f050e0a2c13e807d040e080404983410d16195432d8651048a146420a8fe11d5e41a429e853f09c21d8426e89c7087e1b2427a83490cb236c448188e11227157c6f348e1942a263c48a89468cb335d46e98ea327623a2227ac349081e219c42484f51ba6142eaac8d4889eb0d5401f8d94882b13d4ad242458f362c7413e820706420ce417680a702aa0804047809306821a3c34586510cb61954321807d067e0a2c143826904be3c0c20a85d70a1619641dc95a5237a13846cf88e10a4a0912470c2450a4e398a122c8e11226249c1228b83149211d45c54927992229f423a8c8c92272cbc51c8b1891ef03cc6c648e199262a2453f46598cb20c843cd833f0516097c781850f1fc24d8c1a683490d2e514a285c6512afe3f847579070882b1e6c34586510cb601f4190833f050e3c0c20a957f1fc241a4012807b017110563cd8321067e0a2c7818a6a868301f4190879b067e0a2c12f8f03084a109c20a850b06821da434f86fd0df6244c287434186421e6c781833f04be0a1c145807d084a109c285834109fe29aa1a0c67b0ca219542708427084a3f841a4834111ee2dbc6da890311c2249c49d88e515ea264a470c915129e238423e8944922b067c0b5892f11ea3db450c4903920624140b589148a171e6cad2936327921a7c37d8eaf08d229aa13ec3210f360cfc14381551e0609f4285842513462694ad2936327921bec32d8fe120d2009400e807b01652696190879b1e06055419f825f050e0a2c13e850b084a268c4d284ff084e29aa4d2c9a50776499a4d2c427082a143c978834d1225268e00f801700f63e0a489cb9308c9142e190879b067e09740aa80bb016e142c9e482270a9d142e32d902684fb05543cd83af07520eac1d6841f0c5a28fc05b90270d15055658e82ed05ae1e6c190833f04be3eec0aa865104fa2e44af0802d0a063f849788093016d09f60aa865b06421e6c19f8fbb050e097c7818b1d05de0bb416b8339014609f43b5850309fa14249c48913083e024c316868f01762e049c8850a92273f8426d834911d2244446f8473122523a674b8207299a3662285c07b071a366227dc6b702d652e213ec6590ca21bf43b089a502a10556190879b067e0a2c7818b1d05de0bb49e48769245e13ec28185090d2e55ec45640a78a1609f4190879b067e0a1c12f8f03163a0bb416b833913461bf437d88e902aa054405180a7134b045481f80190056107c049862d01761a3c106907300f523a6190879b04fa) (ReplayFast.packedGroup 6 0x196c5b781a1060d066e0cd8da9069e0d2c2d98b6f0342067c183893d0656414a604cda90f02145449a80c9061a307c1978b2f0fe6302432d92eb045213846114c09865e00941d88307015208646a145159b52307c5f5832f165e1e041a58c0909fa561432d89f9060e145447d846f13da109cad145159b520cbc06885151d4708cc49e4a69865a4c422abc5571f0636a43c08a691f763a8c4c94fbb859609ac97d88230fe236a453484a5087e307c1978b2f185e0d241a68125089a1a5ca7783070462323a7c1c1191b521e041dc83a909ba27b42588d9e9be30d2c6ec83a9003a4c1c9578df1299a36cc9d88d4c95df0d241a58fbc8aaf435408c8f8314d20b2c6d48783065e0d241a58fbb15de36fc6f782ff1fee155c7dec4230721155e6178da9069e0d346148f510d7a27fc2ab855b1be23ef46d94ff79b521e0c4e989cf13c63ce45f288ed1f7f11bc4e84aef95de12c44f58ded139d3eee08c8f8314d23eec25889eb0bc2273a7ddc1191f06367a7d6c349069a3da6366844e9d4704641dc83a906920d347b44dd3985227344e487751371364675189c0823736ec6c8811b1a09142e6e9850b1b953e8635d8bda9f070ee41d48349069a324426e4f8194561e0c5034eb1a42a4abc8664a1394263ac27b9c349069a11327b6c28104a531ae1dc802d022a31ac0884c1f983e1e043bd8a369ed322c426e4f578d8a0d241a684469df30d3c1a486bd0baa1622768ca070f0a289a766c9e7141611ec23688f3207627ca509cecd14261dec5054ecd8f0a1df451a4ea3945a1df45034e3d869e0d3495f4df593fe27546f6c349069617846f3c421072135d623d88ea97cb0d341a58be485a725c449c877b12e625b48e982d299f70cac32d905299d31b2c2c84c938d7e111a48ecda907720ea41a4834d123a13743c0891b19231afc2264c8d88de27da63fca27145a1dcc5154c73940e289c23b89ea98e31de45134aeb805e00743618aea98db0c74a1e497992ce2514117897898d713f47ad45ad869e0d2c2d6460f92da285c3078a2a98cb1b142264c5f863a41ecab64c5798ae317c5098773141d317e3bc877f146d315e5188a350eea282a618c8f908f627aa617c3491b3130160f18c04985b0d3c1a586571da925a64b4816702d2263a614cc29146e1df45074c298f061ddc5094beb97d628c43c28a0e984f11b44f94c25805e00742bc8194984702640a04c218d8a565a60fca350eee28c2609c23112e1302e196822a981336a45f587810eee48bc51a4c0583c23a0a5fcc3311c5d2fb623689b297d71e043c18a0a97d323ec3c088ea97cf11b44da45ad8caa16b25f2c4f708c12f7e2dc894c97b71bcc4e34bd384d64b525dbc3bb0762158c143956d0ce10e561a4834b00ee0e524bac9df13c21dcc4f14307860e25d249ec93d12a12de61a78349005e00748f786bd0b1d2dd64ea85b713bd2dbe5b78a20927b24f43c0894e96df287c3c089bc96bb26c44ef878113c12d665168a270ef627025a4c94d02d62642598d5811c852cbe5158a270f022702592ca0714561dfc5134b23945a1ddc5154b1583ca00f458a4b2187ce159a58fc2872ad92c764ef8b1b88e2274258cc8ed08fa277a42cc48f10b129461dc8a50962b08648734af5834e16ca575c6c70329177e11a89db0bbe2532569cad319f52b86366825495a706f40dc8ce892af261c15c8998855f0abc4ad82b5130d0abe15782ad12ad2b3e21f8519007e4da2555c34b06920e42544c9c9132a0ab44d64a7f93a240ec4764a7d88f211ec5c54a7593ce27b4538c34d069611f423888ef24862792534c3490891299e236847b11e129964848999057e2722531c3ff00fe126cab04189879e442a0bcc179031200c2073c0c901cd298612f8fac94bf016ca224a5b808a0eac24c8fe72a120d8252ccae1055a0b145694a578102125ca3f4a558d36517a528c02d02220b8408b4a43889210f251cca39247529067c691ee947f00e49a64a3b9a2646548dc4a3981864a424d2c05114e9260ea5a8aaa922b079410d8ecc920737d4470c5231bd9233609c850515c9139e7768f5f0ccd139627284e718bd230e3d195a89183126494848bb9b9a1494630486189364a4240ec4bf09a243f2401cbdb17be1de45eb47ed86622eea3eec78b1eae096c115471d99662b9238dd157079e0d8a360c3eb090e3da235bc3db09024a94203469386fe41f2294cfc910e614a438684b320d9196637986bb0f161d022b1c2871f81141e0b4860f0d5e16f498188c11176220c45085610d262eda282d38319fd12be15882c3180d12ae528847908fa2f4a183c9830f02260216dc49d07fe5342146c1ef210a49aa141c0d501a2145a126c289063a4ecc13380d50a2d090e3648be4837f09e40df8803296d070e470850502ab1b0435e8c1318da055414881c3187a090c5bc826d02d6093479c8c790b9631cc0cf956d17ee03ac074865900ce1ffc8f84243848609360e188e11879090e97c8c7883871b0460986bb18fe1a9413582c5048605540e18f39049a2de42f18c78849b206c442824d165a05540e18f390d7631fc3608c1304d61af4636869b02d631e42e58c732516067c1b493252486033462f424d9f7e05520e1c7710d7631fc3608c13058a09ac3528243103a20fc0e18c711659070e35286bb18fe1b0460982c504d6)) (q (ReplayFast.packedGroup 6 0x43544e280f3136a0c245f640f3869a0d3c0638071139a06747a890d5138a36a43bf89b902d60d2cac280f2833b01c486a89c51b521dfc4dc816b165e0ee41d486cd09ba2d740cdc4210a7d05ae03880c7139a05ac4d989c517ca2f9a0b5c349069a13347b441239372270409182911f9a26c2091c9c111d6048c23c89b28247066c4d840f380e224a44cc86ed069224245328a9f01e620d43f88123094a12c422489b281970c8450840c780e236a43a580c718ae31fc0b58773138a09f46d4877301960c6c4c9802f003a0cf419f82d7050e25c44a78153831e054a065cda90ee6264c37483b9069e00941d8802d069626ac189833d03aa0bb448d81150196253c1438f93176e55b419f8a1f13020c7c3228935015203cc10c8d568197298415c86b304da09044c0819d01960cfc18f893504d320cc54f40cb84b60a2447d92fb1036560c0658826848309b415c831d185a55b450f8289033e23ec97d881b1f2e209c54f80cb819624d44fc84f902a107566d48773135629844c982b906261acc374834d069625c40ea8981063a30b4ab68a1f04ba09a414382890482089c4a788fb1036190c0cf8fb70eaa209c27080cb08d227e20eacda90ee625c40ea89aa867725c4117894e848309a4143824102ce253a13ec0c700e236a40b58773138a09f4174833c84fb09fc1418da90ee626ac48d833f14c20c7c8b4893511f6032413e428384fe0c6c16a833a84fb1ba41a6834b057e09f427084e908c227e20b5cda9018e1d2c63f8c57146205ac21589ef0ac2108414185ad88f623f2141c3b9076245a4141853c8ac336a4063874b12e910ae3a58071139205ac366933b07760ee418d957886130d241a688b082d7031c6d4874b18fe05ac18485e512e90c266d480c70e9631fc1848c5682d7031c6d4874b18fe315c0b5830992ea0d241a58de682d725440638a31132a1ab41388da90e9631fc62b8349069616d41848a1b02d625d42e6842114420e4c2a0806723e21ffc400888511023fac2b086430c1a1a2a184c0c71b521d2c63f85d712e906fe130825d067d031e6d4802f003a0c2406385ad0aae27ac86a842b132a1ae479f94bd0b6a06fc4f0442b9b52031c2d6855713d61ac4184802f003a3cfca5e85b513b606fe7d385d1032a36a4515874b07620eec33386e91322285c4a68a1d04da05ac2a0819f037e40ec4fb842b0f92206c43f82410e1e15820dfc99104da23e4a5b81bf1b72206c3a780e3104d16b65158775140d031e1848fcf13c217546d487751bea0c247e780c70633155c4e740c79b521dd4184834d0696274c79f85cb0bc6275c49f819f21aa2624136816b0b5a2744232903b2a8e031c476892d296e0c6477d45ad82d609b46d4877513a61abc374842b0b5a1f1c12082ab27ad16b62a0869486131d2c0388da91ba606664e08ded136101c66d4832f00e21d2c3bb8dd3183e2c8c6f689e080e301c451b8da906122fac1978b5d165e10841a4834b0332196c18383910bca3a8a0ccc071146e36a41848beb065e28c413b85ad14362d745f289fb165e10841a4834d06960c9c4d6846d07260e444f780670b9a17944588b6f127a06644ca45ad9b520cbc1848b5d061236a45f5832f165e0d241a59392861301c46d483090baa3e044f085db15dd0c2603883091455155e1a4834d19210c2603883090bc22782184c071146e0c2451088af13c23e9c4ca8a1b005e00744a881952a790c262e585ac8337178498c41998b72067c15684fa80e336a43c1855700e2066c0cc8c291f0253bc34b8fc3128906660cd855700e224742e287091bda30b44f18be529de1a5c37386ff265a3f0c49f89cf13aa23b44e8899d13ae09cc0cf86b1019610ac18481988e1317146d4834f06962c8c4f58a1717ca3b5c35889db13ee28747d3842b17be15044a690d5132205ac5e9881b10421f2444187090ac117166d486bd265a175459189eb11f22f94646419b8aae01c46d4819b12f624744c685c5164637b44f145c587760ec41a58be5245e29a437389ff131e17142ea866a93ff0ec45778ded0ba24c4a4c7c64313b624fc4e789d513a21954358842b114e275a4c6cfa713c629a434b8fc313b525ee6d48783131925164bd89448337155c0388da90f06066c4c6cc291f024be44c68945928a27fc2eacc090ba926366d48f8112f717844e949458aaa2514017801d115e16b40ca898d2a7a2802485c5b91b69066e2ab807112164be40cd492f93d225ec4978a15131e23d418581a104d647540648efa923b0d241a686bf17d22474223419b8aae242c0cd80711bda24fc498c22f12ed17567c685d516f1242e0388da9164625fc4988be513ee03344858a171f1a08cc4a6490b93b63e9c4a690d504e606744c8816b2649066e2ab80711bda242c2ab80711bda00941d880a90336257a604c6271df12fa61a4834d099a324a28ac34f0696275c7c9893e861b0b8475a40719b521e04038891a8337109c04880b680e314546d4832f0f02066c5f48da9061a2fac1978c1f165e0d3c1a580711dae0cac6048971185e08a482984270122000c34680bb0c4e01d42f74c099b52307c1978b2f19f608d449e407197d60cbc59783b100e10c365f58c1f065e2cbc1d8865b00e30c1c2138c13012201c20cdc32f1b521e0460f8515126a0c345978275019230243df819b0caa) (ReplayFast.packedGroup 6 0xd3c1a6893a85e702445c0427385e6492a0d0c6c317b506064ed81a1030209cc18c87931f4201c218cc1810632274a139c9b113a6278c139831993be2c644e9834b08ee273c9a28b1a84e71df46d4879f13c209cc15582c5219a2622139c77d1b521e7c4f0831911ae3d8c46988a10dd23b944e791d104e609d449f88ed0bc629e218cd2e90ac21384271892d08d2274218bc2ad1b8a36f48e48a0c834306040d0831706421e44781891d17b50c5e0d0818113a6278c4ed87a71b521de497a89de845b025c5c041a193c2032c0d0879b13b506864f080cb0302274c4008b1d0f5a276a0c0c9db034224fc28a871713be0c643b887b10f4a1e644d889e113c61ba40c085d90b760c5c11689768633068449f871713be36a406589e1063226c43bd89e317b61b144a347178f564be22ddc0cb0ee21a9c1a78349069a234c4508945139e1b242238893094a183438b422d861e1ba40658771069a0d2c974822d0ea1060618786e904ee032c3b886cf069a0d2c4ea8b750b6e22e44428fb703024ba43a88977045b13843218461045a2744274892c86331e941a7834b1f26109c19e853f176e1cf434541a1884e007418c89df0b7620d44f087a51b5222644d8833d0a7e0bbc39e8003034122663bd823313c6474c4bb48358632277c4ea834d0696032c3b887b10f324c0c4d889e3117208cc4428fb712ee4ba461684e113ae11849e7928a8b7724c44f080cb0d4e1dc43d887991362278c11982350dd20c3c4bb895f185a189c4eb88350b76262498082c52a924eec45c88991f6e17dc3a8494f86920d3436495989263109c1d487a50d86188c4988da917b6278c3bd89b106762e04957833c928f273c4a2c46d08f629fa18cc34d06961eac18c80cb13c23f1c78288ed04be11947df493d8c46175c2c4493b8d8e1a8a49cc2c112b124de37986bb213d24d64008f570c8924c61a783490c461642494ced1138124960fc8da492471d3c53a903b08ee309a48ec6c50d761d3a354c34f069a1c8c48e86a28b6f1aa42db86d2924332cc486491d877200b437c8721022a32ca479cc71140d230e1a4834d184122c63c8924491171b145ed444f86920d34269844e9107289c23689f6906b062c41a47f18fe22a22440c3bb003a00a401283b1005a0d2c7768be30ccd20d61a7834919d11fc63f8895683ab07544fb4833943223d423a89f4904f097c13281d08e9f29d43a7847b08f2282a3a7c8f30e9e23ea322c82711e219144774827904e191423989e6904f27cc23c89e490431eb43cd881b90021fd640d87f513e611f44fc481b91e623ec23888f090030ee41a683b1069611843ffc46501b6144a234c34d0696036c234439780ce0e5a3fac47508e6282a322c46f08d623ca18bc645062d01c603880cb1391031e06580c7146d1fc616282b313091f1e1de91b28eab0cac7f1474f88ee29c2387c1e327e11c2610392708dff0d3491146b187ae4c72356c05b2ac50af616482bc82d71dc40b546958f6206fa2e2c3f120c5158e01e83568ac31dd454d44fd8afe494a215c3f32a9d10861e38e1086771ea4aa54313879e466a0d8c22103610c1e35d88c283ff0e2c0ff42d7886e1fd2141c3f92b8d032e38380ca83bb0aac0ee427187ce541a12cc25f283d06863d8922c833b0eb489f4199879a537a0b5c4031d8503ce2978fa4819b0ef49c640cb9b5203cc0658c57164a03341908fc104ba3f8c0b5856304821dfc4bc416b819a36a407980cb18ae029c59240cb8342032c0b5834b08420d240a9c0750725032e06680c7005e0074065819904e225cc0ce831b05060cfc4cb828702a6254a0cec0c7019a032c0cc81a102d61084138813b185e0ee401689af022e23dc48f819d063a55b412c825d000608920cec02507620672138c33d02764b2416b8a51123e23dc4d74199834203340538025019604ec1d880cd034206640cec0a90339090619d8980833b007491640cb82d6068421080cd019609c46358563067a0664964812b033a0902138c0cb02d6068421080f3019a031c51a88ff126e0c7c19f827d04e257ba13ec1470a79032e07980cd018e032c51a88ff126e0c7c530815104e313e423a89fc84b3031c066833f050e254c12e833d01e628d40b583bb07720ea4017801d069a0d2c8ec899725920b644b9818f0e0a059c31f8f91242236d42dd8a228197068406680cb0642158c530819925923284120c921124608bc49240cb819a06840658fc1067a09fc0538302834305ac1a4834b0342108c1c941a1834223e403a816a834306840638a2d17ca4f120eac47511f1070e00180b8834303cc513416b93b603cc0668da902d6158c4ba416b819a05ac49f80a7033224c44af419d89fa14ea0cccfc104ba0c847f1416b81e625d46d4412392d2251c49d816d127103ce066828b018e03cc9538a2c81e7033406389a11f9e070a066c071019a048c0668071033103366d48071165e27143bf89b9019a510c5ae40cd80e236a44e2877f137203cc4c38271018e273427b84fd136a24a406689990dda0ae40b540cd819a01c44e28da9165e031c4e6834f069a1bfc7a8832729de190c32a830716de0c540d082591116478c23689bb0d9226ca0b5c071018e27346d489c50efe26e427b89b509fa0d240b5943717d905ae0388929138a03cc4c382710d6609a448440f380e2))) (q (q (ReplayFast.packedGroup 6 0x9f637c822c84d737146de800322e235aa0a9c18106920d2c1c98181004a01d43cf815281e303c4178833d2bd603c4178833d0f4600940538181038601d440d426985b604ba120d2f51b2103c60128349069a03c4632956482a7029c40d40f183020d241a58153004a029c49a40e788ea2442016c075126900960168241004a50ac07382f50d8e094418c86f901e21c84af5825b04be029c13494cd054909a61dc802d048200940c0942b01ce0bd436388c30f0e0c6437c811501e21c84354826912410906012942b01ce1344ad040f1804a50ac07382f51efa36a401281812856039c4d186c7014e0eec1d8825d04b609fc5ac871901e218ac2e680031ff22a1a0d0cdbd1fb2340a073c181014e009407381a1005a1e1c00e88c31efe0ea404b83b916b236a412083190df21c8408a8921196609a646f847b1235090601280e703023dfc05381a116b21ba46d441a1805a00747bf83a9012e1b1c1dc834f005e0d343d28ded01e236a42b081070326095416f8115257e3a5a083c5e5072903c61a783491279039e01286c703021e1c22792f30f521e8419d92f30f521e94012818106920d2caf58391072601dc001802f003a039c0c9857d0452177c3af40e785ee42da012c18106920d2c1c9802509a20604053834f06920d2c03b83911eae14fc29b87a50f421ba409c940b26be039c05587172bd609943a385eb0b6603c44f540e7830201dc01284d1069214fc374940b26be1ea41a7810705c61b0caf58590804b06043c383490696068401282410df2554c48689051212237c35c889304d6239c41187c5106a019c073846f1202551c48842419b3a0d240c09553004a1be40d080a704fa0d240c09553004a1be4373824103421464053834b0f4a37b46d483e504d20c5c44c8d971b361ca417d88e92a6a350a134c269138a261c4cc88eb0d560adc54f92ff11cd09a644c8a5d04d21dec23d88fe84d3264c4d586b904d109f6017801d145a26444e084af13d61ae4600877116b23e9c57785db0f5606546ca40258342029c116827d1b522d642b0802504820ee41d4801d00520ec4169862b012e0bec9908cb285a708b413e81a105a50f964f889ed0ef626ca169c0030302029c6d48b5907760ec4347868b0b9a19c410982d2867726cc18bcd7513890b8e017801d032a0abc0918daa85a70d2c6a18d9b242e367213ec22d004a0684053834f069a1dc43d2827d1102271caf587230b6a1b143968317000603c61dd83b1069603c4865941a84fb009413e826504c2271caf5872d014e00b400182a597221c5c29b427d869e0d2c2d9822d04fa1b0c4e3427d8f4a0a940c040258482009413e8da8854b0d241a58391072601dc2f5427d869e0d3439182a6804b029c11681a116b21dc4120818107520074a28827d012e00941098323054a57a41d4801d012e1dc40c0802f06963dac00194db032e01dc0918d451b6236bc71e8d01265234a4a474025845a00941d880a9054e02d403b95e926be2a84169895a84fb19bc315827c84830ee4016811504820b8c87e427d8e321a2c2e692b0848309041d4801d012e0ee40168b810e6643f2120c3a9003a025c1dc802d022209f405b422d8d76271a0d0c7a9045a0684120873d0a7d09063d4833c845b0bbc19e41a18752007411640a7875200740d080a704820f9419d822c87cb09043c786f3014e0c641f2888318d61d12441c2410f1e4bca1f2c2410f1e0684379923317ca0f944f5865911050abe157899912722612120c181048201dc0d081c284833e8412086e91b52029c379831903424d7c1f283a9003a24a44b682f1012e2a8243dc8b10e9d09065ed86c5014e0d2c1a783e5034219643d386f306324d7c3a385eb1dae09023a3c34f06924fb21f2c0a70f4e1bcc18c81810bca1e342eb85e111164d7c09183e50e8e3ad419e8e1b055e248c4d5474787ca029c379831903021e9c2f285d702461e346d4935f111617841a7834d257e3d6476643e58f1a0d3c1a683e5257e14fa3a2cee105f50f96053878d034200743a284d12bc62e02053c1a10f4e16d43798319030200bc00e87470bca17342eb819510f6082c3c580a70e0e1d2c379831911160aac8e9888507ca0d3c1a692bf088237c21f2c98b136627a41f28940910b25f44a48233137921ee017801d0de60c647da478b85f2492a3a3c1a10e8e0244a6d87470342221437989a910f61e2c3c788a103011d1e442887b0f161e3c0c0834906961d1c3628393114301d43a7489991262414158898491270b0c1568906862f262c4f6899f062e26ca3a3c78f03421bcc1dc83a906920d343a3844d09ad2216374887b9f4236a40d0818110f601dc44282ef125238f429f48858de61d04575820a895f12bc4e041a183020d241a581a100ee0e4a43dc181106b0d2c1a483928f0f0d241a58152834306843c386f30632048c31587ab9692285a3c3c6f306321e9c612874b0e0e0eec1d4834f00520ec4af595e9113a36a46d8834b1b5636bc7ac833107b6101c436887b0f0d1e9e55581808e3318ac34746b38d662f4c780871887b30f646de479b824e4c1a120c92304811d464b188e308de258238bc3b9069a0ec41a593e88dd30d3c1a687228bc7079c68645bb852e3c422b0c91f12361dec484451591e628b227dc9290f7636a2136c26d09f511a619f80708633) (ReplayFast.packedGroup 6 0xb40388519003a0ea41dd80c7014e18dc1a6834b088205b423085310a5e000c7598ebd1b0a461c9a0416d814e27da091c10701960094016807101da1b54053834d06961ee44e3875908c227da083c441087e04ec053810703020abc23788f8820f114c00e802507520eec06380a70c6e0ee41d8834b09aa143c75984571d91039e0658025005a01c407686d51ee500be1578180803b00bc074801c805f007403a8180803b031c05380250c1e0d341a580cb005a01c407680e708ca09941dd83b90daa271c23087590e0a0ec43dc85310302174433393ad0692036c8128447075218dc017801d170202447588195020e26ec4978a1a820f029c2af89eb088236ca073c0e7014e00b44e040e781ce029c4a640e7814e031c47c8025019600b403880ed07520eec31b83b101ce27dc2398181140e174421187950cce000c11440ed814e0094016807102da1ed2073c0a7046625fa065c0c7014e0d24017801d069a1e9c07392d7032a3244014c0a70f4e00a41dd83b907520d240c08cf50162108c06380250c6e032c7138db6819700941dc83a909aa031c13540a7814e032c2f08180814f029c3d340cb86920d2c0c08425072206042128107018e009401680710ee20ee41d4834d069619fc06580ed02460abc2308b810a6e1374048875103aa20cc10889ef136627b428389408423299c23789f883ab23bc47d846d11e1048e065822c81db032c11684e10196009401680710302109433f80030cf216d428c87990a5e03b422080c7004a00b4038877113de26cc4f489ed13e21abc13b86d3119e4ba2076cde10696103c4328ef11bb237cc6898d4c81970d242248181069610943c3843f004a00b4038867f0cf2041c063834d01da1edc28c84cd0a5e2e0423088451066048c7b983a9003a025c0ef8003018e00bc366819501960a540ea840710ce20249568db883ab0d2c74a8e8f1e2235ba091c8871225032e016802501960bfc6e28dbd239236aa076c349084a009401680710cfe041c06383b9075200bc00e834d0f32136c22686cd032a2e04179812d0252048c76f8210818f031c07685d7030103b606380ed048205b6012802d00e206043de8a27055e2f940ea40ed818e0094016807104821ed2073c025005a01c40c084230f79032e01680250fe1031e0c087a7018e0094016807107760ee41d48349069a00a41a58423084a33d43de80750d7a1b8c12f84650c89031e1a686c906921132016c02d04da032c0c08425018e1e1c410402d804a031c01683b907520d2407384db0891039e1d483bb004a00b415286c90c6e031c073826d0196060414287b3064210fc08c8fa905a2183c00e802f05a2065c169833505be34ac550812312e2259c03b81cb08fa03b40b642df86920074915844885a70d2c07e81531f461fd2168c2ed24950a967b9802c850b155c016426d804a09b45188a2b005a0a2c3d6933484db00940638a0f069a0d2c14289fb248609b2142c0c7004a11c4507426d88fa23f2073c3b907524b4c26d8fac818f00b4184802503020d241a5842307220e4c033807704da2644012802d2b4e06041a4834b08460e441c9806700ee09b406380e7144e032c3b883490696108c1c885b5072601dc1a68a0d089a1b243d540e7804a00b4ad3818106920d2c21183910726019c03b826d018e0abc15582d1059e054c7d180e70302108c01283bb0752246c4b8894f012218dc5c040e78692112426680e711bd031e1a4834b055e569c1a68a3111fa11d44fd8be508c251ac063426d8b6a1ec434a85cd0bae298419e80cb018e288450d93f5055625440cf826d132909f6176940a805b0a94016802505a609f414280ca85a70a940c0822d055f108c3c342a5804a00b43cb828b064211a213ec27d14610a163ce874e805b00b4012818108461e1c06387b10f5e30c4513427d8b5a27ba139c181084620d2016c02d0301054e12f9060805b37ec4008644804b009401681810846054c362822c84d750244f4416d91ca238c0b688f4845b0d341a5892314ea1d3c505846b248627e20a9c025005a0604211842502a62f6c27d415382a60094016818108460eec1dc83a9069200a43c88801045a33d403a87f4845b00940168181071e108c0a9879110021fd492086e901f9054e012802d0302108c2128da90a2a2f6c0a98025005a060421284231b5224a428a86c50e7621ea0a9c025005a06042118f571bf61d3a016d2f50d762f6c012802d014f10940c0402d805a36a401281531b2100b6374802d0f420ec43cf80a70cb20ee4400850d045a09ac6e08a07145a138c4fb426b84fa245c4e082b1134d08b635d8025075200b43d083b10f3e10a4320822d0772029c32c88010a1a09ac13e82a504e60a12152c0a70e0e0d0c017801d069606543c58123055e37147428dc11d0e17e41f18441090e146c1d2422d805a1c8411642418bb60602016c025014e19646d4802d02a60092053c025014e054e2118180814f029c379822d014e00940c08425111631ca053d5eb014d03c603b81d0814f00946d480a70302109428a40a79b520094016c181084a0902012c02f003a0604053802501e200b46d48a131b223e1c2f085d504fa22bc38c819502460abc34795e91b5500b60c080a7004a054c07884fb106a08b4390802c84d70d3c1a485db0b1108461358211055d)) (q (ReplayFast.packedGroup 6 0x472a25ccd211a4e556cae444b79a42100c33a86271a4e2c0c29586d126322e2c257c4c90a7d123e3008d21211a2cf433a8d270dba2cfa245c503018d11fe1a48d151a2e07c402a8caf085243c469081b907b611fc244ccfd00ae4ada23fc34900aa32bc21490f11a4211f468a81b91a2e07c4104847f008a0f3c03f807706c21c6c68f92f726e511fe68b8b3d0cea349c19e8331166d11f61a48055195e10a48788d211a4a165c1ed9423272910564048fc9209203dc8a6914523f612a410b841488e345c467e442f893a4e04aee4429885e10a20abc157006110be2178d9888db080c9304469a3721156433844f8faa2024a514447a6da399a217c03d05bd10a61a48cfe87cb46ac87e4317803a19cc1e98f1d2a660c5a1ddd36d1c4504f625c8352801f086400740c387aa04a406190fe81e703cc26b4103a8224282007c297091e04f487787e10be22024007810286930d241dccd9b2902350a1d8c1e310ce21944048ef11e0e002c78943a98cf209c21d2ca8310c90e66300867504e1003e00781d6872b453490143938e060a9a1c8c4870a3a12da1a7c05519690d360f395c4869301541a4434b901e4b021a4c0ab19690d0e21d92908677007476083cd080201fc1b183610ae6570c26495f2855f007430083d71e3a19cc200807d29320abca99859f2ae242ccaae869085db516c68e42e386421e448e1426da23e0912034c491234901566cd931b1b360b8c67f826d1b360bb4034833b1b2a36941ed88bf10ca214c8fc88671f9246d42cc8055236e4b141a881e7230644b4357856510fe365c38583428677366c13682ed117e219c4368fc9101220646ca92c5069206f4a4180051b4a0cec6cb434984da366c1768069117e219c4048fc9236a0d4418c8da50bf2412477e86af0a8256348d8431983ce3692034c069263601541ed83191e52392470e88bf0bee4b148da91b710ce219471785991f92214c0fc861123f2460c357870b10ba15921a1c4550f910c6618c917b037a392470e88bf258a520c433886d1c5e00147e4880910320cee0f3904923f60acc11e431987b60d1c7948e49117e46d443388651f92202442981e70bf2412477e914d236247e437586af0a8210ba18bc20923550c26198823c85f70cc45b142ed85da4c6c6cd42ed85da0bec6cd82ed05be33fa034c273117e0b7c0348d1885db09b46cd82ed2b3a3652176c2d307b622fc8da8867290642240da82ed0612011c10292c525863634404870f1b2d0c2645f80691c390bb630682ed1c3a391c93e8e4a85db4cf48fa86b5218509b66cd826d05da369445f88670faa403c67f42ed9b364c6c6cd826d07b60d1c17680051b4a22fc8da88671f9220246cf81e72b7645348248efd228a47ec2458489091a1c4c2a08217106d0bce18b8d8c85db0bb432183db068e422445f91b510ce367c6d2914d09123f248a690491dfa122c17942ed85da0f441a388bf10ce21947e488091de2367c6d28da71a264f1c9e98d8d06120c5e9ae8d968613356470d812703ce449c95694671c490bce38988a685db22fc0348d9884db366c13682ed05e60bee01a8cfe85e70f6c67f81e51fad0bb668e82e3806a07948cb42df83ca45fa139c03500723462136cd9b26360b7c13980671b2a100c13642df84e6366c16f82e3006e0f6c7868e4285bf0b4c16f82ed29064f8c72342ed9c8645ec73342df87b649f4711931f1c3909ce6cd827305be0b8e1ed930f1e150b7e1358e6a84e709cc6cd805505be369c8db8da285bf367c45f83db10ca214c8fc886710e60b7c1028d9485bf15dc5ec8453087e3b641eb8fe5023221ac29284bb0e0e18e431f867f0c0a36840cd87c684e7366c98d8d9b00aa09cc16f82e30072392c8db8e4685c74f8c7258f091c8d0b7e7218e6b2a26399a139c27305a700e46cc42739b360b4c139820527c63872139cd9b04e60b7c70e8e4b008e15e48dc908910ce06cc404912303250b7e6cd93e305a509ce16983d727c6387472591b910ce078c86d8e2f091a09ca169c3db22ba390a168d18d08190abe00e8601080201fc1e9960921810a9634d84a2850b4084198901284ef07944684273a6ba3632136c20521a20c4c1cc426b843606dc0f0902a82bf064c00d815f0d9a1a8a12bc891102d093e3668f6c84830bd4127422d834e17247af4211a0f23f9a0eac437087243d4a0e41818d9241ba0b6c37f024752942d08646820f30e461a8471186503b645e88890b6e095c8f140e7803a0c9ca4c8f5a819740a405b40c7803a383ca88876a814f0d1c2438854813b33e40dc8ce680e30e04923402f87de0f141be837529a60dca016c2c50d6500a601a8fd329810096099813101220bf200ecc2f003a009403b8180804b09cc00e80a7018e00940168071069606043de92fd00ee179c6378028803b00741a5834d005e490c07380a7140e27ac23589f6805f00b401280a700e200743dc80cb01da1b541a6834b138e1d6423080e70c890076083801d01960094016807101da1b5436783a90776031c053863706920d341d8834b0a321e54017843f088e14cc29781810006174433388451cc2101c433886510d22124778887106aa11fc000809d1afe115c6c4402f805e029c47c80a713d611bc0b64107814e041c0658025005a01c407686d506920d3422689ea820f041c091816d804a) (ReplayFast.packedGroup 6 0x36344498e431c0a1a2c72248938c020f5c03e8eaf23ba016c98483810866224c80648d78c020f5c03e8eaf0a2a234c7218e1d1c8a06e4206888b90da206444548d3a26e4cda464c03f1191234675a91e8869f0fe430083cf26124cdc1a790d8919f00fc68f8d2111934c1484748c5a3ba016c1e793090702403414184310399224602a8890918701043cd48c18cea180475783f90f1218dc38f878f8f1e128c21b937a917f00f487987db0ff6498a45ec6bd0dc522e69bd826691630b5c1bd48a79032426a452c3e10a462a0c8c748a1841218e244cc3e12a05224e14181cd9e9654640e6825f08c522463af8dd69117078495948838c020f3c86c9157110522261ee83e11af9221e14b8b34910b4d5c3c5876b09cd220e24c8b0324ae18da440c20326b521fe31a887b891e3d9242ec72709452156246811d1e4921161e984970a35075e3ab87b281eb03d40eb4837862e3e4484b400f83c6003c70b483380ae20ca0abd0c902ad15c61e9851b092a183c2b885832c1520d685c928083b30c5c0ec4833a82242ea3d8c3cf0c02423431d863f0cea1ec22a7c143028a2ff46a393b526b5140e32d85030a9d208e10c81e125691e269ab878890432efc11a8c4f29d231423c7c4a3285210ec0184789aa8a128c34d858e8e233d7c40d43098f1e470a12bc3310e22149c368830904ae1e2240dd4ff0cd5205e24f880117b2495cab84751840a1d42407d571054b123c15287429003020489b83488feb3c6c6de47c5aa2e1f1467747f1a6ee34d23e4c07700351f16a8b81b919c51ec624787428f5f50a43d6c0310f5710ec06247a98a2a1dac0a28edd0042043a3d3d0a52b8218da3d2c505155d1e8e3ad85310a251e76200807f0cb6031c19680ca8f33146c2cb88c08f2f1a645ec478b84c23d7c519478787ae180487b8675243a1c7c8f2863b2522127c099475f86d236723a8c5851e2d1d3e0f18dbc8e8f158412247458a3602da39dcb1115b51ca639e96028e470f4c99c47198ee214f238bc20328811c5630086750ccd1c4e33a853e8dd3080c374460f87a619d4307470b8886429237cc49129a91bde00c92388cb3181432c46eb886e11822b1c5550ac51ba633a92548dcf12541a44277807a09da369c71f0f691ae62bd856b2be11ade300903881e714bc07946b3a5b643f2355c4870a3a419c2064695837a1a52354c6cb17b11a560dc8cb68d170e94206467f8c020c5c1fe863f06920bdc39c84992ade065a337d5031bdd0da61b480548ccb19d419e45299f92420483a852889671c542598e08862f0ff418b465989360d22322c3ff28dd190633187b48387100c0e14317893618241a4415787a61804339851b062e48040ab45f18cfe14f207dc5f1101203ea307c6012161177e7a394630bab0f5403e85cd89220ffc1a445c9a55649b22dbc099291916b60558d488b33026405c44f5880602e2214c58d0d32182c1a444158a264d4c28643db843645221dcc3fd091e07621a7c5812b7d07661fe8f190691015602a8d9a82af1cf431b4121852a045c6c640558772055c02a842907b60d1c1a78045082a048445f81d910cd10560f2807f082a45fc0008da50a0e437c6d0441583ca0f6c8bf80011b4a0f3c86f84f51b4214543f342df80763652090cd9f03ca0f6c1a388bf05be13d44338005024210520bcc66d014a07b200ec01d02f1165e00e8a628b1300745f0457f803a4e5a14cc01d053115f600e901e899f00742674565803a4bc22b0c01d23cd037600e80dc8abf0074ad640cf803a033a2abc01d2b95146e00e8f1c86e300741b84515803a4402283c01d293113ee00e9478831b00740c644b9803a437225bc01d0cc912be00e927e891f007437b4489803a46f2241c01d223111fe00e8f0e878700747f04399803a23121a5c01d1db50d2600e83c282e700740b94031803a00c20abc05503ca369c16f8005237245b4433405586920e64238834b00aa0d246578399085201141ed8347117e219c0ab81d99f92100403f914d1dfa412424285550e0e48f4264806e82af0d2468e801d069210a402a8caf07320d2c0f388bf10ce20247e4840100b201fc02283db068e100c2fc914d232641b4242848d1a3e349c6c6875b028e409c28b8213209a055c0ec447d8eb614da1a6c55524ed08fe0fa823e86970d24692834b147633f21a5c399069234941a5834d1a410d2e02a8349195e0d2c1cc8d2508520f6c1a3838d0afe0724a3692731a3a0eb40f3821b23fe4f9c45288691b1a165443893df08f90d2e1a48d150696349223ec34900aa32bc214838d119234742928365087e0164022807b01c21adc24184570d9e347c2f781471daa153a1ccc3491a4611f41a48055195e10a41ed847f091233f402b90df1a3e0e64693949d2035122600e8585214a18041e790f1008a3c74219848904064234a20844a8913007485283cf1e3a10cc2c28601091219d48a190b30e56112a244cd17080201fc69084031a4e0cf498c83310a561b442578c4288ff11f41a48d1508fe0d2402a8caf085243c469081b907b60784244801d0c020d2402a8caf085243c469083cf00fe100478e8485091e12dc69387330cea13ea25bd01b0da221b43e185c10aaa01dc7f3448f869212143008055195e10a487883cf008a123c25b84b90e6613ee8a1915709ce347c3a5851f08ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ce16883d70c0205a403e90f500c2154c3c483f9011e19d4152863f0142073ca8b833d0a7607cc1ab42c1a6c2195c80485012b6507ce0ef862b012221342ad94c3152e2a443c18e7a811f0284168807d07ae43d40b480610aa618040478597050a0b1c16081df2a2e3814706855b22c1023e03e83d721ea01842a9878903e6023c8d5455387f2168c348837b0dfa5752163c63b1ede4e12160c1cf11250a16168807d07ae43d41fc80a10c021d6c38a85a903b21cacab886bd0f6613ccad941f380c201f41eb90f507f218043c488c1101d05a61688169009202840f98673039e19d403e83d721ea128424e83f90c02200429d8bd90f62422c0488ec3117e545c5c6833d16be0b2c6cb4169814207cc33981cf0cea0b4403e83d721ea128424e80370c020d5c14282c10a760cf40e78037095a18ac7b2816919e637bc363855b16c22e141638aa282d339d49b38bd50ab605a440b44ad82320cf431f81df109a156c0db8def102e2b8425643578a760cf4a8b855316be2fe4726428585a207cc33a807d07ae43d424e8037050a0b062aa9367267a39d41ee8e64850b0b4403e83d721ea12740f986750a760cf40508673039e128401b828526ca1c1c7b2835719e61b1c422855b16c22d3c5c282c1154521160f88e9a8d8f14ec4818bd486af39d435593670ab637da142c1cf093a077c048884d0ab623146798ecf1d8e148c54b41f385a20e44300807d07ae43d424f84a101420d5c0f985551f22073c14286c70d861b2431e81df109a545c4228879a1f235da422c39b16ee12c45b546c7850a0b4403e83d721ea07cc862854707ae01f487a849d07f2180424f82fb90360994231937a850b0284168807d07ae43d42508601093e07cc7c881cf0aaa0e441ab82850d861b2431e81df109a545caba8dcc850b0b44050807d07ae43d4250849f03e63e441c895d7218907ce168839106ae0fe4300807d07ae43d424e95712356077c17d8161218a1caca7e81f32a2e36ec6e682851ba907ce01b884d0ab606dc0f992991b0507ce6a881f31bed0bee30082d12ae2046403e83d721ea12741fc80a10e861cac36388d30a760cf40e782fb03762d8c5c48b5105862a8a17dc33d036e205c76782fb1d35205e73a8e37169a0b0c5af439187f2180403e83d7102e43d21abc3f90c020b4403e83d721ea127c250849d0142211431d93850aaa3e443618707218a151c33582132bae0e441ab884d10f207c46b8484585a201f405088a5108a371c449c0911125229645282d107f2180403e83d721ea1274050957102c2431439586c729fa073c0488b008aa72cc4726416187f216a42a9816110352296168807d07ae43d424e83f90142180404888a50c621d0c39586c7119e234e81785a30446383c34848cf839e2c02462ce75117f545c54b474387f212843a190c50fd216a42a990330cd600ac052810e914b0b4403e80910c020284ab888451b8e224ea8b8a9c909b545c8b043918c02200424f90c51f22151c3358213109a0f84028809f0fc21f8c43987cf1e3e3ab41c88ea6909b35dc3558d7886af00dc1ab884d1e461c1c1c88df72a3e353a448c32d238521162ba85690c661fc686290f48e370cc429190148d6f0e6c5b9468b83d2405a257c60107a60d2425792010c1d13ae2958d86888f14241bd43bb823a12346b4434f88a613aa168c0a10175095e1f091ff231a321a0f9c2d1190d028605080ab04ae38841dd91dd04ae0d3c3f881f31cbe06e445f434f8142095c1dd840100fe0d3c72043bb8ebe375c12bc0a10156111c050807f0d16095c1dd85071a0238940f294068777111c34580a104ae0eec680425780fe095ca3f91751c39095e03f82571c3a345471183cf26121c6c700843f10d6389212bc4010c02095c70e468b8ebe36bc223c0a101561a2c01d805523ba028403f86b7108a141c87987d71096423c22348458d6e1a2c01d805521e607cc3eb884b211e4774a1746b78d1600ec02a86b7014201fc42285070e3636347219505295121163458055014243cc3ea8867080201fc1a792131c890d3e30090d922ea0d3a345c055014201fc42285071a3a1c6c3458d188e37011438d484580aa47740508845007e34844498d1e908b4774200807f0c0234641e793090702436403882830866073235bc0a1108a1004300805523ba095c35b8147204e084c4489377088e3482448ce471e5e346235bc05523ba1adc44890ed088d22464678d1c8d6f390c68c8e4526d643ca007cd6f001e3a4a12bc081079e234c86c40a19b3a22448ee80b700fa095c05086b70a0e35646b18fdb1ac1224e2ad83dd26791ade05082571ab2357c345c03f24e90286448868b14ae02dc03e850704ae477435b8e6f0a3e477452b807d0a0e39bc7bb80a124691ade1f09503081238944328f7701433bc410c80a08d170f8412b889123ba1a2c6da93b91ccd1a2e12b83e12a06365212bc891016e095c3458d4884af224430080b707ae01f4757804123ba095c52b94d90a0e45d41f08e1d1c8e38bc72281b903e23ddc10c917884af02dc448868b23ba095c723468b80fa010438d889284af01f402082570e36366212bc04104ae4c1c08c91e511ae36344628e45114a393212bc07d00821a2c38d8e431c3a38bc0f881b9265621b440c823704ae084c35b8e4c8e370e0438d468b91ae) (ReplayFast.packedGroup 6 0x81c05087c5039e06ee29d81e1167606ec5988ea48337023c6d882d103e207cc0cd808f01421f140e7807d07ae43d41fc839305860c5c24c82d1011e36f414290f904590b0e168807d07ae43d40cd8393014207c40f9808f0f8a073c12085551b7a0b0c1ab815903c63bfa1abcdbd1aaa1d3c44342c383be08b40ac8efe848357446c78bd8845b02446c095391aa907ce0cd81f1011e02843e281cf03e608b409983d9058507ce168804905a2018403e83d721ea0fe404781f30a6e1bf42478561048107c604781f085871fd419e8a90813f01441f58c830fbe027a0cdc2d100fa0f5c87a849f0942127404780a10f8a073c0f8839129ba19d40cd82418fea0cf47618b5e83e3372c0ddd3771bc9023e02a82d100fa023c28383d707f243d424981bb0e2a13ec30741bb85a2023c300807d0a0e06ec0f882072456510401980490aaa38941ee933d1b5907c61ab81bb014232dc0dd82d100fa0f5c87a8601011e4cfc1c980610142073c24984950a0e545c71281f10482012489a923d0c1e14f422284c326320cf4697957118ba0e645b28e2c84833a0c70a8b5b03c619d435b41f187ba00e499e85550c1e386c0f1871b1c5906ee05082d1011e06ec0f88207245601246629377197507c6168808f014206ec0e78cc500fa141c300933f03720f5c87a8393197207c4120867505861c6c66f42c3999633dc14b8331067a2d4a0ddc2d1011e0b0c300820728821554915804923ca01f428384ff26ee373c0dd803703c246243fd886d2bfa393227fcdd1036e07848b042c386ae0b4403e83d721ea1804047933f0726018405081cf0926125428384ff009244d491e860f0a7a570c22284c326320cf4af18d2f04aa55c40ef85a918ba0b5c1cc9009042614040dd8a9916ca37245a582c327c208da27fc2d100fa0f5c87a8601011e4cfc1c980a1039e141c27f866f0376156c0f086b7867a1b1caa186b71c991b1e6e48e3517f2405235bcbf916a5156e0dd80370ab6458499e83dd03e23702337c4ff05a201f41eb90f50c02023c99f83930142073c280c1b7067a38dc6c68e7b052e0cc45a944ff811e02840e7867509fe06ec35b44ff9c8e52ac0ef860f0aaa2132189c3130e2913ae39c863e895b1c0c151428580fa012489a87b0845b0b4403e83f90cea0a14024888282c308b40b080d2845b01f41eb90f500c212b42a9408f9b2a023c02a41698e721a8a047c0a101720284168808f045a0ac40b4820706260f5c300807d07fa0d2424c831723ca4d849be85950b521a8c39c93650aaa103c43687c3198a06e42df4169811e08b415882d1040e05a4189c3d70c0201f41fe8349093220da158c2d107ae180403e83fd0692126418b82070092423489a949682d30b4404791e502d237bc1588879006e547c2ad84eb26cd0ac616883d7011e081c8f2822d02d202846798def0c0201f41fe834909320c5c9b085950b521a8c39c93650aaa16fc44787c3109221b49a4840f16623aaa0b4c037014205a415881bb2532352401b9274856300dc6a8921b253105a605082d1011e08b41eb860100fa0ff41a48499062e081c03093610b521a8c39c863d0cae40242808168845b02843af822d197a02841168cc101420b4404791e500fa0f5c87a8715039e08b467882070c020ac40248fe5211a046429d80e90dba330c4358cc5037229f452442b1a3ca01f41eb90f50e2a13fa116c75f0cde376433782d1011e081c1eb875f0d8e0c4c84b8555045a22240db82b1147e35cc0288822845b081c1eb90970ce6479430084010a3653ec29d8e75045a171c0db8b6c8d8f0b4404791e50d8d19be168808f23ca0f5c03e80a121ea1c540e7866f0a76367c8f2807d07ae43d438a8485040e18043a142c180c201243cd807d07ae0b0487a4743836e39d47f28119009242345b68dfb0dba2924207886710e629f425a466f85a2023c8f2807d07ae43d438a87431b9a39941ee866e8e870b4404791e500fa0f5c87a87150d8f028429d86c68e2b0fe430086730b4653ea363d1e51cea081c0e7951703c22cea158d0f91af9023e0478054850b19d41424241967a2d6c0488a9d056e0ac415f8b5116c62e5c13f824081a701f41eb90f507f21804817867301a5058603e83d721ea127c25083f90c0219cc2d194fb1f220584ab845ab8e5643122cbceb525ca0a8a0b0c72b02c243122b0c6010cea1fa482d408f811e028465a44ad80fa0f5c87a849f09420fe4300902f0ce6168c7c88223235655c434882a3012212b43d444ff99aa334466c88c919ad12b603e83d721ea024433a86010c621cac3a14357814202e2032c0651035023e050808f01710b061fc8283201a50a406e87ae835b545c5b9416987364032069c5a30aa606b440d408f81420b4403e83d721ea05a40308553039e0fe4300808f0092034c9d4915709322f64441844b01d219d436686bf067a0a4c136837b04b213fca5385610ce109b69d483f90b56195c13640d385a2023c024806102d201f41eb90f503e6034cae8862702663f92069c2d100fa0f5c87a816900c201240f983f9091e1bf434b85530c023bb4ab894290f5e097c06980dd248e0d6429b947683e70fe43c7408f81420b4403e83d721ea05a40308553011e0b04047867501420b4403e83d721ea05a40308553039e0fe43008789054a07cc29d84ad06ad)) (q (ReplayFast.packedGroup 6 0x10c0168093003a0fe4300801b0dee065431a802702ba3abc152833d016e0a4c15e911f01be099a00ec00f0176016c021802d012632cc05090cd050a1caca59871f0d463d3405b807f154a180431a801d08763aba050c00f01760fe4300802d0e5652cc38f86a30086024c7a68cb3215a006c0ca8635004e057475781d9086e028449b83070f421b8c336825b044a02949fb8a85249a3cb46f140a1889214dc4564093a9660fe40408175012621fc86980a0812702041fc860100361bdc31a90fd2086123c2cb810f057e122c049866c82eb1804395871f218a165ca1a40d3881e36f2016c139005902fe61a823117e100b601686750176003c05f90cd01a605d419e81ba82eb016c021892702ea01dc9ac900d03e7529c01841bb996619d402d800f008642b403d844903e608bc15982b9037607dc68541bb83762b5a15cc331154d0ace2808dfd155a2ac42de8a8c845f32cc6e482b9045e195c54c8dc2845f140c55b822f152107ce2248cb30cea18040ef862d057207cc1989249147907ce6598dfd1532195c1b7852b05ce07cc15983931d5d0b9e51e883915bd0ace15982e68a57328c58242e7951e08cc55a40d3805a19d419e80bf219a00b433a83f901760b9c4938077253a195c32a80d3177e14ac61d94170ab514ae118855b0ef62fd2281c231157a1e0455f40d381a63722173c0bf219a00b433a80bb00b6003c02183f900f60b9c38985030a0a032c32d84fa8a071adc28284fa85cf0fe46e48dfd16122a6432a836f0a7e2bcca238ec2857336f46e4852b081e219c3ea80891a05021e7798086817f003c05d802d0cea0fe419e8505016e02fc15c81c500ee4a7432b865504da032c29d88310d9636f46e495db28910ae62828675067a003c856801b03be18b428d853f07261b2c6de8dc92bb6512428182b8817f02dc1fc800f017e071403b81c11a8e557c94e40bf8a0a19d419e800f003618b428a853f0f3a3b0ca248da8805b00b431c80bb001e141409c80b7017e43340bf82851bfa14fc04640bf8c020af419e800f0c6e0eac1fc94b3017e101c365853f1b7a3724aed8af6857b0fe415f93a6805b04e4016800f0c72077c05d804300b6180431b83ab07f242b4a598505016e054c3f48337276a0b9c145807b017e0a1408984070ac21d6c15c8f2d1bc90ae657d8ac5159a0ae415e402d805a02ea376cadd153a08cc55d44079d6a4b9415042bd9b7a37041ee840710ce1f5404481a11a5900b63008637075618e402d800f0086141405b802d219a05fc3de811300f500b630087e90ee2003c31c863707560ebc1fc94b302ca183405f82a10d9636f415e81130ac21d6c7968afb15b62b1456686ed00590af602d9109248e529c0b941138c0214dcad7875b014a08b205fc1131d6a165c33686670d2e029415e86f7017e5002089c113022a050c9da86f689f713eca2446cb94b22b0456482b315851b1e5cc8ca517151ade02d86b684f72a5c57d8af915fa2bcc13d8ab88d6f0fe432a8f3106f519be19680c68ab72fdc1188c3c8aa70fe422d849906f6195428b450183c6372227fd56909f731a45898b0e895f126c9e6444787f21954abf837a87cb037c29a43d987f219542234391828a3b721abc53f067a3b0c13f873b1c262b32194cc4729ce326c3bb8c4284ff09fc6de431386623102181c303182e30aa181c303058a0ae460c430398060acc60642d19dda089433642c38f7a1d5c85a42c19f8a19b215fc32d065219b215ed0c502210ac664c8c950ef63102142ca9d27f22c2a13fcdc11b92148c39d42418c0200ac01381d9075618bc9e69114845b0fe4333836f0a2d07ce48c890f08ea23720f8c39b06e9034e58480d283770b245764095812a2eb415e8c0f056a306a0cdc19b21f637520cdcd3f1a6234ec51f8cb081a72ba455482c915a902861f28638812b0cbc7a18bac811f4d4c882900c811b141409c8b0c801f023c3af8dd705a201f430083f9011a003c33985a30d2228cc257400f85a2023403e83d721ea1254300933f001e081c096873d28820254154809504b60c6c7aa8304812b0c0c180827f1ea9003e04780a1197e023c6de82d1011a180499f807d0a0e02540cd800f012a066c04780d283370b440478dbd014202343e281cf00fa0f5c87a8493092a180499f91350726183c5ec87f5067a570c22282551695025604780a105a2023403e8507012a034c3e28e891ade3a4c01c81618432027a069d0f91a950256046808f1b7a02843e281cf012a52ac0f187f5067a2cda04ac2d100fa0f5c87a8601011a4cfc1c9808f1b7a02843e281cf01a60b440468601267e023c05087c5039e0e6c030807d05064a1c9238a9302c6529c04a803081a70e6c1fc83d700fa18049438b55113a0afc5bb408d85a201f41eb90f5011a034c10391e50625034e16880d3011904f6220813c81a701f41eb90f502c2154c03080d282c301f41eb90f5093a0582046c0a1011e32fc0478db1014202e40f882d10336479404780a10f8a073c03e83d721ea023415882c10a7609041ac80e91d863ccc5248a7d16f90236168808f033607c48f2820701421f140e781bb00c20b44103807d07ae43d40508601062e4ea424c9361055216a489986a30e7218fc9c286cb04da0c0c12f808d018a00c20f8c19b05a2023c3cd804900fa0f5c87a849d23ca) (ReplayFast.packedGroup 6 0x10c317862507560ebc2c190ad03ae1b8c0ec85350f6a02fc3ab875d02bb1124015815d2522441c13341d9801e160c0eb801d002e1b8c312862f0f7a3b0c1d7805b07f207641a58fdf00ee0dd20ecc2030345075e29b800f002e007410181c50c4a367479681a398822f5c11a8b8880eb18e400fc7392b61005e007801d03461ba429f8017001e007410194b30c0201d40d1863b0c7e1ce439386a307f2116c24c850f1d5e143400f83d8834701d400b800f0f3202e20cdc49910c1061e143888081fb04c4180408da6a20532031c8af1e76006a00bc00f003a080c03a94cb0a6a01d407e8017001e007410194cb0556180432180bb00fa43dc02380b921ea0b641788a612b4a1ac48e2819b0aaa16142ce817700c63afc0eb8cbf1bca06f45cc87750efe2e6a031c08d1bd6018c5c78b5716762e2c5c686a7227502363638063197e06f46f2406380c64d9c01c8cb480c732ec0de8dd0802f003c00e820300ea532c29a807501fa003c00e82030c02005c31f872700c61804757851b00fa02d200bc00f003a01d407e80170b0a02340d18727030e128a0d1c07501fa005c04683bf001e007410180b900c2076434f843b031a068c17e41d9803a003c101807501fa005c04680b900c20efc2c283f909461c0c17e818d294e07c20d1c17505510236007801d040601d4a6585850aaa03f43008eaf00fa023207ec00f003a080ca598601010243d424f84a1218a4a442754017801e007410180752996180407e863f0e721c9c0cb801721ea018e2518437086642941cd900d002a47840318897048e57940d14017802e009c4e581932bca470a07ec00f003a080c03a94cb0b0a03f4393862303ba4a4487a8187886e56cc05c40fd80ea003c00e8203299647140ec90f50b0602e407e8225026e061c0bb88270335089645786df05fa096c38182a883bb4b8c4df41d9802e009c52089c283af39d44704197915e3ec400d418b904e118a0bac325274d04de5df832916ca208411a94e70efe314a05fc7570eba4a448828031018210e445c408d832e34446c9407587ae02ea016cc99192e1ddc620401d801e00741eb90f7005a1454099402d803a003c01690f707ae01f487a820529660fe4300878702660cf429d80a10942160c16386b100ea01dc94e8ec30cae0232016c00f005a160c00e83d721ee52cc05f40fd8cb6486470740bf814204ca016c01d07ae01f487a800f040a43dc1fc86010d6218ec383848f0cea01d47b295e51e76478481984470059023605f8bc4805b180431d8675067a0464099847f0a76023407e81e3005903f607e8ebf0f0a1de45e08c11056a307207ec1e3177a2ed41568baa811b36f46e086ab1b7d007604686650039036602d804300620d0c87a401d811a18041fc8c6d01fa003c00e85831ece02ec02d8043296604e419e8153066e02dc11881c50516063c03d957d01b20a84120853702a2402409b8791282a199a09bc1390a0a1ecc3318b071b45036600780b70b0652cc0ba90c51472044c0eb4093831a1eac87a408d8176003c00e8093219a160ca598139011a18940508224811b003c05b81390a0a02ec00e80930086160c128825f02fa43340c581370a7e09b4317808d01b104de05b8139037618bc0ba819a812702ec007801d0b0652cc04986750c4a028409b8ba303b1024e282813915ca180405b82bd001e04e428280bb003a01dc0498f330a7e09b41d586330c5e043c0468dc90a020772136c601057a003c1fc85832966028428d8799080e383c1ab4093801e02dc03f81390a0a00742c194b30c0209b4318862f01263d341dc8acb0a6e36f47968af684db02ec00e957d00ee180405b82bd001e04e428280430b0652cc0dd86e304be08c49c2818f0226429c57b809504823cb46de42318086160ca59817b0c6602840cd422f80b6010c03d900d02ee03749da42258c4a19d40078cb3016e01fc28d8799011e0e4c1ab41d9801e52cc2c186250142189c33a80b7196601fc28d8799011e0e4c29d8acb04fd06ee3de847d0f69066e03f80610f5a146a0cbc19b1bd5043e00c93aa81b3140455740a181021fc2047c05b07f219541cc837a80eb18ac314887b003501ce141808e803b003c00e80d9017601cc03a862b16e2006a03ac01d0142036405d80751e7214fc1fc929d0caa01cc09c8505067a2b8c27d8e7a81b3007405d80751199028600e800f29660fe43008675021e0284395871f145e02ec021805b00e601d40ca801b253a403435180270c6a0752050c3f90cea02ec02d8075253a0a0c80680d5014203620bac675001e52cc049410f81fa1fa405b40d98f721ef43ae904e8143035433a94bb287e1904ad7401d82720072016cbb1174e0ab45dc401d8c0200b405086290c56003c00e80bb008607147be8197004e3abc03b83f9253a19d406c82a504da02da06cc0a107f2003c00e80bb038a01dc94e865703824ffc05b40a1803a00b40508f8f017602dc02d8077201a0fe494e800f038a3df40e0860100fe0af47719353067a1414819845f01b20f9476191c302e6260c13f40a1803a00b400794b3017601dc38e809387f205d200ec02d07f2003c00e86750c5618a400d8f65091e005c0138192803b00b400e92ef003a003c01680bb008642b402d807b08920fe430080931eca1bcc333836f0a7e22b2049c00f0176))) (q (q (ReplayFast.packedGroup 6 0x3061da8660816b435478281c7003502860d2866881270a1c078408d98c630d43bd8078801f1d7c0078d9a80eb0f5ca80406380aa393a00fcd371799005e23088ac801f003c00b801f07f2168c34886f30ce6180451985792966018c12c875b032217ac86a86bb247e573435140638ce60fe430085a314661a442bc902f2966470c18495ab0f224fbc16181c7032211741a0401f802e19cc300800f0af20fe42d18691146649f48ee94b3003e09643ad8761032217ac86a923f06f6116c80381b10169007e00b86730c02003c2bc8637075e49841fc85a30d2228cc93e91dd2966007c3ab80b50b460fe403081b106f63f7c0b985eb0db61b54133845d0d45007e1fc85a314661dac34f869705f60fe42d18a3300c206c41bd8baf1fbe097c0b9949e802f005c00f8fb30a0d007e00f8017001e018c2b894ab040a02da031c00f002e0f4ca59860100c60cf200fcfb3003d01ce6768f771c15009e96e84d4803f01cc1fc801f001e42b400b8a5707a652cc300889d1d5e12542498d2f2522183c358863f072614f401381df00ea14f4181812f0d96136408d843f191e347c2908d2680eb36f46e08aa301a60f7443381a10faa34b408d808880e7003c00b83d329661804031c717258a160c6978744803f005c1e9800f29660fe4300801f1f66227200fc00f002e180400f86b10175009e36693fa803f003c1e994b30b0634bc049947e803b124c2264017801e52cc1fc8601003a080c00b805b011a1ba400f853f004e061c19f8321063e31b40508aff0aa605a2013c00f0dd214fc1fc94b3004e1d9405080630d46116c95e40638406092c39c82fd064a2bfa013c00f0dd214fc01381c504062ff41fc90ad2966099c22f825900c61ce439386a3093205e2031d3652a1a18e2013c00f0086080c5fe888121a6064c013806307f2016c05b93a9223e099c06f845f1f5d018e10183d70cfe43da00fc601001e0074046801f00ea061c3748ec30a76005c03383f92ada018c039831f019501d687b82f10d61018e0c386e904060594300801b21a622bc7bf82d505d21ac49b28639022a3f0474b827a803f0074046801701b2018c007805b04060fe403b929d201a007c21b8075018218a487a80938a36024a060c6010c760af41eb80b680eb003c10186390cae030200fc00f040652cc03a8657003e0306007820307f2180435880b70196153c0ba80fc80c7003c00e80d9011a096c13180630dd2005c856810f08920302087c00f0406010c0c9802704b6098c02d912b04c6016c1fc860106de118c21b8eaf07ae448405b40d9803a023400b80d900e7003c10183f900b64ed40e294b30c0201dc94e900d00e6117403a8657019601f41eb935d0d62217487a40d9801e00741018017011a2ff41fc805b1102099c06c80d51f5d03660078017215a023400e820308922ff4440826700c61ba429d88ad011a003c00e82030036018c3748ec30a76005c02183f92966180406d845d00ea49ec39386b126ca032c32d81370e0a37f416e829f1d2e2bca031c00f003a080c04686e900c502863008727053a12ba047cbd114a50236046808f001e18043cc819b01263aba047c00f002e023400e820329960fe4300808f014207140bb8b1f067e0c8418f8671274e02dc0e081c500b6155c07883748143003c00e8203011a532c2c1808f2b52005c02190ad07f21804050826304b60c8418e867100b61124075807b06de030205fce451eee3572050c00f003a080c00b808d2996160c04795a90a7642b4530833f258e0a2401390f501424a4421b84331159028634f8a7b2451023e007801d0406023400b808f030a05dc05080bf1f66036205fc727053a0bf2050c00f02ee0fe430080a10e4e188c9a782c101b10286007820302ee061417e8fb30225024e03e80b6811f003c00e8203011a532c29d8ec3011e188c0d1408f801e00741018017011a532ca59858301423ccc05f826302ba3b0c29d805b021e023c04982fc811f0fe4007801d04060234a6590f5002e471404782631e66010ca59860106460a74338929103aa10cc060c53b01d622b205fc00f2966160c050815d04060fe402d8601017e1c9c311934f25223bb4336826701820aa40be8fc5031a4d520bec60101560b4205fc00f2966160c02180a102ba080ca658ec30a76016c85680bf021e05f404980dd0892033c456415d80b6010c10183f904b64b1c1238027052602fc87a8727094610dc7d74113a1ea1c0c06c410f92ca26dc11a8942817f080c0c782fd004e0aa438190f4811b003c2c183f9002e18041d783ab0c4a18bc05f810f2b5e14fc3ad8eed011a1b8c0dd8c6d049a08bc116911f1f29023605f8017021e003c00e83af07561894317853f0eb6080c300825f04b6091c19a81bb052208bc11681130119043e05f810f02b905e622f80c11485057631283d707560fe40078601016e05e43b0929108b64dec88f850e821f003c00e8017017e18bc31283d70b060fe485682032966180412d81c5258e091c087815d016e075c0bc87610552112412041d7828e10ba0aec30505fa1124a2b813103da49747a840bf8a6e003c2c181d9002e1b8c30083f90c4a075c63680430c5e0eac1d790ad067e1ecc05f875702b907660eb800f002e42b400e828b066a0a24761853b0c4a112464a8c8508f62a020ebc00f002e) (ReplayFast.packedGroup 6 0x50e2144c3dd05110aae01d8834854b4e94b03418d8e9a0632150c68f001e1a3207ec21d01f90a7e53d923281eb0d1402b8355109e211c40680f5002507ce1ba92a303e50a761308f3485270da46ef4291879e0114878838126124cdc02d8581089610c413d83b706e9073613281cc851b07dc6dd428987c2362a0c7c21d07da17fc0f2844f11961f840c7427f8246522212cc3b70a8e3fea120c1c90bd9030e094849707aa46a412084da813b030c04e8d988187369406180031a85030e6d080c31b3909360e495d884831cb43594217ab16225400593c2831f0004789417f8882424481a412587f24f52091c7bd06421eca08ac43708720452061c51f2ab1027604e8da481774cfc30383d107f2125c03e92c51d82452caf880c281731474734408783ca021a04ecd9d00aa027405d8da11b3a0f441ee851f069a4cda04ecd9d00aa02ec02483d1013a0dfc76c856b049902760f3817f0176048c6d08d9d0a3e0f7404e820b1fca2f5c266834d17b102766d08d9d0176048c0bf851f07ba102c43688a910ce202405c83fb031e0f4403e812d024a2b4c93b87350aaa2f6410b84c9013a4b044859394842f281426d8485072904966d08d9d0176048c0bf851f07ba102c4368819039e04940748a4a831f36846ce80bb024605fc28f81cf07ba545c205886d10d220643e7806d024b079c2528083167a08dc11e809104160c2c13a8a9d05560ccc41f87ef024905fe05c80bb024636746d0818f039e3cb429b8a05171254542fc886e8247048c05c41678c2a538425941238176048c6d08d9d07ba147c205886d1152219c7e492c507f60f4427e831902ce085c93b90490aaa2f642668fe51b2e05fc6d185b9037a4e5466e417fa02a0b2c1628a9d02fe2b1a10bcec107a201f42648bd90aaa15cc3088d2f27b5059e20588671f920f445028bd7012245348d09048824736747968da10a6e367c50283dd0816219c243914c817736740b380bb06d2341a05dc0b7017601fc10b8381008a048c12042178176059c6ce8da104b202dc8358381008a085c68e4259816e1474252838107ba103443688651032217c142821303ce0e04a52807100fe011411b81b32a3214dc7a58bd71ec205ec1b841679b3a015405b81fb02ce096405d827f079a05a4a71427f9b4236740b3820728061f5413f420787ba1474243840d2bf2219c003914c82cf367402a80b7017641ac1c081fb1b3a01146d0807f00e2529428f820706e20cec29b816684830e0402d804504810a1692393eb201109fe8798db284f7016c21a84310d5a00c2136c3a72611059e5eb816702f60d9212cc20d12d508967a58224849f156491041678702016c5eb8a03016e01c40b38f4b08623f7c141951902e60732126c0b909fa0dfc323424b8bd22bd42f9424794de093c03d42178676081a10ac217042a038c41e4241a9c60e9c7fd837522660dc2118ced924a252942a39076845b016c7a594a7044b0d2ca8c4207816e059e1c0804500fe01c41fd8167294907c681b8001238d07761bf85a307f253c434941d986fe3b6492892470ad607562c681808383450412241a180aa063e1e883fb06fe01841bb85a109fa01243234169879a0e3402292730ad656f43234167a5460dc20aec1970ee2003c0ae81a1031e1d342908c9882bb003c0ae874d02cd05760b4815d0a42003c762819703aa1cf46de833118820c1c9504169801e063c3a68ebb02d1063e0ae818e82cf14840b4415d832e057487880bb292a01520aec719001e1dc40ec8f850a46065c0b4874d02ce07040248523040e4c1c5eb82f102b9059e007852302d21d343b881d91f0a065c05d816703830cf40e041678ee21ce436e817d05d60bbc60a8bd703ba38ac0b38b89050e55da0eec5850f9243420ecc19703b2003c3b881a10a7a15dc31c90f10a461dc4016833d040e02ea0ecc523032e1dc400781dd0a7a07563b88c9702d207543b981d9192907762918771001e14d43b88c9702d207543b98f3f1929076619c95a90b024dd20ebc5810c6d05a63b88c9927923e140b441d58ee200b40b4c1692c010686aa88f85290d05762918771005a0ac40ae8f8f115e2e2460a81671c55065e6d08d9d0a4601540e281a1032d06eeaa887670dfa0d220cbc1c50e9a06ec2918771001e14f40cb40fd90da2194454885f01f9065e1eb8771032e3264a8783312b3e08741038d5a838b003c6d341c1862638ea0ddc00f07ba148c02a80b7037607040d08d2483833f54ada41bb80aa148c72581a18342103a0d1c4d10c7106861fd80610e9a0f742918865034213bc42f82130b2a4024903837a831b086c0c641a187f6018429183e90e9a21b443284ef1152217c2ca8e5d06f60e8c1a7418d8bfe0634960419799324f24620418f801e37a20c6c8ab0c95023e255808e816b1aec05a8196830f061c5578ba9056e2eca0c3c187059a0aec603418795a20ad456341858c0616ca0bec2b102fa1e143be8ca882fb0ac46268779189105e61e983bd092a124c948863682ef31d463c877318ed05d625682a101020d220b4c76d0ece096c34b86de82bb4c648524157876653ea09bc2af02ad030e24980c2813b545c04e41138922296a087d5df001d03fe1fb825881cf209407340fd87d21932078c3d31139037e1e990ea81b30ef407f40d38bf20a32065d5b9253d)) (q (ReplayFast.packedGroup 6 0x3aa412b8e8c81db0154012860d00920dfc1e883630af615ac1b0807d07ee03662c6844b0c1610cc1a4409580aa070c03080d9012a168c53993a9024a03fc07681b10322099c0ad8e43004a079c2d193d910ce3f242fc95bb1dfa41b42aa8dc90cf24f720adc56d08b608049cd82490bae0c02076c09501b2056c0e181b7006e00940fa805500c2049422d8a732752168c32183f7047e1ff410990090c8a09bc28486710cd218242f285e105523ffc5c58b57202a2e1c5c786f10ef603b446a415b81b2052e0e18dac812b036402a85b50386025416e8e4307be05942da81c306d20094a62813390ce21b47e488091152035a04ac061004a0b7404a81f5036e052ca62813310da229c322414b8386390a099d4c510ca070c0128fff0b923634246800c812b070c04a8e8a81b3076402a40958386086c01281e707be0da49ec945d269617f443381b5012a3f24357904881af3bf482486af07b64e540ad8095ab1e4a22012c02500a900ae24e8348804b13d4012802b198d0096a42806107f600ac201800f04760124a4a80250382025490480d706f63f7c099844308c64504a3a40958806003c1fd802503820124a6c82d5292a0f5c030807f0cb212442ea80d9233214642978bd903320cf42aa81892a6e1624094840f08b60a9c436837b012a1f0c2ca8ceb19c216fa012c403001e0124a4a83d700c20fec15e8585214a43dc102814b21a2429403083fb00fe196401242bd8806003c6649495057a1494207886710124b0465b42bd99ca5454128c15903c2524211dc02b038632ea0d4c21b056900ae01584f48317100c0b69517039e1a2404e8719171100ae0158da482bf2a841069517039e2cf208fd011081d00ae03083fb05f6100c007811f290a0124a4a802b2b3a161485282050297574434c814b06f610c40c5815e8057100c0078049292a482403083fb00fe00ac06b837b1fbe04cc8cc844323b6118c16b9141015104ce024806100fe00c41fd8bd90266431c0d48c4481af012403083fb00fe44cc018823b17b2466406b91da84770124a4a920907f601fc8638f371e6a06a609482c4805700ac201800f020b0c4c6d3402ba92a073c201800f094a369c201800f292a012479685372a2e01841fd807f23722e2443688a904760dec7ef8031020a0af4132826103520914015815084770f7c2ca93948297164c76985af032a064c12e86cd04060942099d23d22a600c208fc2fb079e100c007806107f601fc32c948500925254099959d214a434487b8205004b047c41395e505864024322908705524ff48218ed301263d741bd802508b6495a08fd0a50b0a0fec03f83cf0cb2018408f4133a90a0beca4a8403001e0fec0e781331b4e545c0248403001e01fc18985d50922536406c919905aa14bc5ec868d2bf60cf42c49279172a2d445b18b97059e5622099c403001e369c10d83fb00fe0bec1e78659290a0b24804814b00c2191415484a5292a073ca8b8403001e0c1c5a18b411fca1a3409991b90e6621b45a3881904760cbc012921510862d12164c3df292a545c1fd807f079e1964201800f00c2084c18394c510ce21b44398819115208dc11d82c9226a3cdcae642c99fca04640528213094a525402483fb00fe0f3c32c84e1001e01845ec843f0d3247ac1bd845b0d46495c352908d0c7217d4346864b0ee21d2c1878aff0a3212d425d86ef0ea60b24536430787be077c9a543018d461d8418042fb8386366216ec1c31c9505b616e804902d90ba66b6949b1d190b9e2d183f920fa320423141c587fa0bea0e1c1c5038500061ef91c7000247d215cc2b90819071665a805505ce100c0e242e789ea0f7ca85855505ce00e48fa843f05d21c24a4242e9a37221b4454886707be542c01c91f50d6a18341a8834508060c1c18481e303c236aa173c4f50806003c17480390c1a100c1a8834507be46e4a8591f510ce21b435a88a905ce0c4c183c165043617fc9ca882d0b2a10b4183431384d636ca183d3610b6a0c1a174c2e91be50c2601c860d068a0f7c8dc950b23ea219c43688191152202496086b50bfe0c24216882c8613086c9ca82370b720c1a174c0390806003c17443078bf620b432586490dde15048514303a68e3fd2180c3fd08b6168c41742fb8eb619e433342e9a6de47da0f4c1e902b2426491242e787be4c7a16ec5d50092018403f837f1db24944a5292470ad6110c899818108be00c437a8701058e03120e0c3fb00c23b04025807f214a1c2c8cc84b923b64ff406bd57304be098c06b81c085ab095422286a885a3368c8c88d94859b00dc6d642c7a4a20f4409493990ca245cc8d18c8b0042104a162d00902c709949db411fa95a057c2c995cc8217147c738410582c631143cb4097823e3632015c04900560414084803121b2164c30b837b1e922f62015c0490f360f4404b802b0c3600c408590d88587579482941119fbe118c24f811084a70bf412d8252858317fcaca421f9de2087c967912685733e6415c42b38e020aca15dc3cf0b020aea0bac2a30e0205d2015c02b0b2622c424142bd84be0974a3042bba1ca200215cc3dd0a3a13b215bc00f1b490ad66b2800f1acd07761bf8ed90ad649441e8807d0d26077418b818085671c0c1a442b1a66a29aa136c38100b63fec1bc916b04d90abe2e785d91ff60e9c99b42ad8fca) (ReplayFast.packedGroup 6 0x56f420183cd008a0e0402d917526124cdc02380970886060c8f980b7207a4b0c1bc807d017208b2038c403001a025400380d5010602741b480711bbd0276041800d012a001c1b4809d0175035600680d506d2035c05580951aa6003400383cd01aa49cc2aa809507c200946ff40d78806003404a80071a6601c603880b681ab0034003806900a901b60368292808f0f3498493372a3215cc023409d8b6a0254006800700d20272067c095052502ee0348eb6813b3ae469981fd1d21025604a805500db00348788007079a0114201838100b645d49849337215a025c221856f296202dc05c80472a3247cc1bc81cd04d9011e1c0804500da011c70180d504ba16bc136404780b60de41ba8f35076e011a04ac0550806003400383cd008a0e0402d917526124cdc2228443012a56f481e8689012e02dc96280b9013a1dc419e86dd0a7a05f40e9876d053a0de205cc07d079a0fdc24781f306921c04163409780fe0fec0829208812b003400383cd26124cdc201806900e202dc05c84430702016c7508045048e025c6e2820b2bc6134c26680bb021602545eb8c15059e325a04bc00d000e0f349849337080601a403880b708863a842b5812d257e57dc05d8095012e14f205dc07d22ea016c1c083cd008a0fdc7fd8375069244cc38083c1058e529a038c3cd266e45d402d8381008a01fc1fd8071294a05a41a4845f226647cc2d383c12a32529c07589550c8902e6006800700d202e400680ab1a8600341e693370aaa0f7c01240b9801a0f3499b930908860e0402d84031d4215548ba8045016e01fc1fd8071294a05a41a4913303ce1bec1e0952d294e146416d406da54645bc3564069879a4cdca718259298d001e02a8007001a42b487880691cd6399c0698e22800f01a40038e6880d301a40068381008a100c05d808300da43c490480b680db02ec03480071ce239f405c806c817701a40068381008a033c8789209001a033c85690f100d2001c201828901760ad47398e2b1cf214740dc888b081502ee00680cf080602dc1c083cf1fce02ec00380d702323f943138631045203b454a8bfa81db08740d440d7819e0034a9790f100d210fc856886b1cde3894069c1b904a1033e0348007001a0e042018e711a4639f405c80ab012a103c04e80fd1ac902eea3e8069800e02ec73480bb000e01a473e852500db11542074069817600340348ffd07ee3fec2ca80071a820f7c03640bb85220032023c25d019d001e0238403000e02da04bc7710139001e003804705121834006838108063b642aa8095013a05ac93b4095801a0e049288ed900b6100c34482af0b861cbc7a58378808f00340558007008e0f7ca2c80951d95011e0068381000e02ac0238469000e00341c080ab008e39ac2348095840e39ca023d4a50b2a011c69c82ed00db4ebc9424047a94a1654a2d840b10da22a49ca840b10ca217c43388091a7a17e443780470509001e9b7800d00d2100c05b800d00d20fdc7fd8595000e01b4234900280db17e40f38d25272a228c7e495570c26129c68e40078bf2079c006806907ee3fec2ca805b0816219c43687d51f9220244548613272a343cafc80f70112034c0038213105a19142548e1880d30e0402d83f706ea116c76c950924a1011e1099554804b086410b8efc801b32d4a428403001a0da4031400d89ea0bec006806d012a02ec6c68025258a079c02381bd00d2219c4368fc9103208dc11e82131b2e402414b904902760b2c07d4069801a01b404a8025258a3b0403e860d2426103c28c8da107f21244a95806f08b601a452a4095812a0b44012406d9b3e011c01281e707a201240de852527b24054433886d10d221cc7e4852910321f3c0b38237042a01b2023c0951b45003602a84f5001a035c0238165012e100c012860d012a1a241cd93a1294a17542a680ff1da63fb206bc0ed012f009404b81651b4e0f7c8dc886710da3f2440488a901ae06f40f3821b2695035e1ef81c306d2035c0124105a94a07cc79b8644812f100c012860d012a1a240e795170462025c8dc80e910da292c3e18da3020a093c6ca41058aaa0d642e0847b16fd025e012860d012a100c34481cf001a39e4715824f0bbe02749bc818a801b13d420180250c1a02540e18689001a0e6c92394a50b2a025c02393a105ba17f4109900909f222ea04bc1cf0359003604b8d9f07a2369c8dc886710ca21a43e780251f924f4c04a8da305e60f7c01285f7091a45f400680072081025e20180250c1a025434481cf2a2e025c29b8f2d1711025e08280250c1a025420186892a2e073c1e8804900c204940fa8b3d01222a7404b83a107be39e49ec90651dcd025e01b802503ea0184204934b10ce21b443482130fee14a440c87cf0c8a08f4936806d012e0c2c13a800b066605c40b788410aba207a092ce2b2372025401295170806183434481cf129638ac9f38d8d10da206409281df03f23f940938e1a824b00944a582370426191471593e71b190256a4284f505f6068404a948481db03b416e40ff83860da40128e4b07be04cc8dc4095838602546cc40ed838609ac70e409580aa025427a83d509fa05b204ac09501da015480e81c3080600943068fff0a1503b602a80ed03ba02540a581b701fe01441f0882281ff070c6ae40ed812a03b407f826b03860ba207fc1c31af6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4400740ed81da458a07bc0f72389052e24f925a82673c5c007412581ee146a08fc42b001d044e07b8514821719dc0074107888a57c2053c3e3014d04161e7880081ff18a499040fd891e1cfa075d31501d503ee73390ed1c8503de1e4800e81db0fcc00740dd81ba118a075c04b005e0df492f845b2a12402a070c3ef06ee53cc00a925e81af0fbc1be900b009600bc92f85730862118c069c2650b5e320205dc3890aee0d7a02ac52d0ca101066cf805519fe02ec02040cf8a5a10842be86508177350c006838307de414405880d701764b1406986812382081487b8579034502ee10e83d50c8601f40dd8d95019e1a04af3864319be335c3a680ba81af414429691c1019e4b14069cda5043a034c82a87e11f9236a46cb80d5924a5092069ccdf199e249419882392849033e6ca8cb5017345dc6d2404199fe350c069800d01720fc4828852d092202c41ea864301d2035406784210ca21b147a7804081ab549c1f8905100fa0f5424883490a5a494476c844317463a8453586fb1f46036c95c40d38172003405883890822108c1ea807d0c8612441a480cf0842136c362848f1e9e113402086a10e62182a067c12d0252363465a8d9720aa1f84404870e8173366c05c8da0817708a45ff40418082143a05cd4111a25000600087f4816f00046de40ab8002378a046c0011bd102260008e6280f3000472f4071820e01e43be808c80ab367c0068da3011201c467f864300aa350c65a81bd05a6467a04ecda522b2366202ac3ef00fa0f1cac38049005e0df492f86c92546110c06e84630a5a0154a9386170b16152434392c5207a06743ac872102524ae47dc90af0dc61eda044cda31a8601de78a8d9a80e302c467f4069800232fa02ac3f709220d22021c69903a90106605850c801b00046ce40079a12000600380010156100c044800f03ca56d49bf8c8f0faa0f7421f88671ce6103c292901b1cd6462c740400787be001c13b8001801a40c40008d42800f11a40008007013a01a2000c0890806003c6d3800103e202aa000c0ab1b3e026420180b70002022403890f70252363408c83e100820e942044001811201c404c8403001a02dc102805500860fdc00085790392093452f801b08be45a2000c00d011201c404c8403016e0814ab390f700020cf4007805504520fdc094807d00b6010c0f982a100ee08745cf8b43046a2fba000c089231610fc000407180e202e401e81e5282502e603883e10806022400780071c960b0470e407180e201541f084030112003c00685b701720e1c05d8f2d0a6e033c069803f01d6100c044800f013208a410e8bf0819f100c1f08089001e001c7258e431c8a103410f88648177003403880550b6e02e41c380990806022400780410452147c10c8bf10be22fca020c089001a0104a6c8403001e39cc6e083b1237102e61f080bb01aa02ec2018089001e001c0068e4b1c86391405c821d11864b7c6c640bb801a010404494d90172035c07080bb019d0386044800d008253641f08403001e38ac70d851f0762101206bce6f1132389205cc4030112003c0038e4b1c3a391c722851f03720874602811e80e30f840448403001e003402a805b07ee02e41c3837700e2035c069803f01c203ae8fb8e6a81c3034c2ca83e1221d035e2ca80d680e30f8402a80b907ee003402d838706ee16842ca8a5f08b6117c04483d32266035c070807d008212e40188737018a01c46ca8acf273903861f0805507ee003402d80b9070e0ddc2ca80890806003c68a910f1a49035e2018089001e001c725910f1c390356069803f23ee226473340cf8806022400780ce81a7100c044800f1c5607c471140b98112100c00780b91b2a02ec067c8991cf102ee0698da28173100c044800f000e392c70e80d31c8d02266d280890156100c0418b8080e30f5424b80708157001c6cc40898112100c055800322e2350a055d171000e02762d6800c8113100c034800308e101c609484da80d33414003c00700d2100c15b40698172100c003800f001a01c4044805500d20fe47fd85a900b60e04806845323ba149429b809d057204ec0558c60813b3684044c0b9013a07ec067800d00aa016c1c08007201a117c038939f08a602ec9da951901c2103c43388690faa3f244388089209212c424040bb813a003402a80cf000e477405d90191b6902ee05d8d94819f149405c40bb9dd60e84aff40b9801a001c201800f00aa01c40348d9e815747b4804409d88060034003800f00aa01c4034809d0a6e02ac7fe807f07f23fec2d4805b070240348ee8045081e318443391ed1f92402406d846304f602e204ec055001a016c1c08403013a001c806845f00e24e7c9da951901c202ac00780691ffa114c207886710d23f244388481087e02e67908364813b0034003805523ba100c1fc8ffb0b2a01c4055800f00d23ff46908d150372156443b840e80d30e048ee8045067601a204ac3f91ff616a402d8381201a4774022807d07a23b64928818104f60c5c7a592cd045d01c6201800d00aa01c402d8381000e403404a8fdf016e01f476c822524a1025602a800d00b60e04003900d08b601c42018113016e01f41e88ed90b0e452a038c007001a0fe47fd85a923ba0e04201800f008a08441e880b680db215c1b64047a3ba01a2003c09500da01c40678007001a) (ReplayFast.packedGroup 6 0x335c074818b1b1a02544198cd2812b0fcc024807d06fa561c92f940d1e66110c08384c914d6152c06e4069817e011c03e806901560254031805708ae48dc42d87e501560fac94940bf801a02fc04c8da301be36340a781ed1ef219ec1c18b2a81bf011c04c8129022a36840818d9a8197003465a80b1008d02fe00683f3017e011c1ea80cb0c02024405c90f71b1a059c0de8c830f963bc481190f91c49032e05f8d99007206f48ac81611ce102fe65a804702ca36647938da480f701046d340478082369c04c8047016501ce0f68d8c808f01cc02390f12b7a477402d82df106a366a02dcd231a2a4ec468d404780e602fc06f948b18ce0e2c0ff86c9281a110c98c80470a5a047ca958da900b61d8481e80cb041a2a844b781dc80b73dd44e54047871607fc1f98099029e011c300811f097a073486c40478132053c1c581ff008e4bdc6cd8da11eee3e6a023c38b03fe319c022804700b64c9c7a5822d00f607940c140df80e600341f981ff079a02e43038081020d02fe03983cd000e34841f98c67071607fc364940d08864c6469390470da202e405f89dd295d02fe00383f30132053c68f8f770a4224cc2648b328173020424b834880e702640888d8d001a0fcc0c480730172068c8ee851903a60684085860101da3632039c1890216044400683c701320764039852d0a0e04d4acd810f017e391c0f88e4c817f042c283852d0c02026406f88db033226fc72d40738216363404c814f00e6391405f88331c7e0e145954073821618041f98d8d00e603b60f295b501be48343e98e53249e38c2039c099029e042c1f98601078e0e1494f80ed0b5207943e085550266430431b81db125601cc4cd41d98312042c08880991a4207642838135021e349c0f8c6d1144907660c4810b022200346c68099029e347c7bb8b2b070a074a0c4c111001a36340c481a323ba074c0ec8d8d2b6a1f4c7788219162a43bc72941ed9b4220cc6cd41d39a3e20cc68d41a19c8a02fc42c8e3e831333fc90f8d988223020424b800d07e60f1c1a486010222068c8ee8cff03b256d43e98ef121420622088c497001a0fcc04083c70692180467f81110a5a06840e94111801a125c1f98081078e0d243008cff013204440e9c1d303bb39dc5908e5483a707940e981d99c922c8471f41d3916e3692088c49707e602041e383490c0233fc0888385253e04ac327820f03ca2f220e2c00f0792042c300813305f218da0a9c00f07e6042c30081d3110a080c07b401780920594074800f29f2056c30083c907e601f41a4810b02a6055c087913306e2005c0eb85391159005e00794f9021e012430083c907e601f41a4810b092a005cab881c906fa497c25e811e82a73f940b280e90c02003c1e483f300fa0d2408581c503ae054c3188bd882a7003c024925f260e53e41f9810b0c0255c42c081530dc6097438841d78866070a0a9c04924a2497c21187bd115a054c23341c5801e183c3988533281a0d6426c41c1801e0f24085860123ca4964298875b038a07042e887ba8123180400783c907e601f41a4810b098e024407b4135801e0fcc29881d7001e4964298875b03b21ccc395860102160f24059875b0a620fccacd953103821a843dd86e304be3ee409a41d9801e0fcc300810b0cce0f2431b87b90f66171c14588bc83af02e405941d5a64e0dc494f41d389ce1e2c8e14017801e0fcc30091db099e074c24984c3002d074e00783f30792042c3008349099e055c2619415023d07260e484e6839b3dec49541c98ed6055c1308f5e81db180408592d10406003c1e4873d0c6e47749938385253e0a0cacd940d0b52163c34d845108c6322407641c3a4ae075c22540d98d3203620e0c3f3067a054c857867d0eb614c4a6485110a2610dc8eb904a836b193c5c94199867a42bc41d41918eca0eb41d583af07e6159420e82bf03d9060e0c1895c81e71244079406f80fa0fcc248852d00dd06266ed83eb033101be0c58f9f299e01bc5ec83890d860f1c03e84890c0e0c5c29684910312231c0c8874083630f1c210952300a9062e03e83c707e6125c1a4818b0c0e041c8d441ad8a5a124482b92b8835314c4a7a409ba9920eb433e85310eb622d404d952483470f1c296816c83434a7c327959a833337742b38d0682230e1499387491fbe44f408841918cfa42bc7dc86e3277d063e82c818b87e6108c2649250822b0fcc1c182e720fa1d2408a943b022106261ea812d258a44a426e409587a202548ee94e281d71d6c29880ea83031c343688c7b13ba123c7c540eb84e2420c1de885b055a144a065d32701d6032a0b8d1dd019505b61c7905882d30e0402d83f906ea4c24218914a808301040b4816b81620032020c041196905a60c78cfe81af417c82e40cf884e13fa061c52d258a0f5409480c3019d02e61c791c080570fc40154077887e1082020c07707da026410e93e502d2010203bcd99013205ac02084a502da190c0b8804901724c2caf380771b2902e604c816b008212940b6864301724c5403bc0d700ee368a05cc0b91b2905c6033816f813202ca0b6c0670b3105ae0338099010602ca0b4c1e511b103ae1be845b01d5010e1be83c524be010c1b140eba07a402a06bd31501d6035a067c3f1019d03861be80e082bb13840ae4157877a055a0b3c03905990596058800e82b7)) (q (ReplayFast.packedGroup 6 0x6dc01b87cf0ff2457a035c1b72582201c414401183ca00d41f4848710c64a040088ef680d304bc03b40658f1a143202bc73d098642941044051aa2e1a546624049801e0fcc1e4810b0c0215dc273878b018d011e1e294f680870064021904c8083168c070403fa6323ccc9024025841a011200bc3c70911004e03d8017001a0fcc01f802500261804085804700ca056ca7c8db519b200dc0db805100824c5c72a4047810e43e401f8013008e056c6ca4047808e021c0098601001a0fcc08590e10f962b6467f40479b36021c02880471e3e1f343ea868b19fd011e0068013007e0df48688d94808318041f9807d21b2012408583c503ae497a009c073004a00fc0068041008e004c73b931521f238a2009c00d007e009403980130082011c0288049002e015c04880690bf21b0418c90a1276238943f08db50b8a3f248368e2c80d3395470f95b7036e086401b855527e607aa02bc00d007e00940398041008e014400b93151caa399c3608319214217e473787e100d23f248368e7a808f336c66c8cd3262a011a020c057008101a633e808080af01440de8219063208dc4098811102a202477887cf1de601aa023d3b119990106012807319a6015c66d83e704320c64034403b83ca42f2009cda500ea01bc5508073004a005c020803b00a233fc01a90170fa61f5c77888530f9e366c1a383e71dea453c986882924de47e47ee8315033e09e422c87eb0f7e22343f9859b027e15142a1801301f220aa01dccd5195e3334669803b068e0f9c02b91bb0fb61f4c4068ef1008e4542043c025196901be039803f001a4c5403a806e81030fcc075407580e6009465a8da50bf233fc01a81ef24d6366c3e987d710a61f3c26f9181105101ce006803f00ca005c039958706fa4944364804900fa0f141f9844b008610cc0da837280e7019400683f3007e0df492880172b0e1b24225843106e601f41e284331726197c10c8bf280cb00940b740459786293c23a8bca804b00fc0068045002e00940b2930b17420a440328d211b6a0aac72a4065802e003401f8025008a4c2c63383f3052215540b28ba100ca180467f855500b6387c0828e012155019668e8e671c46016e0dc8a08804b0034058803f001a319c2aa802502e2016c0328e57055638a2032cb2100c901be0ee8d2080cb0a9470f4025801a00fc00b9315004a348403781dc804b00fc006838b18ce0f141f98017004a19f4039807500ca3694006803f18ce19f40ff843f0aaa2c8472d85671dfa149c386839f11350196006803f008a005c03240759746348c0c08d2680e7003433e803f18ce2e8c1c583f3002e34747348e6d04322c843688e5117ea195c7fd4025807e0034633802500e63c846d24073912a227c7788f2b205a021a037c04500cb010c9934025878a0e2c63381ff0d9215540228d2303ce00945e489d907ce05ec68d8169264e566c27981d4807f3664039808100de00341e5807d07e618041a48485012a01d40858099007e459442390f921c236d40328e1e807f01cc040816b00de00341e5807d07e618041a48485012a01d4220810b0132336466681e1007e056410c806519a605fc66b81131b1a070407a91fd19bd01961f985a300ca4b6204ac16b002e3354733927d012343e4711406f9b4a01bc039808102d600341e585f9012232d48b2884f108e3fa47788219063241b477a800d1b4636a40d48d9a812317e422083450122459442394211b4102462fc834519ae086418c83eb090e508406b4081801a01cc1e5807d07e6005c04080910c02042c1a48485012a11044d2807526ee333203ac10b0c02081487b807501ee04642aa87070279025666a8219007243e40de8e23013e01d40cd8e648123020404884411e4e269466d4081801a02c4039cd99013202cc0398081012a005c9b68e6723ba027204ac10b0c02026469082190166005c68e8441001a0fcc1c791dd1a360f9c02b90e11dea211c3f1904506a6215c01f855506da34542ca8240810301cc04c8cff016616d49b6803d0216003430083c9002e027407d81e504321f0494f959b1c4615542d481330c6e080c71981011b1a02040898b930b5614e2039c0990166003400b8073012a026c8ee936d013b2c54728409b9cce39dc0ee81e52b6a159c2fc83850fb61f4c1f58fe9101a3bc4737906d228e39ec005809a812b4db4048c0171e4e39a2039c00d002e347469181e7088217e47938d21071e19ec8ee8d1b00ae029c68f8073075a0ea469385270e1a31dc630829f18a901ce8ee8d1b071e17e4a648d2721423f2c836406f802e367a036d4091b3101a68508025256a1f8c2dc806c808f1214a1c815922a2004c8fd848d017a048200bc0411b4e011c03e80170a0e0264034806f001901a600b804707aa01f428380990196019c006852d00d253d40398d8d012204b46d28d9b0b76365a048c52d07aa53d433d807d0912181c283849107fa06c402a842101e6143c286857d0d8a3ee43b2865d258a1644a18814d255217aa039c04700fa005c28380cb001a030c6cc8da50fa23652034cda3008e01f400b8507013a032a00bc047017e0f5403e800d002e0e240c74017802e019c074800d017e011c0c5809500e5005e05f8047013201a4048801680d3011c05f804900fa01a400683f3071256dc35c925080d302fc02380690162) (ReplayFast.packedGroup 6 0x20604e807f07ea14b42488080820b181c082411384be4442088c07f0ede1bec37340f9ac0203e43c1877f189103e66258785194d03d663e81550db903962c28577039d02ee2358a46815f293423b8a48810b04b417e40759a4a09ac68a40438186002667f809d001202bc65a80350026005c24e80530bea01d406080e5028e02143ed880d0176010c08b82951b4e07948ef40bb81823662004c1611b1a1f9c0608d991b3e00d427081e5001253046d187d90b8a3c8c6d485272716215405d8da481cb027400b801300ea04646cc804328c9030601e940910a20d5203ac09d093a014c0a383ff230a145c0608531064e4e1a00bc09d0026107416d8419028e005c03090090606529200bc41d013a0f1c1e583c9093a051c8c2904d28ca045c09c82e10632107c08a4013801a01d400b807f013a127400994a50832108c25b82da8027027403092d90026198c20e82da802f01fc04e807504460034089849d028e0ffc00b83c500a612dc32980c105b64134a32811702ea0b8418c8110802f01fc04e8075028e127407280f5209a045ca328083001a005c089813905c20c6407c8053096e194c08882da81f3027408980e5010601d407a904d28ca003400b81390632051c24e811705c2088407c82db0eaa045620c8bc881f3105c20d8bc881eb01fc04e8075001a12740a383ff230a145c20e84b681cb027403f8075001a12740a383ff01ca145c25b83cb19fd039604e904d28ca03940938cfe81cb027403a8147093a045ca3281410446003400b80f507fe05d41518eb5067a0f2c53d82db1a4e347468c841b088230fa03ac09d028e0ffc054802128ca0034056805d00be008c00a93892012005c0898075075a107420f8419032219b4335918501ca091418684650d4203e203ac09d028e0ffc054802128ca00340568017027202741ff9389028e02a40109465001a02b408982e100ea04542f181fb1b49045604e800d230a109c088c423179101d604e814707fe12749c4829b048a0034054802128ca0b840298607015a017c01180152012044c03a82db0846109c33480f98b624aec5508bc880eb01fc04e814707fe02a402e900908ca1a6c7d1849d27120a6c122802128ca0b94170800d022202b40118015015e03d408984f7078603e495d8aa11b5201d45ee8783177503e636e83190229005e03f809d093a051c1ff83c70a5a4ae400b9185116612dc303938901f204a20a0c2e5217d0456074808e80fb01f421f94090a5a46a467f407d887e502404e80af196a00e41ff83c7222e108405c8707023217d443a406980fe0274030849d0c8a109c2b2952905b500c627084a500d200c203bc73d0d0211b2034c083078e14b42488f9d0e7a01a2032c09d0a5a0f1c1ff8491025e01540d880648063000c061809d078e01dc04f814106a2113488b8421006204ba03bc07f0d3e01da018c09d00fe0d440b283c7013e14b41ff848f0e6a0bdc17c82f10c161f1c03e85490a9a1544a5380af00c252940188cb5022a029c0268687003657943b4817d1cfe4a0c73d4165813a01fc29683c707fe124402a81b10e6a02020b0c09d015e32d2001c09d1b3e3684001800d02b702b467f413d9b463d046d2400380fe02742838003010604f40f2806980d2323a09ec13f027a32d209fc0af013904f609e806703ca14b41e38491191e3e7421f873525de04fc210413d80fe56d43ed87fb03ca0f1c296850702da03cc65a8c8f21d210fc2aa80e9027a36949d18d94827b108417c8735016a04f203fc07f0139041e1bb85a9020d05666558a29018d053e26b938f09b105361198b72824317dc09040bb887e02ea0a0c697156504fe074813d8a5a445c17c808e826b097c131826505321052096c2b305510476212959081cb051c46882da81c72eec62f8b9e81931a0c1e485330e6203ea029c07f07ea0d22015c6010309004e03f802b29ca1912004c03529521f5c3e787d31dde04740de8e9f200a0eec07280e30012014c84983111e7a0324009407d878e0fc4248807d010104561e383f1092202041c1807d80fa01dc08a4129884210c40ce40e7878e0fc40738175064a4ae2090c1fb284e3fca08ac465035a098c3b4411186360b640ba41058b6219a205fc0bf0f061df45ce40c187ea01fc1de80c100f6145a075c0eb292604ca069d2050862118c34c80d281ff0df4923843707ea01fc1e78495099e327a02bc1250c02042c03f80cb079e012409980570c6d01be1fa807f01fe01ba081c3c9020353ac04e40fba51e077c9128f9d0fae0ef442585630c6d03e6095817481eb0fd424e81470f4503ce1e384910a5a3e72076c3f500fe10740dd40eba286049204bc37d00c2012c04b900a81c3019c07440df8656031a06ec3ff0cb1035e97382a9064a02a2065c00d018702b404e409b9b6a026c74e40bf96d21dd45b340bd8d8a03f2059c46108ce1a6c12f86e28163042c8d740a7a6324bbc88b40878c72021c5dd409f80fe1732009c013028102760098d4281370fa40c640998e064b9a04ac3cd0e6249a2048c6850db617ca040c0810691021e398833c81031f1c03d850c80fb1a7c24d807b0ffe143203dc49b0df60d2203bc6a10c161bfa03acbc908462f5a039c627237d01be1e384d4801701fc3a34005837a002c00294908017086c0de8237292220540058fd0806f))) (q (q (ReplayFast.packedGroup 6 0x3c8400440119caa348441481e51c71002604e8011015a008c63383c501d2002421f922706be48140e78423002a006400f80b3008a011c017c46f1705007e04e8043222e108405387dd0e6a09a200cca7d015d00561e28009087e489c0088c6700a100266338011196a0f14004922706be073c212951716fd002604e8019001200541fa8c67002202b465a807f0df2010200cc09d001200541e2809f18ce00440568023196a0df490280972332073c550820d2a2e2ce200ac09d0022008c00a802f240a024493291412011005604e8c67002202b40118cb519fe005472a89151cb1005601a8da31e12369a004c09d015a33fc04e80ad001200540088c67196a368c01d8d9a802b0274008802307ea0df4069802e80230274056802318ce0fd41c480150b8a414465a8cff1b4e36840088d9e802b01fc04e8c6707124c54adb801507ea015c05480e9006600641af80ad00460f1400f81bb007e0214932804b099629aa025c07f013a0e241af95b7002a0fd402b80a9003e0f140569315003200cc01181bb007e021422284430142012c0498aa10d0218e2050c09d07120d7c01f844508864c54056820d0d024394a43404b80fe02741fa82b301ae043419281750096109ca02409381260cf47c495cf0225024e5df8da8810b01fc86a9335051e0a2c12f825b02263d2405c91991542083404295cf234615f42668140810b02e48cc85f502ea4d443838da51fe633fa01fc09d078a0fd4011801f07120d7c29c91c1007e027403f8389078a007c29c83f506be470401195b7002a015c0548c6701d202b40498085026204242144093813a14e474b81431e9229aa042c07f013a0fd41e2838906be007c29c91c1010a53ac01181bb019e36a200fc09d015a007c004408580fe02f200fc09d2b6e00541fa8057015205241c4835f262a02b401183c5010214b4a93809f0a123e8c8b591c10b42172c0948aa1041a134c00f8da880af027403f838900460f141fa80a500ae414404292b900f653b2042c09d00fe0fd41c4805720a20d7c1e280850126028421384bd2866012a050c09d010a319c074838906be4bdc1fa805720a2008c9de82b0812702741fa838900ae41441af80231daa012c3408427012609740d293350bdd024e04e807f07ea0e2402b905106be111422180a52b6e006498a80ad00460f14351857f0566123c8b3820d18be094c1134085804645040484057813a0e241af93150046319c34c816f00ae109c29c80851daa06bc92380912272097c0e585f2810b17b42f481a50db6072a02bc09d02de0e241af93150046319c1e283f5238253ac02b803f8d7e00fa02bc09d0d32049cac98ed502ce17ba025c5ed0bd20a3c99a4045808a2922023c47908e62dea022c0bb148900fe03f80d8804b01fc9a880848047009401180c301d602741e280230cfa1804092860f0f4d00960118025008e0f149058c67196a030c1be80408047030c012804718ce32d4011803f021e0102011c04b008a008c6d44045813a01fc1e283f5091e0094030837d240a041c08f923080470274049804b01860094023816b18ce0f141fa8023084a0112011c07f013a123c0be866f1eb6037c06380a904b6579400a802306ce02840ca819305ea083c02b908a8143027400a836701420834092860100ae075a050c07f0d8a04cc2be80fd098a3dc2049c04b01860094023816b078a0cf453082eb02d20bbc17181bf0122011421280931006006c5504091813a0df49028f49248d012e04e802502d60f146d4804b06fa5294902924729d619547a48a6102c9012e03f809d1b520f1405880c3004a011c0b583f5008a109407c81bf01260244063804b15420834401404b837e024419f804b2bda06ac5788da281230c74190810518d90116012816b18ce0d7c97b80e914d501066d28cff201e1f5c3e780411052366a012c09d015a0092020c1bd1b4500960228025099a05ea012c09d18ce03a4022816b0a7204e4098867d038a04541c493152b6e01041af820d0032005497b8391004a17cc2f680912a821e8490a85a526a23d4a012d2f70a7203a40508aa100490456633811502e2073a08ac045027207140b585390cfa319c08a92d702fe0b8400d815f196905fe09c954125ae14e43d082fd041a05c6211900a822b05ac29c867d02f60f1408a842306c504561ad817e808b05ec0c0860102e214cc33e816b18ce060c1c493150082083455080450be62aa4aa092150f420c142824045a5ee0114050c115051e1e5405081ca808b1804550820d01d201120c1c1710302180433e816b0846319c299900b041a2a840e78aa90a0a368c9079541242a1e841824181813a05c4299867d078a014c21984230386495c22586cd0d7e402c33e8c67030217a42f9820d154216940e58287060a1e920c0c1cf02ff483c6d140eb81d602720b8c17102f7108c1af4171813a05ac1fa853900fe13220b7c3891db200220b5c16b02db14b4021416b98ce0f14023816b244e2f64074800900fe004c21091170a0e04bc39a92ef05f22a84047416b80fe3e7c02141698266042c30082ef0c6d059ea9d905282cb0ca40b2877f0ef21e14629416582ca1df43c18cac82cb313c3ba8c50803f007c5e24141978e2e945e78bcd17862f142718e98821b01fc159810d28661a8a093d1411e9104560d385d31dd1) (ReplayFast.packedGroup 6 0x14c04c833d0c06188400d8f0525de097412d828f02ea011c02b8423265d00ce392802309a2132c39b80cb016e065c0f190a504aa08240198a8b030d00ce3f680b6804714b400640018426000425f809109a21cc41e980230032014c04c833d0c424ef4a18801a80471cc429e4001897e024439883d30a5a027c00080b70c42078c071401b8e620f4c84e8133015e006c268817d0a02134c01180e1011d006e00a804300661cc41e9909d02661cdc3928035007e006c8818040807f4ef401f4035815e00d201fd343034a03ea019c03f0066478444b828101f5006e00a873102660f4c31d909d015e010c30191ab0e6e0104023804b016e372403a8f7d00363b4c43e8e3680973df45654047819a044a021c73107a6427409980af008605f4022c7311b51010e1e980150e6204cc84e804323561c9429e84d10846483c02390b715963d3415190bf21fa01140108040808f372404d8dc0808702bc07880358046058429e402382fa058404440158046003400c800902c2035c06180d92a4e02b402383bd0c06005404c862109a217cc125805d1fbe20749e0805f067a071c7be8acb1b2d0056006802301ae030c06c9527067a011c056809d02c200246558df90086005402e8fdf0096187c10480350be5012e011800d0012058406180d9015a549c06b809d067a011c6558df90086180c930805e80870cf465585010085011e00c83d3012e00a6afa8052804700341e98019015a00a429987310186048c8d387b3066e04449de918b00aa008c05d812e8053108c19e8009018600a407c8d2701d23932014c047018600f4056807b0e6e1c941e98047018600f4056838302c2002400c80a11a5e187431085eb0366012ca76832d2aa2010467f8081009e039480281190f9a00a4a07828c80970cf400480750a02012a01ec6a10c0615a401e90e280f70cf4392876900ea0e0c00c80470142187431085eb0a02030c0b080090097012c04080dd257210c4077808e808f171c03d800d00320e0c02380ad0b66181412e8261066e108c8d3876900ea36a203dc5c707a61a8434e86030b42167c871809f0c6e42cc3b381df00f602242cf83d30c06027c2e390b30d3a1d9c35085a10c6e438c0ef807b0156065c06583d302ba132c913820880f70f4c04f80190012058404b833d018605f4025cdf90087349c7268e810086396a01ed3df041100e6872814b025d004e0418da100260582017c3c72b6a1f6c7f481e527a21c1c2fb8c8f087e1f4c1a29371005e363429993331b5203546cb402f807a0d1409083e92261005e67f81e5002d00461e3810100221e4c905868302c2030c02e802f19fe00e47378e551cf2010e1f480ce80230f1c080804b02c2006405386dd0dca4c6479d869b04be096c5738463014a044c0088043037a39ba025c79f25dd010e0aa803180622c9c2718b28806313a42728c58805f124403d4017991e33fa009c16d19fe07940188085014600bc24e8043191e01f40098017209a039c08b80df0d060c9a00bc013191e10fc24e802f0146015c00b80c100961354a76873101bd039e00483972a4e040c7f8404383ca010c64780df80fa3692021c49d005e021464e80c1209a50b4a2680e7022d00e6ada87d70f9e00e2018c1e50062010a01cd32315b2395a001c1e5191e00c4ada87d70f9e1f4c42984e1007211040018e6b1c0e39441c180051ccd02d65f9814d186d01d6212842302f9017e026805e80cf17ac05a807480370264310801a80cb0f1c04f852d025e037c03287c6809b019c02640fb80ce074207bc067039503c603381ce806700cc65a406580120192076c3b3039100de01b888481d71dc40ac40e987a603ea06ac60d01a9031e998839c803f007c06340e58a5a04a2024c04902a5037e00481b081bb00640d64081878e020202ac3c700a9036600c905081af00648e0407b803e1432025c01f00f5008e296801500763e8c011804a80a30e0c02840d3821603da067c039202e323c3e987d710a61f3c1b5409d81da027203fc07f0259031e03f813480a7014c04e409f813e027205ec07f01ba0272037c06f013901ee03f807a8017002c04e404980fe012205dc645013902ce904809c815f01fc0dd40ad826e0272054c5710139029603f80c681470b6c04e40a180fe03c204cc07f0b11025e03f84ce812701fc2af4091824a0272042d185013901cea52809c80c301fc283405f8c8e027202ed24701390166889809c80af402404e4051a52a0272025d1ad0139011e03f90c0808b051404e40418152027201fc05f013900ee02e809c806f100404e403580fe05ca019c059013900be0a3809c8047028c04e401f87fe027200cc3f501390056030809c8013027409f8cb50012056a008c045008e00bc5be4009802a369404e800900220df400f81e500ce0f141fa858501ca545c00c8b390c4e187c03980ff00a5006600f80090b0a545c03380e50022079404e80090b020df492394a5078a0fd459c86270c3e01cc02984f305ae10dc29c9009162e0aec89a8463239e026412f8b550dc623dc369827d1525004600f80830012155401185852a2e00440f29017217a00643eb4023802a369200fc09d002a00241c493150aee38a400f9295219e395a00fc0090aee005498a8e29036e079401a8555101639f200cc0371c3d005680787db1fd2)) (q (ReplayFast.packedGroup 6 0xc061800900da005a000c00d001200046cc400380123662000c00700020c6491287d310a6001400680131b4a4c342fc80031b3604f40288da6800700bc00940018002042c1e9800d0d06002c21380030922020400f8fa300dd000e0068001084e002c00192f70dd601ba001c001001a1a0c34080030dca042c00c83d3015e109c002800b00120e5c008800f14d60344a9f40118dca37e4535953f14c201c2007c427006204742728b2c8007001407080010216002c006868104be119c00c83d30d0602bc2138005019633fc0048397001e29ac36781e500060044722874d01e9003e000810b1b4d002e000800d084a01740398001001a1a04005868300120064065810b07a6003c04f8491017a01a430d861929ca51c4013806500ae09840df8024801f01740398001001a1a04005810b001e015c16b926500dd003e8f5914121ad002e21380018002001e0658cfe8003001c3b8800d0032000439e83d3002a040ca93801b001e02bc6558023005a007402e80010e7a006c3b8800d2a4e0f4c00c8103001e02bc65590d5000a0024065807700424cd4370802926661a6c1308163018a0134005402180ba0034081801900021cf41e9825b0db24ef40158041004250b403f82ff099a130421e90e500a500ae12d800d2a4e0064000873d07a605449a880b90c3e00aa014c0290dc100b600e805d00021cf400d8771001a549c1e980190206003c0578cab000a097c13286e50dc201dc014c0f7018d007600681032a4e006c0078019003a119c897803b2282010200ec00d000a000439e801b0ee2549c1e980190206003c0578cab0012032c039801d00ee168402f401daab6535c372400f8ee20034000873d07a602b4087800e80370034a9387710002298400d801d012202b4024849308c6017200ec00d0206006ca5e87712a4e0f4c00c80010e7a02bc0bb401b801a1dc4a9380010e7a0f4c31b863901620ef4aa892c92a9a05da00ac0070ee2003400480010e7a108c00a8061222e02047d58243006603e200ac0010e7a003421180e9000e00143b8800900320f4c00a80af003601dc014802d006615d400e81e510050076019800d0012000439e83d30c3e4b24029801d09b100ce000873d07a618dc31c83bd2592136a016c0010e7a176c145933526e900a6655802d0bce02fc0db8e1c80371dc41e9800d0032108c00a80af0002513c004873d00b2006c6558f3326324dd200dca6118be55ac02040158ee2003400480010e7a0f4c300809101a602c4056810f02ae05e401b80f90b524b2469786c9029d001e00381e5001a0024000873d07a6005429980c91c9602b405880a90036155402d8e1c802b003400480010e7a0f4c7268e81016215548748160800f001c00681e500021cf40048e4d01e637e41a285ff04360f4c91281e90fb61f4c716880d26e2080c3948583255a363431e90e5052a1c8c0959520800f003400480010e7a14cc0b080c9122a006c03b8c9d1c3a01ac71f400582c20032000c00d0186003400a8005000200a42969527222e01541218006802b0034000863903be0f4c0588015000a002406180290a5a33fc079801b02c224547254029801239140098d1e802b00140008015001a030c0048cff0052004c7224029801214b488b80551f56001e042812e800b00041e9800d006600a4006803302c2001429980ad002a001c00083d30bea0ef401a8213277a1b84a188575023218e40ef8009019609cc67f8da701163fbc72e4035877a00340198161000a02b427080070012146400083d30186108c1398cff006a079402e805708a6036ca39813b0232022c3e9885f1b4e0fa42784035800a0034299833d0066005421180350bba02d201ac0010c72077c0068009000a00cc0b083bd0a6602b4270801514ee001c19e83d30186108c1398cff00561b84a18811901161f5c3e780b503660554414874d1cb100ae12e828f005617b2019c007001a0014299833d09c200041e98423001e043c011c6e51e764ef405a400f803203ac655832d065602743b180570c02024407680b0800f003400285331b5100160008005000e521c2bb919926e9001e00080230196001c000800e804700240618cff001f03a46cc40058002008c00780090186058467f80e903ca0014725809101a605e4104400f82ba008c00083d30066022401a800f233218da007c4e1001e00d41ac835d01664a6c97b806318b6023201ac09526e900ce0ae84e1001e00040448033006a1a5c2c1827f28d21b5c7a24035801e0f4c01a8039200209fa01cc69f092a528201ac00f07a61ef43dc86e304b605e43b7941909a900ce065800f11424d5c13f86bd0dc6096c14590a88047000403c801b8012030c72380e91a41000e73d88051cb5000600680010e6e1cc400c800902060cf40228003002a01d402c80930082302c03088908007011400081610e62040c06180190e6e3c149778fa70ba202b412f825b193a176c01e822b01421884033801b09a600e423380a300060cc40fb8086800700240018e2e8037006439892ef0002030c08185d1007a3e9c05683d31e0a4ef419e80a104b605d439b8d2f0012135c37680cd087e005c08d40018e620f4c25f84d1004600046e480890032014c04c833d0c42006ca158f05233a2b2a000c001004612fc04884d10e6e1cc41e980330032) (ReplayFast.packedGroup 0 0xd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30075 : (runProg 6 (evenMask 217) (s30075,get4 s30075 0) p30075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6173 u10 10) u16 16) u74 74) u80 80)
  have u89 := (R (R (R (R Z6174 u10 10) u16 16) u74 74) u80 80)
  have u59 := (R (R (R (R Z6175 u10 10) u16 16) u74 74) u80 80)
  have u123 := (R (R (R (R Z6176 u10 10) u16 16) u74 74) u80 80)
  have u21 := (R (R (R (R (R Z7189 u10 10) u16 16) u74 74) u80 80) u85 85)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z4656,Z1138,Z1138⟩,⟨(R u101 Z2000 101),Z5587,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2729 101),(R (R Z7293 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3776,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1422 91),(R Z5038 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5789,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2897,(R (R Z7488 u16 16) u80 80),Z2897,Z2897⟩⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1550,(R Z5179 u56 56),Z1550,Z1550⟩,⟨Z2421,(R (R Z6903 u10 10) u74 74),Z2421,Z2421⟩,(R u121 Z3149 121)⟩,⟨⟨Z921,Z4412,Z921,Z921⟩,⟨Z1848,Z5388,Z1848,Z1848⟩,⟨Z2584,Z7146,Z2584,Z2584⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z4704,Z1193,Z1193⟩,⟨Z2054,(R Z5671 u36 36),Z2054,Z2054⟩,⟨Z2788,(R (R Z7403 u16 16) u80 80),Z2788,Z2788⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3818,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5086,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2322 101),(R Z5853 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2942 121),Z7730,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z691,Z4192,Z691,Z691⟩,⟨(R u91 Z1586 91),Z5251,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2441 44),(R (R Z6942 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3187⟩,⟨⟨(R u27 Z954 27),Z4484,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z5431,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2623,(R (R (R (R Z7197 u10 10) u16 16) u74 74) u80 80),Z2623,Z2623⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1329 u25 25),Z4925,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 Z2128 44),(R Z5734 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2805,(R (R Z7445 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1511,Z5115,Z1511,Z1511⟩,⟨Z2359,(R (R Z6758 u10 10) u74 74),Z2359,Z2359⟩,⟨(R u121 Z2976 121),Z7810,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4280,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5328,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u57 Z2490 57),Z7034,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3206⟩,⟨⟨Z1018,(R Z4540 u56 56),Z1018,Z1018⟩,⟨(R u101 Z1903 101),Z5463,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7243 u10 10) u74 74),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1387 91),Z4994,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z5770 u36 36) u56 56),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2847,(R (R Z7465 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨Z1534,Z5146,Z1534,Z1534⟩,⟨Z2382,Z6795,Z2382,Z2382⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u65 Z872 65),Z4336,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1760,Z5367,Z1760,Z1760⟩,⟨Z2563,(R (R Z7077 u16 16) u80 80),Z2563,Z2563⟩,Z3251⟩,⟨⟨(R u24 (R u21 Z1096 21) 24),(R Z4584 u36 36),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1962 37),Z5506,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2690,(R (R Z7266 u10 10) u74 74),Z2690,Z2690⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4662,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5595,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u101 Z2740 101),(R (R Z7301 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3787,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1426 91),Z5070,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),(R Z5812 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z2908 u88 88),Z7523,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z648,Z4148,Z648,Z648⟩,⟨(R u27 Z1554 27),Z5184,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,(R (R Z6909 u10 10) u74 74),Z2427,Z2427⟩,Z3160⟩,⟨⟨Z926,(R Z4432 u36 36),Z926,Z926⟩,⟨Z1856,(R Z5399 u56 56),Z1856,Z1856⟩,⟨Z2588,Z7164,Z2588,Z2588⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4714 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2058,Z5690,Z2058,Z2058⟩,⟨Z2793,(R (R Z7408 u16 16) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z352,Z3824,Z352,Z352⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5092 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2339,(R Z5870 u56 56),Z2339,Z2339⟩,⟨(R u57 Z2948 57),Z7757,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,Z4212,Z706,Z706⟩,⟨(R u91 Z1596 91),(R Z5270 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2449,Z6953,Z2449,Z2449⟩,Z3194⟩,⟨⟨(R u91 Z973 91),Z4502,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),(R Z5439 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2632,(R (R (R (R Z7201 u10 10) u16 16) u74 74) u80 80),Z2632,Z2632⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,Z4945,Z1348,Z1348⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z5747 u56 56),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R Z2829 u56 56),(R (R Z7450 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1515,Z5125,Z1515,Z1515⟩,⟨Z2366,(R (R Z6762 u10 10) u74 74),Z2366,Z2366⟩,⟨(R u121 Z2980 121),Z7834,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4296,Z768,Z768⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5340,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2519 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3210⟩,⟨⟨Z1031,Z4548,Z1031,Z1031⟩,⟨(R u101 Z1934 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2677,(R (R Z7247 u10 10) u74 74),Z2677,Z2677⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3691,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1394,Z5000,Z1394,Z1394⟩,⟨(R Z2222 u123 123),(R (R Z5775 u36 36) u56 56),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2854,(R (R Z7476 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4076,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1538,(R Z5155 u36 36),Z1538,Z1538⟩,⟨Z2401,Z6805,Z2401,Z2401⟩,(R u57 Z3106 57)⟩,⟨⟨Z896,Z4348,Z896,Z896⟩,⟨Z1765,Z5372,Z1765,Z1765⟩,⟨Z2568,(R (R Z7081 u16 16) u80 80),Z2568,Z2568⟩,(R Z3259 u123 123)⟩,⟨⟨(R u21 Z1101 21),Z4600,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1972 37),Z5525,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2694,(R (R Z7270 u10 10) u74 74),Z2694,Z2694⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1147 u88 88),Z4670,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2044 72),Z5607,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7305 u16 16) u80 80),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3795,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1430 91),Z5077,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2304 101),Z5840,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2916 57),Z7537,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,Z4160,Z666,Z666⟩,⟨(R u27 Z1565 27),Z5191,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R (R Z6916 u10 10) u74 74),Z2431,Z2431⟩,Z3174⟩,⟨⟨Z931,(R Z4456 u56 56),Z931,Z931⟩,⟨(R Z1865 u108 108),(R Z5404 u56 56),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2592,(R (R Z7178 u10 10) u74 74),Z2592,Z2592⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1203 24),Z4724,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u121 Z2093 121),Z5705,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2797,(R (R Z7435 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z392 72),Z3835,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1503,Z5099,Z1503,Z1503⟩,⟨Z2348,Z6730,Z2348,Z2348⟩,⟨(R u57 Z2952 57),Z7774,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4240 u56 56),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u24 Z1621 24),Z5293,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2469,Z7000,Z2469,Z2469⟩,Z3198⟩,⟨⟨Z985,(R Z4516 u36 36),Z985,Z985⟩,⟨(R u101 Z1894 101),Z5447,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2644 u123 123),(R (R Z7207 u10 10) u74 74),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4957,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2169 u74 74) u108 108),Z5751,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2834,(R (R Z7455 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z544 91),Z3881,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1519,(R Z5134 u56 56),Z1519,Z1519⟩,⟨Z2371,(R (R Z6783 u16 16) u80 80),Z2371,Z2371⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z773 u80 80),Z4308,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R Z5348 u56 56),Z1712,Z1712⟩,⟨(R u121 Z2532 121),(R (R Z7049 u10 10) u74 74),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3233 u59 59)⟩,⟨⟨(R Z1040 u88 88),(R Z4560 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1938 101),Z5474,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2681,(R (R Z7253 u10 10) u74 74),Z2681,Z2681⟩,Z3359⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3727,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u27 Z1398 27),(R Z5020 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2229 44),(R Z5780 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2858,(R (R Z7480 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4092,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1542,Z5171,Z1542,Z1542⟩,⟨Z2407,Z6869,Z2407,Z2407⟩,(R u57 Z3118 57)⟩,⟨⟨Z906,Z4360,Z906,Z906⟩,⟨Z1811,(R Z5377 u36 36),Z1811,Z1811⟩,⟨Z2574,Z7122,Z2574,Z2574⟩,Z3264⟩,⟨⟨(R u24 Z1106 24),Z4620,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1986 101),(R Z5544 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2698,(R (R Z7280 u10 10) u74 74),Z2698,Z2698⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4684,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u72 Z2050 72),Z5656,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨Z2781,Z7386,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R Z1470 u25 25),Z5082,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2313 101),(R Z5849 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2932 121),Z7560,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z4178,Z671,Z671⟩,⟨(R u27 Z1572 27),Z5201,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,(R (R Z6936 u16 16) u80 80),Z2435,Z2435⟩,Z3180⟩,⟨⟨Z935,Z4472,Z935,Z935⟩,⟨(R Z1869 u108 108),Z5415,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2606,(R (R (R (R Z7192 u10 10) u16 16) u74 74) u80 80),Z2606,Z2606⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4904,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u121 Z2106 121),(R Z5714 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2801,(R (R Z7441 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3858,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1507,Z5108,Z1507,Z1507⟩,⟨(R Z2354 u38 38),(R (R Z6753 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2956 57),Z7794,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4256,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1654 u88 88),(R Z5317 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7025,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3202⟩,⟨⟨(R u24 Z1002 24),Z4528,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1898 101),Z5457,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2651,(R (R Z7213 u10 10) u74 74),Z2651,Z2651⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4979,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u44 Z2179 44),(R Z5761 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2840,(R (R Z7459 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z554 91),Z3890,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1529,Z5140,Z1529,Z1529⟩,⟨Z2378,(R (R Z6789 u16 16) u80 80),Z2378,Z2378⟩,Z3093⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4324,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1752,Z5358,Z1752,Z1752⟩,⟨Z2554,(R (R Z7068 u16 16) u80 80),Z2554,Z2554⟩,Z3240⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4574 u36 36) u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1958,Z5491,Z1958,Z1958⟩,⟨Z2686,(R (R Z7259 u10 10) u74 74),Z2686,Z2686⟩,Z3376⟩⟩,⟨⟨⟨Z187,Z3754,Z187,Z187⟩,⟨(R u27 Z1402 27),Z5029,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2236 44),(R (R Z5785 u36 36) u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2890,(R (R Z7484 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z631,(R Z4108 u56 56),Z631,Z631⟩,⟨Z1546,Z5175,Z1546,Z1546⟩,⟨Z2415,Z6879,Z2415,Z2415⟩,(R u121 Z3138 121)⟩,⟨⟨Z914,Z4396,Z914,Z914⟩,⟨Z1815,(R Z5381 u36 36),Z1815,Z1815⟩,⟨Z2580,Z7132,Z2580,Z2580⟩,Z3270⟩,⟨⟨(R u24 Z1110 24),Z4640,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1996 101),Z5567,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7286 u10 10) u74 74),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,(R Z4658 u56 56),Z1139,Z1139⟩,⟨Z2011,Z5591,Z2011,Z2011⟩,⟨(R u101 Z2732 101),(R (R Z7296 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z3780,Z247,Z247⟩,⟨(R u91 Z1423 91),Z5039,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5793,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2899,Z7512,Z2899,Z2899⟩⟩,⟨⟨(R Z644 u5 5),Z4128,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1551,Z5180,Z1551,Z1551⟩,⟨Z2424,(R (R Z6906 u10 10) u74 74),Z2424,Z2424⟩,(R u121 Z3150 121)⟩,⟨⟨Z922,Z4416,Z922,Z922⟩,⟨Z1850,Z5390,Z1850,Z1850⟩,⟨Z2585,Z7159,Z2585,Z2585⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z4708,Z1194,Z1194⟩,⟨(R u72 Z2055 72),Z5680,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2790,(R (R Z7405 u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z331 72),Z3820,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5089,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2325,(R Z5857 u56 56),Z2325,Z2325⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7733,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4196,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u91 Z1590 91),Z5253,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,(R (R Z6943 u16 16) u80 80),Z2443,Z2443⟩,Z3188⟩,⟨⟨(R u91 Z964 91),Z4486,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z5432,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2626,(R (R (R (R Z7198 u10 10) u16 16) u74 74) u80 80),Z2626,Z2626⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4940,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2148,Z5735,Z2148,Z2148⟩,⟨Z2806,(R (R Z7447 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1512,Z5116,Z1512,Z1512⟩,⟨Z2361,(R (R Z6759 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u121 Z2977 121),Z7811,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z761,Z4286,Z761,Z761⟩,⟨Z1659,(R Z5336 u56 56),Z1659,Z1659⟩,⟨(R u57 Z2499 57),(R (R (R (R Z7038 u10 10) u16 16) u74 74) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3207⟩,⟨⟨Z1019,Z4542,Z1019,Z1019⟩,⟨(R u101 Z1904 101),(R Z5465 u36 36),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2674,(R (R Z7244 u10 10) u74 74),Z2674,Z2674⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1388 91),Z4995,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5771 u36 36),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2850,(R (R Z7467 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u44 Z574 44),Z4064,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1535,(R Z5151 u36 36),Z1535,Z1535⟩,⟨Z2388,Z6798,Z2388,Z2388⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4340,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1761,(R Z5369 u56 56),Z1761,Z1761⟩,⟨Z2564,(R (R Z7078 u16 16) u80 80),Z2564,Z2564⟩,Z3252⟩,⟨⟨(R u24 (R u21 Z1097 21) 24),(R Z4588 u36 36),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1969 37),Z5507,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2691,(R (R Z7267 u10 10) u74 74),Z2691,Z2691⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4664,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5596,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2748 u85 85),(R (R Z7302 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3789,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1427 91),Z5072,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2284 37),(R Z5813 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z2909 u88 88),Z7525,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z657,(R Z4152 u36 36),Z657,Z657⟩,⟨(R u27 Z1558 27),(R Z5187 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2428,(R (R Z6911 u10 10) u74 74),Z2428,Z2428⟩,Z3167⟩,⟨⟨Z927,Z4436,Z927,Z927⟩,⟨Z1857,Z5400,Z1857,Z1857⟩,⟨Z2589,Z7165,Z2589,Z2589⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4716 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5691,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2794,(R (R Z7409 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u72 Z380 72),Z3825,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1500,Z5095,Z1500,Z1500⟩,⟨Z2341,(R Z5871 u56 56),Z2341,Z2341⟩,⟨(R u57 Z2949 57),Z7758,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,(R Z4214 u36 36),Z707,Z707⟩,⟨(R u91 Z1597 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2452 44),Z6956,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3195⟩,⟨⟨(R u91 Z977 91),Z4504,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z5440,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2639,(R (R Z7204 u10 10) u74 74),Z2639,Z2639⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1351,(R Z4948 u56 56),Z1351,Z1351⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5748 u56 56),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2830 u56 56),(R (R Z7451 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1516,Z5127,Z1516,Z1516⟩,⟨Z2367,Z6774,Z2367,Z2367⟩,⟨(R u121 Z2981 121),Z7835,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,(R Z4299 u56 56),Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5341,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2523 121),(R (R Z7045 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3211⟩,⟨⟨(R Z1036 u88 88),Z4550,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1935 101),(R Z5470 u36 36),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2678,(R (R Z7249 u10 10) u74 74),Z2678,Z2678⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3692,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1395 27),(R Z5013 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2224 44),(R Z5776 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2855,(R (R Z7477 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4080,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1539,(R Z5156 u36 36),Z1539,Z1539⟩,⟨Z2403,Z6835,Z2403,Z2403⟩,(R u57 Z3111 57)⟩,⟨⟨Z898,(R Z4354 u56 56),Z898,Z898⟩,⟨(R Z1787 u36 36),(R Z5373 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2570,Z7084,Z2570,Z2570⟩,(R Z3260 u123 123)⟩,⟨⟨(R u21 Z1102 21),(R Z4608 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1973 37),Z5527,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2695,(R (R Z7271 u10 10) u74 74),Z2695,Z2695⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨(R u72 Z2046 72),(R Z5616 u36 36),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7306 u16 16) u80 80),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z289 72),Z3799,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1446,(R Z5078 u36 36),Z1446,Z1446⟩,⟨(R u101 Z2307 101),Z5844,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2923 57),Z7541,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z668,Z4164,Z668,Z668⟩,⟨(R u27 Z1566 27),Z5192,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R (R Z6917 u16 16) u80 80),Z2432,Z2432⟩,Z3175⟩,⟨⟨Z932,Z4460,Z932,Z932⟩,⟨(R Z1866 u108 108),(R Z5408 u56 56),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2593,(R (R Z7187 u10 10) u74 74),Z2593,Z2593⟩,Z3295⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u24 Z1206 24),Z4726,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u121 Z2096 121),(R Z5709 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2798,(R (R Z7438 u16 16) u80 80),Z2798,Z2798⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3839,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1504,Z5100,Z1504,Z1504⟩,⟨(R Z2350 u38 38),(R (R Z6733 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2953 57),Z7784,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4242,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z1629 u16 16),Z5295,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2475,Z7007,Z2475,Z2475⟩,Z3199⟩,⟨⟨Z989,Z4520,Z989,Z989⟩,⟨(R u101 Z1895 101),(R Z5450 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2646 u123 123),(R (R Z7209 u10 10) u74 74),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z4959,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2170,Z5752,Z2170,Z2170⟩,⟨Z2836,(R (R Z7456 u16 16) u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z546 91),Z3882,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1524,Z5136,Z1524,Z1524⟩,⟨Z2374,(R (R Z6784 u16 16) u80 80),Z2374,Z2374⟩,(R Z3074 u59 59)⟩,⟨⟨(R Z774 u80 80),Z4312,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5352,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2537,(R (R Z7051 u10 10) u74 74),Z2537,Z2537⟩,(R Z3234 u59 59)⟩,⟨⟨(R Z1041 u88 88),(R Z4564 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1939 101),Z5478,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2682,(R (R Z7254 u10 10) u74 74),Z2682,Z2682⟩,Z3372⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3743,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1399 27),Z5021,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2230 44),(R Z5782 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2886,(R (R Z7481 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,⟨Z1543,Z5172,Z1543,Z1543⟩,⟨Z2409,Z6870,Z2409,Z2409⟩,(R u121 Z3132 121)⟩,⟨⟨Z910,Z4368,Z910,Z910⟩,⟨Z1812,(R (R Z5378 u36 36) u56 56),Z1812,Z1812⟩,⟨Z2577,Z7128,Z2577,Z2577⟩,Z3265⟩,⟨⟨(R u24 Z1107 24),Z4624,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1987 101),(R (R Z5547 u36 36) u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2699,(R (R Z7281 u10 10) u74 74),Z2699,Z2699⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4688,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2051,Z5661,Z2051,Z2051⟩,⟨Z2783,(R (R Z7400 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3814,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1476,Z5083,Z1476,Z1476⟩,⟨(R u101 Z2316 101),Z5850,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2933 121),Z7719,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z679,Z4180,Z679,Z679⟩,⟨(R u91 Z1580 91),Z5235,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2436 44),(R (R Z6937 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3181⟩,⟨⟨Z936,(R Z4474 u36 36),Z936,Z936⟩,⟨(R Z1870 u108 108),Z5416,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2616 u59 59),(R (R (R (R Z7193 u10 10) u16 16) u74 74) u80 80),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4909,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u121 Z2109 121),(R Z5715 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2802,(R (R Z7442 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3859,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1508,(R Z5111 u56 56),Z1508,Z1508⟩,⟨(R Z2355 u38 38),(R (R Z6754 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2973 121),Z7803,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨(R Z1655 u80 80),Z5320,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),Z7026,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3203⟩,⟨⟨Z1005,Z4532,Z1005,Z1005⟩,⟨(R u101 Z1899 101),(R Z5460 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2656,(R (R Z7238 u10 10) u74 74),Z2656,Z2656⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1379 91),Z4983,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R Z5763 u36 36),Z2207,Z2207⟩,⟨Z2841,(R (R Z7460 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z557 91),Z3891,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1531,Z5141,Z1531,Z1531⟩,⟨Z2379,(R (R Z6790 u16 16) u80 80),Z2379,Z2379⟩,Z3096⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4328,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1753,(R Z5359 u56 56),Z1753,Z1753⟩,⟨Z2557,(R (R Z7071 u16 16) u80 80),Z2557,Z2557⟩,Z3245⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4576 u36 36) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R Z5503 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2687,(R (R Z7260 u10 10) u74 74),Z2687,Z2687⟩,Z3378⟩⟩,⟨⟨⟨Z191,Z3756,Z191,Z191⟩,⟨(R u27 Z1403 27),Z5033,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2239 44),(R Z5786 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2891,(R (R Z7485 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R Z639 u5 5),Z4112,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1547,Z5176,Z1547,Z1547⟩,⟨Z2416,Z6880,Z2416,Z2416⟩,(R u121 Z3142 121)⟩,⟨⟨Z916,Z4400,Z916,Z916⟩,⟨Z1817,Z5382,Z1817,Z1817⟩,⟨Z2581,Z7135,Z2581,Z2581⟩,Z3271⟩,⟨⟨(R u24 Z1111 24),Z4644,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1997 101),(R Z5568 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2712 37),(R (R Z7287 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1140,(R Z4659 u56 56),Z1140,Z1140⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5593,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u101 Z2734 101),(R (R Z7297 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3784,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1424 91),Z5065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,(R Z5798 u56 56),Z2276,Z2276⟩,⟨Z2902,Z7513,Z2902,Z2902⟩⟩,⟨⟨Z645,Z4140,Z645,Z645⟩,⟨Z1552,Z5181,Z1552,Z1552⟩,⟨Z2425,(R (R Z6907 u10 10) u74 74),Z2425,Z2425⟩,Z3155⟩,⟨⟨Z924,Z4424,Z924,Z924⟩,⟨Z1851,Z5397,Z1851,Z1851⟩,⟨Z2586,Z7160,Z2586,Z2586⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4710 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),Z5684,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2791,(R (R Z7406 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u72 Z334 72),Z3821,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1496 u89 89),Z5090,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2329,(R Z5863 u56 56),Z2329,Z2329⟩,⟨Z2946,Z7747,Z2946,Z2946⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4200,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u91 Z1591 91),Z5255,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2446 44),(R (R Z6944 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3192⟩,⟨⟨(R u91 Z967 91),Z4488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5433 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2627,(R (R (R (R Z7199 u10 10) u16 16) u74 74) u80 80),Z2627,Z2627⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1331 u10 10) u25 25),Z4943,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2160,Z5736,Z2160,Z2160⟩,⟨Z2824,(R (R Z7448 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3866,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1513,Z5120,Z1513,Z1513⟩,⟨Z2362,(R (R Z6760 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u121 Z2978 121),Z7813,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z764,Z4288,Z764,Z764⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5337,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2503 57),(R (R Z7039 u10 10) u74 74),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3208⟩,⟨⟨Z1029,Z4544,Z1029,Z1029⟩,⟨(R u101 Z1932 101),(R Z5466 u36 36),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2675,(R (R Z7245 u10 10) u74 74),Z2675,Z2675⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1390 91),Z4997,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z5773 u36 36),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2852,(R (R Z7474 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u44 Z585 44),Z4072,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1536,(R (R Z5153 u36 36) u56 56),Z1536,Z1536⟩,⟨Z2389,Z6800,Z2389,Z2389⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z883,Z4342,Z883,Z883⟩,⟨Z1762,Z5370,Z1762,Z1762⟩,⟨Z2565,(R (R Z7079 u16 16) u80 80),Z2565,Z2565⟩,Z3257⟩,⟨⟨(R u24 (R u21 Z1098 21) 24),Z4592,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1970 37),Z5508,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2692,(R (R Z7268 u10 10) u74 74),Z2692,Z2692⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4666,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5601,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2753,(R (R Z7303 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z284 72),Z3792,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1428 91),Z5073,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),Z5817,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z2910 u88 88),Z7529,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,⟨(R u27 Z1559 27),(R Z5188 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,(R (R Z6914 u10 10) u74 74),Z2429,Z2429⟩,Z3172⟩,⟨⟨Z929,Z4444,Z929,Z929⟩,⟨Z1860,Z5401,Z1860,Z1860⟩,⟨Z2590,(R (R (R (R Z7173 u10 10) u16 16) u74 74) u80 80),Z2590,Z2590⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),(R Z4720 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u57 Z2070 57),Z5695,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2795,(R (R Z7410 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z383 72),Z3830,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1501,Z5096,Z1501,Z1501⟩,⟨Z2342,Z5872,Z2342,Z2342⟩,⟨(R u57 Z2950 57),Z7759,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,(R Z4216 u36 36),Z717,Z717⟩,⟨(R u91 Z1598 91),(R Z5276 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2463,Z6982,Z2463,Z2463⟩,Z3196⟩,⟨⟨(R u91 Z979 91),Z4508,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),Z5441,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2641 u123 123),(R (R Z7205 u10 10) u74 74),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3308⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3637,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4949,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z5749 u56 56),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R Z2831 u56 56),(R (R Z7452 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1517,Z5131,Z1517,Z1517⟩,⟨Z2368,(R (R Z6779 u16 16) u80 80),Z2368,Z2368⟩,⟨(R u121 Z2982 121),Z7836,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4300 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5345,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2525 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3219⟩,⟨⟨(R Z1037 u88 88),Z4552,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1936 101),(R Z5471 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2679,(R (R Z7251 u10 10) u74 74),Z2679,Z2679⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3694,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1396 27),(R Z5014 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2226 44),(R Z5778 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2856,(R (R Z7478 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4084 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1540,Z5163,Z1540,Z1540⟩,⟨Z2404,Z6837,Z2404,Z2404⟩,(R u57 Z3112 57)⟩,⟨⟨Z901,(R Z4356 u56 56),Z901,Z901⟩,⟨(R Z1788 u36 36),(R Z5375 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2571,Z7085,Z2571,Z2571⟩,(R Z3262 u123 123)⟩,⟨⟨(R u21 Z1103 21),Z4612,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1974 37),Z5529,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2696,(R (R Z7278 u10 10) u74 74),Z2696,Z2696⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4676,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u72 Z2047 72),(R Z5634 u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7310,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z290,Z3810,Z290,Z290⟩,⟨Z1447,Z5079,Z1447,Z1447⟩,⟨(R u101 Z2310 101),(R Z5847 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7543,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z669,Z4168,Z669,Z669⟩,⟨(R u27 Z1570 27),Z5196,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,(R (R Z6932 u16 16) u80 80),Z2433,Z2433⟩,Z3178⟩,⟨⟨Z933,Z4464,Z933,Z933⟩,⟨Z1867,(R Z5412 u56 56),Z1867,Z1867⟩,⟨Z2594,(R (R (R (R Z7188 u10 10) u16 16) u74 74) u80 80),Z2594,Z2594⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1212 24),Z4728,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u121 Z2100 121),(R Z5710 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2799,(R (R Z7439 u16 16) u80 80),Z2799,Z2799⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3841,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1505,Z5103,Z1505,Z1505⟩,⟨(R Z2351 u38 38),(R (R (R (R Z6749 u10 10) u16 16) u74 74) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2954 57),Z7789,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4244,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1645,Z5315,Z1645,Z1645⟩,⟨(R Z2482 u108 108),Z7012,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3200⟩,⟨⟨(R u24 Z995 24),Z4524,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1896 101),Z5451,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2647,(R (R Z7211 u10 10) u74 74),Z2647,Z2647⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z4963,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u44 Z2172 44),(R (R Z5757 u36 36) u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2837,(R (R Z7457 u16 16) u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z548 91),Z3883,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1527,(R Z5138 u36 36),Z1527,Z1527⟩,⟨Z2376,(R (R Z6787 u16 16) u80 80),Z2376,Z2376⟩,Z3089⟩,⟨⟨(R Z775 u80 80),Z4316,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5353 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2541,Z7060,Z2541,Z2541⟩,(R Z3237 u59 59)⟩,⟨⟨(R u21 Z1044 21),(R Z4568 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1940 101),Z5488,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2684,(R (R Z7256 u10 10) u74 74),Z2684,Z2684⟩,Z3373⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3746,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1400 27),Z5022,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2233 44),(R (R Z5783 u36 36) u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2887,(R (R Z7482 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z624,Z4100,Z624,Z624⟩,⟨Z1544,Z5173,Z1544,Z1544⟩,⟨Z2411,Z6873,Z2411,Z2411⟩,(R u121 Z3136 121)⟩,⟨⟨Z911,Z4380,Z911,Z911⟩,⟨Z1813,(R Z5379 u36 36),Z1813,Z1813⟩,⟨Z2578,Z7129,Z2578,Z2578⟩,Z3267⟩,⟨⟨(R u24 Z1108 24),Z4628,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1988 101),(R Z5548 u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2700,(R (R Z7282 u10 10) u74 74),Z2700,Z2700⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1158 24),(R Z4696 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u72 Z2052 72),Z5662,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2784,(R (R Z7401 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3816,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1477,(R Z5084 u56 56),Z1477,Z1477⟩,⟨(R u101 Z2317 101),Z5851,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2939 121),Z7728,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4184,Z680,Z680⟩,⟨(R u91 Z1584 91),Z5240,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,(R (R Z6940 u16 16) u80 80),Z2437,Z2437⟩,Z3183⟩,⟨⟨(R u27 Z941 27),(R Z4476 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1878 37),Z5417,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2618 u59 59),(R (R (R (R Z7194 u10 10) u16 16) u74 74) u80 80),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z4910,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2112,(R Z5716 u36 36),Z2112,Z2112⟩,⟨Z2803,(R (R Z7443 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1509,Z5112,Z1509,Z1509⟩,⟨Z2356,(R (R Z6755 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u121 Z2974 121),Z7805,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4272,Z739,Z739⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5323 u56 56),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7029,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3204⟩,⟨⟨(R u24 Z1008 24),Z4536,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1901 101),Z5461,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2662,(R (R Z7240 u10 10) u74 74),Z2662,Z2662⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1380 91),Z4988,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,(R Z5765 u36 36),Z2211,Z2211⟩,⟨Z2843,(R (R Z7462 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u91 Z558 91),Z4050,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1532,(R Z5144 u56 56),Z1532,Z1532⟩,⟨Z2380,(R (R Z6791 u16 16) u80 80),Z2380,Z2380⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u65 Z859 65),(R Z4330 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1758,Z5360,Z1758,Z1758⟩,⟨Z2559,(R (R Z7072 u16 16) u80 80),Z2559,Z2559⟩,Z3246⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4578 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),(R Z5504 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2688,(R (R Z7262 u10 10) u74 74),Z2688,Z2688⟩,Z3380⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3763,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1404 27),Z5036,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2242 44),(R Z5787 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2893,(R (R Z7486 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z640 u5 5),Z4116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1548,Z5177,Z1548,Z1548⟩,⟨Z2418,(R (R Z6886 u16 16) u80 80),Z2418,Z2418⟩,(R u121 Z3143 121)⟩,⟨⟨Z918,Z4404,Z918,Z918⟩,⟨Z1845,Z5383,Z1845,Z1845⟩,⟨Z2582,Z7140,Z2582,Z2582⟩,Z3274⟩,⟨⟨Z1114,Z4648,Z1114,Z1114⟩,⟨(R u101 Z1998 101),(R Z5582 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2714 37),(R (R Z7289 u10 10) u74 74),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1141,(R Z4660 u56 56),Z1141,Z1141⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5594 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z7299 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3786,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1425 91),Z5066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),Z5799,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z2907 u88 88),Z7516,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z647,Z4144,Z647,Z647⟩,⟨Z1553,(R Z5183 u56 56),Z1553,Z1553⟩,⟨Z2426,(R (R Z6908 u10 10) u74 74),Z2426,Z2426⟩,Z3158⟩,⟨⟨Z925,Z4428,Z925,Z925⟩,⟨Z1854,Z5398,Z1854,Z1854⟩,⟨Z2587,Z7162,Z2587,Z2587⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4712 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u72 Z2057 72),Z5688,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2792,(R (R Z7407 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z335 72),Z3823,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5091,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2332,(R Z5869 u56 56),Z2332,Z2332⟩,⟨(R u57 Z2947 57),Z7755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4204,Z705,Z705⟩,⟨(R u91 Z1592 91),(R Z5269 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2447 44),(R (R Z6945 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3193⟩,⟨⟨(R u91 Z971 91),(R Z4500 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),Z5436,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2630,(R (R (R (R Z7200 u10 10) u16 16) u74 74) u80 80),Z2630,Z2630⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1344,Z4944,Z1344,Z1344⟩,⟨(R Z2164 u108 108),Z5737,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2827 u56 56),(R (R Z7449 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1514,(R Z5123 u56 56),Z1514,Z1514⟩,⟨Z2365,(R (R Z6761 u10 10) u74 74),Z2365,Z2365⟩,⟨(R u121 Z2979 121),Z7833,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z765,Z4292,Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5338,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2516 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3209⟩,⟨⟨Z1030,Z4546,Z1030,Z1030⟩,⟨(R u101 Z1933 101),(R Z5467 u36 36),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2676,(R (R Z7246 u10 10) u74 74),Z2676,Z2676⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4999,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z5774 u36 36),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2853,(R (R Z7475 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4074,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1537,(R Z5154 u36 36),Z1537,Z1537⟩,⟨Z2392,Z6804,Z2392,Z2392⟩,Z3105⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨Z1763,Z5371,Z1763,Z1763⟩,⟨Z2567,(R (R Z7080 u16 16) u80 80),Z2567,Z2567⟩,(R Z3258 u123 123)⟩,⟨⟨(R u24 (R u21 Z1099 21) 24),Z4596,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1971 37),Z5509,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2693,(R (R Z7269 u10 10) u74 74),Z2693,Z2693⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4668,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5606,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2771,(R (R Z7304 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z285 72),Z3794,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1429 91),Z5076,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2291 37),Z5820,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2911 u88 88),Z7531,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z665,Z4158,Z665,Z665⟩,⟨(R u27 Z1560 27),Z5190,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,(R (R Z6915 u10 10) u74 74),Z2430,Z2430⟩,Z3173⟩,⟨⟨Z930,Z4448,Z930,Z930⟩,⟨Z1863,Z5402,Z1863,Z1863⟩,⟨Z2591,(R (R Z7177 u10 10) u74 74),Z2591,Z2591⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1202 24),Z4722,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u57 Z2076 57),Z5699,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2796,(R (R Z7434 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z386 72),Z3833,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1502,(R Z5098 u56 56),Z1502,Z1502⟩,⟨Z2345,(R (R Z6716 u16 16) u80 80),Z2345,Z2345⟩,⟨(R u57 Z2951 57),Z7771,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4232,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨Z2464,Z6990,Z2464,Z2464⟩,Z3197⟩,⟨⟨(R u91 Z980 91),Z4512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1893 101),Z5443,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2642 u123 123),(R (R Z7206 u10 10) u74 74),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3309⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R Z1355 u89 89),(R Z4956 u36 36),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2168 u74 74),Z5750,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2833,(R (R Z7453 u16 16) u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z541 91),Z3880,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1518,Z5133,Z1518,Z1518⟩,⟨Z2369,(R (R Z6782 u16 16) u80 80),Z2369,Z2369⟩,⟨Z3052,Z7839,Z3052,Z3052⟩⟩,⟨⟨(R Z772 u80 80),Z4304,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5346,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2529 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3220⟩,⟨⟨(R Z1038 u88 88),(R Z4556 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1937 101),(R Z5472 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2680,(R (R Z7252 u10 10) u74 74),Z2680,Z2680⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3696,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1397 27),(R Z5018 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2227 44),(R (R Z5779 u36 36) u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2857,(R (R Z7479 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4088,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1541,Z5165,Z1541,Z1541⟩,⟨Z2406,Z6859,Z2406,Z2406⟩,(R u57 Z3117 57)⟩,⟨⟨Z904,Z4358,Z904,Z904⟩,⟨Z1799,(R Z5376 u36 36),Z1799,Z1799⟩,⟨Z2573,Z7087,Z2573,Z2573⟩,(R Z3263 u123 123)⟩,⟨⟨(R u21 Z1105 21),Z4616,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1985 101),(R Z5538 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2697,(R (R Z7279 u10 10) u74 74),Z2697,Z2697⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4680 u56 56),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2048,Z5636,Z2048,Z2048⟩,⟨Z2780,Z7312,Z2780,Z2780⟩⟩,⟨⟨Z298,Z3811,Z298,Z298⟩,⟨(R u21 Z1455 21),Z5081,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2311 101),(R Z5848 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2931 121),Z7554,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z670,(R Z4176 u56 56),Z670,Z670⟩,⟨(R u27 Z1571 27),(R Z5198 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R (R Z6935 u16 16) u80 80),Z2434,Z2434⟩,Z3179⟩,⟨⟨Z934,Z4468,Z934,Z934⟩,⟨(R Z1868 u108 108),(R Z5413 u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2600,(R (R (R (R Z7191 u10 10) u16 16) u74 74) u80 80),Z2600,Z2600⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z4732,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u121 Z2102 121),(R (R Z5713 u36 36) u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2800,(R (R Z7440 u16 16) u80 80),Z2800,Z2800⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3854,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1506,Z5104,Z1506,Z1506⟩,⟨(R Z2353 u38 38),(R (R Z6750 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2955 57),Z7792,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4252,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5316,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7024,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3201⟩,⟨⟨(R u24 Z1001 24),Z4526,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1897 101),Z5452,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2649,(R (R Z7212 u10 10) u74 74),Z2649,Z2649⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1364 27),Z4967,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2175 44),(R Z5760 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2839,(R (R Z7458 u16 16) u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z550 91),Z3886,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1528,Z5139,Z1528,Z1528⟩,⟨Z2377,(R (R Z6788 u16 16) u80 80),Z2377,Z2377⟩,Z3091⟩,⟨⟨Z830,Z4320,Z830,Z830⟩,⟨(R (R Z1735 u36 36) u38 38),Z5356,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2553,Z7066,Z2553,Z2553⟩,Z3239⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4572 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z5490 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2685,(R (R Z7257 u10 10) u74 74),Z2685,Z2685⟩,Z3375⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3750,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1401 27),Z5026,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2235 44),(R (R Z5784 u36 36) u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2888,(R (R Z7483 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,⟨Z1545,(R Z5174 u56 56),Z1545,Z1545⟩,⟨Z2414,Z6877,Z2414,Z2414⟩,(R u121 Z3137 121)⟩,⟨⟨Z913,(R Z4384 u36 36),Z913,Z913⟩,⟨Z1814,(R Z5380 u36 36),Z1814,Z1814⟩,⟨Z2579,Z7131,Z2579,Z2579⟩,Z3268⟩,⟨⟨(R u24 Z1109 24),(R Z4636 u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1995 101),(R Z5550 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2703 37),(R (R Z7283 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),Z4700,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u72 Z2053 72),(R Z5665 u36 36),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2786,(R (R Z7402 u16 16) u80 80),Z2786,Z2786⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3817,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1483,Z5085,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z5852,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2940 121),Z7729,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,Z4188,Z681,Z681⟩,⟨(R u91 Z1585 91),Z5244,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2440 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3186⟩,⟨⟨(R u27 Z945 27),Z4480,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z5427 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2621,(R (R (R (R Z7196 u10 10) u16 16) u74 74) u80 80),Z2621,Z2621⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨Z2117,(R Z5721 u56 56),Z2117,Z2117⟩,⟨Z2804,(R (R Z7444 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1510,Z5113,Z1510,Z1510⟩,⟨Z2358,(R (R Z6756 u10 10) u74 74),Z2358,Z2358⟩,⟨(R u121 Z2975 121),Z7807,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4276 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5324,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7030,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3205⟩,⟨⟨Z1013,(R Z4538 u56 56),Z1013,Z1013⟩,⟨(R u101 Z1902 101),Z5462,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7242 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1381 91),(R Z4992 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,(R Z5767 u36 36),Z2214,Z2214⟩,⟨Z2845,(R (R Z7464 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,⟨Z1533,Z5145,Z1533,Z1533⟩,⟨Z2381,(R (R Z6792 u16 16) u80 80),Z2381,Z2381⟩,(R Z3100 u123 123)⟩,⟨⟨(R u65 Z866 65),(R Z4332 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1759,Z5366,Z1759,Z1759⟩,⟨Z2560,(R (R Z7076 u16 16) u80 80),Z2560,Z2560⟩,Z3247⟩,⟨⟨Z1095,(R Z4580 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1961 37),(R Z5505 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2689,(R (R Z7263 u10 10) u74 74),Z2689,Z2689⟩,Z3382⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3775,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1421 91),Z5037,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5788 u36 36),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2896,(R (R Z7487 u16 16) u80 80),Z2896,Z2896⟩⟩,⟨⟨(R Z642 u5 5),Z4120,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1549,Z5178,Z1549,Z1549⟩,⟨Z2420,(R (R (R (R Z6902 u10 10) u16 16) u74 74) u80 80),Z2420,Z2420⟩,(R u121 Z3144 121)⟩,⟨⟨Z920,(R Z4408 u56 56),Z920,Z920⟩,⟨Z1847,(R Z5386 u56 56),Z1847,Z1847⟩,⟨Z2583,Z7142,Z2583,Z2583⟩,Z3276⟩,⟨⟨Z1115,Z4652,Z1115,Z1115⟩,⟨(R u101 Z1999 101),(R Z5583 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7290 u10 10) u74 74),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30075 ok30075)
