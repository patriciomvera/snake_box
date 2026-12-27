import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s32015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 900815593455075356) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 13289021510) (lf 1794243) (lf 1794243)) (lf 16846282987)) (node (node (lf 113811198828687) (lf 878307490923020316) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458762415) (lf 9298113863140357341214) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 557082) (lf 8120885333) (lf 8120885333)) (lf 16980549845)) (node (node (lf 10805780631) (lf 878307492533633076) (lf 10805780631) (lf 10805780631)) (node (lf 1368215) (lf 139649654702126) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 140752253354076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358887647)) (node (node (lf 6509830173) (lf 16644595832) (lf 6509830173) (lf 6509830173)) (node (lf 12953575583) (lf 1117015866312949856) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 8191147090228696973344) (lf 130307766132901) (lf 130307766132901)) (lf 3326235))) (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 7822257242551085383708) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 15973376110) (lf 6375989263) (lf 6375989263)) (lf 1135037413930598604)) (node (node (lf 945853788350218387) (lf 878297595452440606) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3288703017) (lf 125355600674856) (lf 3288703017) (lf 3288703017)) (node (lf 8255152219) (lf 127554087092256) (lf 8255152219) (lf 8255152219)) (lf 113643749955258445950943288)) (node (node (lf 1286173) (lf 12483387450) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 123157382692916) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 990869989521309710) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808577)) (node (node (lf 1008894837821505688) (lf 6641602569237720039448) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115288670369) (lf 9372081013107238862932) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777123) (lf 8707655926492527198244) (lf 131407277777123) (lf 131407277777123)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966160048162) (lf 8412670146501176623132) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430134419) (lf 122057803939920) (lf 14430134419) (lf 14430134419)) (lf 1076488969238724782)) (node (node (lf 99516339658901) (lf 954870334661230632) (lf 99516339658901) (lf 99516339658901)) (node (lf 417827) (lf 963880282963492908) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 11811815472) (lf 53332555767837) (lf 53332555767837)) (lf 16980598971)) (node (node (lf 1302559) (lf 116561655455828) (lf 1302559) (lf 1302559)) (node (lf 16778748082) (lf 8265096210403906191418) (lf 16778748082) (lf 16778748082)) (node (lf 70925010214945) (lf 8781442890692871716878) (lf 70925010214945) (lf 70925010214945)) (lf 141304224555201)) (node (node (lf 88255274414894044026257412) (lf 8265105198911463276568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221260487139394) (lf 138553766936676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500754985) (lf 8781695110963702595632) (lf 66527500754985) (lf 66527500754985)) (lf 3522881))) (node (node (node (lf 11342651525) (lf 954870333587488792) (lf 11342651525) (lf 11342651525)) (node (lf 11812577444) (lf 136349911810076) (lf 11812577444) (lf 11812577444)) (node (lf 120960574963860) (lf 9932324884) (lf 120960574963860) (lf 120960574963860)) (lf 1859763)) (node (node (lf 10671562903) (lf 1116999921515298860) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 136350985551916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053717661) (lf 120959567364166) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719085)) (node (node (lf 122606218043535) (lf 14362894422) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140509) (lf 123158187999296) (lf 8389140509) (lf 8389140509)) (node (lf 8634112179769926238370) (lf 999887084514967578) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211535)) (node (node (lf 125906229436549) (lf 6862945485923151052828) (lf 125906229436549) (lf 125906229436549)) (node (lf 15570903238) (lf 974874) (lf 15570903238) (lf 15570903238)) (node (lf 1117020816129425608) (lf 9445732885811436437596) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260747)))) (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 95667980976156) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925259) (lf 974928) (lf 1925259) (lf 1925259)) (lf 1639378441399517284)) (node (node (lf 927837191354310794) (lf 954870333855924252) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855780697969049742) (lf 94569274638376) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120885273) (lf 14898937882) (lf 8120885273) (lf 8120885273)) (lf 16443416757)) (node (node (lf 12416458905) (lf 12080734260) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 140752387571806) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824383)) (node (node (lf 87046201075363972919820312) (lf 17046683715) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325179) (lf 16913072252) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040484) (lf 990879885126303776) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 9150422815860589019164) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165199) (lf 17180917879) (lf 13893165199) (lf 13893165199)) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 878307491057238046) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 95669054717996) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087579) (lf 96768029491236) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888)) (node (node (lf 1946378261) (lf 1135009370007896122) (lf 1946378261) (lf 1946378261)) (node (lf 12416524441) (lf 9298185932829023305780) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 8117288046444081840142) (lf 70925010329681) (lf 70925010329681)) (lf 70926889394241)) (node (node (lf 1335331) (lf 7896017195049270280216) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 9150611998930776129622) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608413863) (lf 990888681219326000) (lf 128108608413863) (lf 128108608413863)) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 6241820755) (lf 87970459942926) (lf 6241820755) (lf 6241820755)) (lf 2023669)) (node (node (lf 117110136348821) (lf 1116985075893731368) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 129754184122416) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846250171)) (node (node (lf 34636831121423) (lf 136352864755832) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389140539) (lf 9298167921729048674362) (lf 8389140539) (lf 8389140539)) (node (lf 141302345474209) (lf 8781641049076476379150) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506747171569856)) (node (node (lf 125905424130211) (lf 9150611964845915668504) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311464) (lf 1071984262045827140) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3227973))) (node (node (node (lf 92369178378372) (lf 13087473688) (lf 92369178378372) (lf 92369178378372)) (node (lf 15839109284) (lf 9372062967922403770396) (lf 15839109284) (lf 15839109284)) (node (lf 1761367) (lf 9932668948) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 14429642899) (lf 878304193596047406) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 98967723868206) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 130855172161606) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153060609606975724)) (node (node (lf 999903581619609750) (lf 15033524320) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8388976669) (lf 9298185939426093072448) (lf 8388976669) (lf 8388976669)) (node (lf 64328745951333) (lf 990888681219162138) (lf 64328745951333) (lf 64328745951333)) (lf 3440913)) (node (node (lf 8412526037914533249156) (lf 92369446043676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876611) (lf 10738393120) (lf 876611) (lf 876611)) (lf 1117020815994978472) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 10920940896786848227366) (lf 7084360458003596869660) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436465223) (lf 14899634270) (lf 5436465223) (lf 5436465223)) (lf 1639378441399468076)) (node (node (lf 5436219407) (lf 1008913529384468508) (lf 5436219407) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 102265856147496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967193) (lf 17180917786) (lf 8120967193) (lf 8120967193)) (lf 974951)) (node (node (lf 50031738724379) (lf 1144021519816441908) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362543145) (lf 8265006135112823734324) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 130857722298476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099733975230)) (node (node (lf 106113677910169) (lf 1144050654123114616) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 9150548947436481200212) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 999887084515360800) (lf 1892455) (lf 1892455)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 9298023790048298139676) (lf 15637815465) (lf 15637815465)) (node (lf 1071978770998018190) (lf 12013142042) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 69826438291503)) (node (node (lf 83418980840614172431630340) (lf 1008913529518686238) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864788446912544936) (lf 98967589650476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 120957285662756) (lf 14832853203) (lf 14832853203)) (lf 2056315)) (node (node (lf 51129505521685) (lf 1008913531800387648) (lf 51129505521685) (lf 51129505521685)) (node (lf 516155) (lf 900825491073138746) (lf 516155) (lf 516155)) (node (lf 8657838173) (lf 6493992582353198022670) (lf 8657838173) (lf 8657838173)) (lf 141304359002361)) (node (node (lf 1017911383462019235) (lf 9371783742546483036184) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933327044768) (lf 125359358771296) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394310) (lf 8117459201921619902512) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 368677) (lf 9298167905236374257692) (lf 368677) (lf 368677)) (node (lf 6241820693) (lf 108861181181966) (lf 6241820693) (lf 6241820693)) (lf 2007219)) (node (node (lf 7822230218758660702340) (lf 878304193461829676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 8412724198492798189612) (lf 3557072917) (lf 3557072917)) (node (lf 123709890978005) (lf 655428) (lf 123709890978005) (lf 123709890978005)) (lf 8389615725)) (node (node (lf 52228882915343) (lf 1008922874092453972) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959791645) (lf 126456320278586) (lf 3959791645) (lf 3959791645)) (node (lf 140752589668512) (lf 792714901499101204) (lf 140752589668512) (lf 140752589668512)) (lf 3162371)) (node (node (lf 99517413531813) (lf 900806797361922076) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 9529876494) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659625) (lf 8781650087062056714310) (lf 128108608659625) (lf 128108608659625)) (lf 3211591))) (node (node (node (lf 109962438312070) (lf 878294296783290396) (lf 109962438312070) (lf 109962438312070)) (node (lf 7449485359) (lf 8264916051025648255006) (lf 7449485359) (lf 7449485359)) (node (lf 118211661586583) (lf 122055723565076) (lf 118211661586583) (lf 118211661586583)) (lf 8389566549)) (node (node (lf 7895918115861830975622) (lf 963877534318641198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 116559910174766) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 15570108496) (lf 69825498701911) (lf 69825498701911)) (lf 1153060609204256988)) (node (node (lf 1318945) (lf 1135030260728823904) (lf 1318945) (lf 1318945)) (node (lf 11658900736126092673052) (lf 139650862661696) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 64328745918533) (lf 120952453726234) (lf 64328745918533) (lf 64328745918533)) (lf 3227925)) (node (node (lf 6912548903) (lf 6862963500321660567580) (lf 6912548903) (lf 6912548903)) (node (lf 1679555) (lf 11811577904) (lf 1679555) (lf 1679555)) (lf 8255299691) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 98966515908636) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 15570231400) (lf 6375989319) (lf 6375989319)) (lf 139104127590605)) (node (node (lf 1812111379) (lf 1116999920441557020) (lf 1812111379) (lf 1812111379)) (node (lf 3288719405) (lf 116559507521576) (lf 3288719405) (lf 3288719405)) (node (lf 1549304248956256280) (lf 108862389141536) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2023655)) (node (node (lf 10404368998033204142098) (lf 954870335869190202) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639529) (lf 1026930678283665460) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 8117234003248553295886) (lf 1843297) (lf 1843297)) (lf 70927023841401)) (node (node (lf 123705863938201) (lf 7822122132363240767512) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 9150621005030519259220) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273252903) (lf 9445723845626832846880) (lf 57731273252903) (lf 57731273252903)) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3424627) (lf 4630683653) (lf 4630683653)) (node (lf 7181131821) (lf 13423050780) (lf 7181131821) (lf 7181131821)) (node (lf 14430150867) (lf 108863664209988) (lf 14430150867) (lf 14430150867)) (lf 13503584176538181550126)) (node (node (lf 99516071190675) (lf 878300894658461736) (lf 99516071190675) (lf 99516071190675)) (node (lf 105564995961000) (lf 9297996777246626889772) (lf 105564995961000) (lf 105564995961000)) (node (lf 1126021967399051474) (lf 130852890460196) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 8523833403)) (node (node (lf 10738704532) (lf 1116999922857476160) (lf 10738704532) (lf 10738704532)) (node (lf 8254873627) (lf 105565599039546) (lf 8254873627) (lf 8254873627)) (node (lf 70925010313249) (lf 8117360104038119899150) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537)) (node (node (lf 55528894308389) (lf 1117002668952191000) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 139653010145376) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 1071953475720052784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244349))) (node (node (node (lf 13355901063) (lf 702645114081869848) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 9150611967044938924060) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995510293) (lf 127552879132686) (lf 51132995510293) (lf 51132995510293)) (lf 2023603)) (node (node (lf 5838675991) (lf 1026927928967725100) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 125355869110316) (lf 134702322458773) (lf 134702322458773)) (node (lf 139103322218709) (lf 15838576708) (lf 139103322218709) (lf 139103322218709)) (lf 8389501021)) (node (node (lf 122606352326807) (lf 1117009265149542484) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362510365) (lf 8412670166292385923136) (lf 4362510365) (lf 4362510365)) (node (lf 15504023779) (lf 8117360107336654782484) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 125905424130181) (lf 8412426952121298173980) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 12013699092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1071978764487606352) (lf 136904835899593) (lf 136904835899593)) (lf 3342663))) (node (node (node (lf 3154239495) (lf 878300893853155356) (lf 3154239495) (lf 3154239495)) (node (lf 7449468943) (lf 9297996769550045495326) (lf 7449468943) (lf 7449468943)) (node (lf 1108003719927611542) (lf 140747421515796) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114405)) (node (node (lf 3825410069) (lf 1116999921649516590) (lf 3825410069) (lf 3825410069)) (node (lf 1466519) (lf 9150611976940543574062) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 122060555403356) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634616894)) (node (node (lf 4362346527) (lf 15302418532) (lf 4362346527) (lf 4362346527)) (node (lf 8523341871) (lf 1035945575461994582) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132963) (lf 792721499911225376) (lf 130307766132963) (lf 130307766132963)) (lf 3195163)) (node (node (lf 15503532199) (lf 8412490002516081475612) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 557107) (lf 1695939) (lf 1695939)) (lf 16040960235) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 7822203199355556839452) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 16577511494) (lf 1925315) (lf 1925315)) (lf 1941613)) (node (node (lf 783713206178758790) (lf 109961632899100) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221903) (lf 123155906297886) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167513) (lf 13288128538) (lf 5839167513) (lf 5839167513)) (lf 16980549813)) (node (node (lf 10805780629) (lf 963877534721294388) (lf 10805780629) (lf 10805780629)) (node (lf 2023591) (lf 7084387492795500675124) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 127558247841886) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887615)) (node (node (lf 4362346521) (lf 16912572540) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 15302459492) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644005) (lf 8560081971703559094304) (lf 134705812644005) (lf 134705812644005)) (lf 3408159))) (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 8264979100320919928860) (lf 11879653541) (lf 11879653541)) (node (lf 7449731087) (lf 16577839214) (lf 7449731087) (lf 7449731087)) (lf 1135037413930598572)) (node (node (lf 1220629) (lf 837756401438113822) (lf 1220629) (lf 1220629)) (node (lf 4362477613) (lf 126455112319016) (lf 4362477613) (lf 4362477613)) (node (lf 6241869851) (lf 129753110380576) (lf 6241869851) (lf 6241869851)) (lf 141303956283625)) (node (node (lf 18143888236565) (lf 13087752250) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 9298167918430513791028) (lf 12953526441) (lf 12953526441)) (node (lf 6510338129) (lf 6051252710184853962766) (lf 6510338129) (lf 6510338129)) (lf 70927023611969)) (node (node (lf 1008911880453079196) (lf 94568200896536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695665) (lf 123159664394326) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 1044925280483409956) (lf 128108608643271) (lf 128108608643271)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370924) (lf 116558702215196) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698569875) (lf 129754385449040) (lf 14698569875) (lf 14698569875)) (lf 1144045712696787118)) (node (node (lf 117108525703317) (lf 1008898684836642856) (lf 117108525703317) (lf 117108525703317)) (node (lf 417811) (lf 1026930677746794540) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 120958090969136) (lf 68725987057693) (lf 68725987057693)) (lf 17114816747)) (node (node (lf 18144022454287) (lf 123158725222496) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559541) (lf 116560715481146) (lf 4362559541) (lf 4362559541)) (node (lf 141302345490653) (lf 1044913185855406094) (lf 141302345490653) (lf 141302345490653)) (lf 141303956119745)) (node (node (lf 88255274414894044227608580) (lf 117657945423896) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1459212463387459588) (lf 139653278580836) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 8781713125362212110384) (lf 66527500738601) (lf 66527500738601)) (lf 3547567))) (node (node (node (lf 13490135173) (lf 963877532842246168) (lf 13490135173) (lf 13490135173)) (node (lf 129754184655012) (lf 138548935098396) (lf 129754184655012) (lf 129754184655012)) (node (lf 134154714497172) (lf 87970862596116) (lf 134154714497172) (lf 134154714497172)) (lf 1728691)) (node (node (lf 10268893319) (lf 1135001673426501676) (lf 10268893319) (lf 10268893319)) (node (lf 1098977826827436180) (lf 138550008840236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9298167940976811344076) (lf 122059079008326) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719069)) (node (node (lf 122608365592719) (lf 1117010364661170262) (lf 122608365592719) (lf 122608365592719)) (node (lf 3557138461) (lf 9298167925027583557696) (lf 3557138461) (lf 3557138461)) (node (lf 1876069) (lf 1062939679260966938) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 7822176177757792567324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 2023450) (lf 745551) (lf 745551)) (lf 1117020816129425576) (lf 3293515)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 57728185999397) (lf 9150368772665060474908) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634058124478226382986) (lf 2023504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1639370194860933164)) (node (node (lf 7600842271574514024582) (lf 963856091493089308) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 8412499016312405999656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967253) (lf 15570108442) (lf 8120967253) (lf 8120967253)) (lf 2023543)) (node (node (lf 828750302635278484) (lf 13087703092) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639465) (lf 9297996781644673400884) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 129757942218856) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943)) (node (node (lf 88521357631641) (lf 17047249022) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 17047289982) (lf 12819226783) (lf 12819226783)) (node (lf 1099005867797004452) (lf 1062937480237973536) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326241))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 9297996768450533867548) (lf 15637749925) (lf 15637749925)) (node (lf 16040845519) (lf 17181892736) (lf 16040845519) (lf 16040845519)) (lf 1135037413527748780)) (node (node (lf 83417800140907063963435012) (lf 109964250300446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 6862999537914772619308) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586587) (lf 11006410788) (lf 6107586587) (lf 6107586587)) (lf 1153058410315284664)) (node (node (lf 51129237069845) (lf 1144021520219095098) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 136351522422836) (lf 16711622825) (lf 16711622825)) (node (lf 53332689952801) (lf 8191075022739054264334) (lf 53332689952801) (lf 53332689952801)) (lf 70926620958785)) (node (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 1153027620231119024) (lf 9150621006130030886998) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526599) (lf 1062946276330995760) (lf 131407143526599) (lf 131407143526599)) (lf 3326251))) (node (node (node (lf 1171591) (lf 3219847) (lf 1171591) (lf 1171591)) (node (lf 3288703013) (lf 8412724189696705167388) (lf 3288703013) (lf 3288703013)) (node (lf 5704933445) (lf 90169483231246) (lf 5704933445) (lf 5704933445)) (lf 2056437)) (node (node (lf 6641530511650192507012) (lf 1135014319756378152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 8265105209906579554348) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 130853695766576) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846119099)) (node (node (lf 52229017165839) (lf 136352865214584) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959857197) (lf 8486529196882861523002) (lf 3959857197) (lf 3959857197)) (node (lf 140752589668572) (lf 9445723835731228196878) (lf 140752589668572) (lf 140752589668572)) (lf 1157564759124213952)) (node (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511682) (lf 139654620758136) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598295080) (lf 999907975236288582) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3260741))) (node (node (node (lf 109961364422788) (lf 1116999920173121560) (lf 109961364422788) (lf 109961364422788)) (node (lf 129754184655012) (lf 9372080982320913285148) (lf 129754184655012) (lf 129754184655012)) (node (lf 5839151175) (lf 108861583835156) (lf 5839151175) (lf 5839151175)) (lf 8121131093)) (node (node (lf 10671546503) (lf 878307492130979886) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 8264979110216524578862) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 140750776959046) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1153060609606975708)) (node (node (lf 999903581619609742) (lf 15033983072) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 11658630516849915559964) (lf 126456722931776) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 59930430971973) (lf 1044931877552914458) (lf 59930430971973) (lf 59930430971973)) (lf 3391763)) (node (node (lf 8412526040113556504708) (lf 9297915703657241051164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 16577200160) (lf 876635) (lf 876635)) (lf 1925227) (lf 3244369)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920940896786848227364) (lf 900818891990007836) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6376005711) (lf 16577708126) (lf 6376005711) (lf 6376005711)) (lf 139104127639781)) (node (node (lf 5436219425) (lf 10470121500) (lf 5436219425) (lf 5436219425)) (node (lf 1071961176664227982) (lf 9297996775047603634216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956272724) (lf 90170691190816) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 974935)) (node (node (lf 50029859659795) (lf 864793392365174842) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543129) (lf 8412580087702768582708) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 140753327095916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881518900173848766)) (node (node (lf 123705863954585) (lf 1144050657881211000) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362477601) (lf 123159530176596) (lf 4362477601) (lf 4362477601)) (node (lf 61029942616163) (lf 1044923081460154400) (lf 61029942616163) (lf 61029942616163)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 954873082634993692) (lf 15637881001) (lf 15637881001)) (node (lf 184724396580942) (lf 135804584968218) (lf 184724396580942) (lf 184724396580942)) (lf 13503584176538450182222)) (node (node (lf 83418980840616371454885892) (lf 13087522846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864788446912544936) (lf 9297969755648862617644) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 122056797306916) (lf 16846135515) (lf 16846135515)) (lf 8523849851)) (node (node (lf 6241394717) (lf 12886040640) (lf 6241394717) (lf 6241394717)) (node (lf 483355) (lf 7822284280641524072506) (lf 483355) (lf 483355)) (node (lf 6510321697) (lf 792711604306575374) (lf 6510321697) (lf 6510321697)) (lf 141304359002337)) (node (node (lf 1351717) (lf 9298023787849274884120) (lf 1351717) (lf 1351717)) (node (lf 1153027619828400288) (lf 126458870415456) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266394278) (lf 990888681219424304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 9371954881531346681884) (lf 7315234853) (lf 7315234853)) (node (lf 7852433477) (lf 9530114062) (lf 7852433477) (lf 7852433477)) (lf 2056439)) (node (node (lf 7822230220957683957892) (lf 878307491996762156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7852171301) (lf 123156845821996) (lf 7852171301) (lf 7852171301)) (node (lf 139103322218715) (lf 14764703812) (lf 139103322218715) (lf 139103322218715)) (lf 70926889558125)) (node (node (lf 52231030431759) (lf 1008922877850550356) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389091373) (lf 9298194943326812946490) (lf 8389091373) (lf 8389091373)) (node (lf 140752589652128) (lf 81369229377556) (lf 140752589652128) (lf 140752589652128)) (lf 3227907)) (node (node (lf 95119098552453) (lf 7822131141761518780444) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023060679) (lf 12013649934) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 9445732873716808532038) (lf 136904835915977) (lf 136904835915977)) (lf 3227975))) (node (node (node (lf 109962438312068) (lf 774704907143184412) (lf 109962438312068) (lf 109962438312068)) (node (lf 61026184060943) (lf 9371720695450234617886) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 127553281785876) (lf 122609976533143) (lf 122609976533143)) (lf 8389566517)) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 9298113871936450363438) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 15838576720) (lf 53332690001951) (lf 53332690001951)) (lf 2089087)) (node (node (lf 2214846493) (lf 1144037459983581280) (lf 2214846493) (lf 2214846493)) (node (lf 1564735) (lf 1035944475950366804) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 140746078945306) (lf 59930162274341) (lf 59930162274341)) (lf 3277077)) (node (node (lf 11342766243) (lf 7084324429206577840156) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 12013928496) (lf 1794253) (lf 1794253)) (lf 909419) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 9297969746852769595420) (lf 11879653543) (lf 11879653543)) (node (lf 7449731143) (lf 16577790056) (lf 7449731143) (lf 7449731143)) (lf 139104127590573)) (node (node (lf 82814444134824463330082835) (lf 1134992877333479452) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719401) (lf 9150539916047970631720) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 10738073632) (lf 1794139) (lf 1794139)) (lf 2023639)) (node (node (lf 10404369013426501156891) (lf 963877535123947578) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526453) (lf 13423247412) (lf 12953526453) (lf 12953526453)) (node (lf 6510338141) (lf 720654007852548110) (lf 6510338141) (lf 6510338141)) (lf 70927023841377)) (node (node (lf 123708011454621) (lf 8264843990133075312664) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 138552693194836) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365639) (lf 8781650066171335786528) (lf 61029808365639) (lf 61029808365639)) (lf 3424553))) (node (node (node (lf 4630814725) (lf 3473779) (lf 4630814725) (lf 4630814725)) (node (lf 7181033507) (lf 1135017067730141212) (lf 7181033507) (lf 7181033507)) (node (lf 14698586323) (lf 122057803939908) (lf 14698586323) (lf 14698586323)) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 878304193193394216) (lf 99516339626131) (lf 99516339626131)) (node (lf 105564995944616) (lf 8265006130714777223212) (lf 105564995944616) (lf 105564995944616)) (node (lf 1810525) (lf 140748495257636) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 14765260957) (lf 1135012668542779456) (lf 14765260957) (lf 14765260957)) (node (lf 12752216242) (lf 9298023806540972556346) (lf 12752216242) (lf 12752216242)) (node (lf 8657838161) (lf 8191147080333092323342) (lf 8657838161) (lf 8657838161)) (lf 141304358772929)) (node (node (lf 55528894341157) (lf 7896161310237346398232) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 9372063005305799114848) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8560280138883256778800) (lf 1908841) (lf 1908841)) (lf 3309885))) (node (node (node (lf 13356032135) (lf 711652313336627224) (lf 13356032135) (lf 13356032135)) (node (lf 7315267629) (lf 9298185919634883772444) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785941) (lf 129751902421006) (lf 121510330785941) (lf 121510330785941)) (lf 2056419)) (node (node (lf 2080563219) (lf 11543863340) (lf 2080563219) (lf 2080563219)) (node (lf 828761849185206420) (lf 9150611975841031946284) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709890928797) (lf 15972810820) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768237)) (node (node (lf 105014166282383) (lf 1117009268907638868) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389140533) (lf 116561118134336) (lf 8389140533) (lf 8389140533)) (node (lf 15369789603) (lf 990873288056635412) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 99517413499013) (lf 86871887822876) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 16577101844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 1153043558988234832) (lf 136904835899561) (lf 136904835899561)) (lf 3162443))) (node (node (node (lf 3154370575) (lf 837755301926486044) (lf 3154370575) (lf 3154370575)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553853078) (lf 10737680410) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114389)) (node (node (lf 3825475609) (lf 1135014320159031342) (lf 3825475609) (lf 3825475609)) (node (lf 1564839) (lf 126455514972206) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664186958) (lf 127558113624156) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358985967)) (node (node (lf 6509830175) (lf 1117018065000661092) (lf 6509830175) (lf 6509830175)) (node (lf 8523341855) (lf 14362935382) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425509) (lf 7305703374689027883040) (lf 128108474425509) (lf 128108474425509)) (lf 3244315)) (node (node (lf 11745419427) (lf 94568469331996) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 1466436) (lf 1794255) (lf 1794255)) (lf 15906726115) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 8264925057125391384604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 655411) (lf 1925339) (lf 1925339)) (lf 68726792478821)) (node (node (lf 927828394254614662) (lf 109964250284060) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131403384938639) (lf 138549069316126) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967255) (lf 655386) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 101715631349909) (lf 1008913530995081268) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023575) (lf 7822257255745224917044) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 129757271130206) (lf 123710025162911) (lf 123710025162911)) (lf 141304358756543)) (node (node (lf 53330676293657) (lf 16913031292) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 15436677222) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079461) (lf 8707655924293503942688) (lf 134706081079461) (lf 134706081079461)) (lf 3178785))) (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 8412553052910864777244) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972615) (lf 17180917811) (lf 14966972615) (lf 14966972615)) (lf 1067481769849749676)) (node (node (lf 29139004497941) (lf 878304192522305566) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477609) (lf 136350717116456) (lf 4362477609) (lf 4362477609)) (node (lf 6376087635) (lf 130852622024736) (lf 6376087635) (lf 6376087635)) (lf 141303956185273)) (node (node (lf 2214830107) (lf 1116994971498381370) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 9371954894725486215220) (lf 12953526425) (lf 12953526425)) (node (lf 8657838175) (lf 6493974567954688507918) (lf 8657838175) (lf 8657838175)) (lf 70926889590881)) (node (node (lf 1008911880453079192) (lf 95667712540696) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695649) (lf 9150593984532266614870) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 891809487940780080) (lf 131407277777095) (lf 131407277777095)) (lf 3244331))) (node (node (node (lf 4764852231) (lf 3473785) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965354530) (lf 9150539909450900865052) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8043744303020015894674) (lf 81373390077966) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144045712428351662)) (node (node (lf 99516071190661) (lf 1026927928699289640) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 13423181868) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 122057602613296) (lf 68725718556701) (lf 68725718556701)) (lf 17114816731)) (node (node (lf 52229017165851) (lf 1638539) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362559533) (lf 123157785346106) (lf 4362559533) (lf 4362559533)) (node (lf 123710025212065) (lf 8191246159524894654478) (lf 123710025212065) (lf 123710025212065)) (lf 1157564759124410592)) (node (node (lf 95119098552483) (lf 9150548914451132366872) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259480481796) (lf 9298276031209849946212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 120952453726276) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178821))) (node (node (node (lf 13490266245) (lf 1008889888743620632) (lf 13490266245) (lf 13490266245)) (node (lf 129754184655012) (lf 139648446742556) (lf 129754184655012) (lf 129754184655012)) (node (lf 1098999269653364884) (lf 90169885884436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9224480056518695862450)) (node (node (lf 14429659287) (lf 1144021519279570988) (lf 14429659287) (lf 14429659287)) (node (lf 466983) (lf 139649520484396) (lf 466983) (lf 466983)) (node (lf 8265136760400524181660) (lf 127556637229126) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224653533)) (node (node (lf 855771900802154638) (lf 1117010368419266646) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389042221) (lf 125357211287616) (lf 8389042221) (lf 8389042221)) (node (lf 59930430972003) (lf 96761587040282) (lf 59930430972003) (lf 59930430972003)) (lf 3293455)) (node (node (lf 8412526040113757855906) (lf 8264898035527627112476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876623) (lf 10737836064) (lf 876623) (lf 876623)) (lf 1049465172316979368) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 10920940892388331929636) (lf 9297942725255005323292) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15906611405) (lf 14765416540) (lf 15906611405) (lf 15906611405)) (lf 1639378441399517228)) (node (node (lf 3288604687) (lf 963877533110681628) (lf 3288604687) (lf 3288604687)) (node (lf 1071953480082833550) (lf 95668786282536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510256153) (lf 15838576666) (lf 6510256153) (lf 6510256153)) (lf 991351)) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 7822284277342989189172) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 130857453863016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106334)) (node (node (lf 106113677910173) (lf 1135043454868357240) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 8265105231896812109908) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260004) (lf 891800692518862880) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 8265006121918684200988) (lf 12416589993) (lf 12416589993)) (node (lf 14966972559) (lf 98415820800014) (lf 14966972559) (lf 14966972559)) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 954870333990141982) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 7084360466799689891884) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255135771) (lf 108862657576996) (lf 8255135771) (lf 8255135771)) (lf 1121531563521933496)) (node (node (lf 6241361947) (lf 954870336271843392) (lf 6241361947) (lf 6241361947)) (node (lf 16711622809) (lf 138550545711156) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 8560009904213916385294) (lf 70925010329633) (lf 70925010329633)) (lf 14167680482238421467232)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119008) (lf 136353804124246) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407143526567) (lf 1071953475719954480) (lf 131407143526567) (lf 131407143526567)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 401453) (lf 123155772080156) (lf 401453) (lf 401453)) (node (lf 6241820741) (lf 96766553096206) (lf 6241820741) (lf 6241820741)) (lf 2007267)) (node (node (lf 7822122132367603810436) (lf 878300894926897196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 140749300564016) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9372081034554964132026)) (node (node (lf 52228882915351) (lf 138551888470140) (lf 52228882915351) (lf 52228882915351)) (node (lf 3959857181) (lf 125356808634426) (lf 3959857181) (lf 3959857181)) (node (lf 123709958095008) (lf 8781650056275731136526) (lf 123709958095008) (lf 123709958095008)) (lf 1157564758855778496)) (node (node (lf 125905692565667) (lf 6346391615862070296604) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027664488512300269574) (lf 139654889193596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835916005) (lf 1071965570347958342) (lf 136904835916005) (lf 136904835916005)) (lf 3293509))) (node (node (node (lf 109962438164612) (lf 1135014318682636312) (lf 109962438164612) (lf 109962438164612)) (node (lf 1433647) (lf 92369580261406) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 9932767252) (lf 6376054855) (lf 6376054855)) (lf 8121131061)) (node (node (lf 14429708439) (lf 109964250431534) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 102266258800686) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 14764703824) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 1153060609606910172)) (node (node (lf 8191210140627843072142) (lf 1117015862219309152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658900736126495391788) (lf 136352327729216) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 59930430971941) (lf 5369266202) (lf 59930430971941) (lf 59930430971941)) (lf 3178773)) (node (node (lf 8412526040113757855876) (lf 6420241642551826022428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1486246157188972610) (lf 12013830180) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7449976939) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 7822230220953321111580) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 15570108467) (lf 7449747535) (lf 7449747535)) (lf 130307900350637)) (node (node (lf 149536802865166) (lf 13087506460) (lf 149536802865166) (lf 149536802865166)) (node (lf 1450033) (lf 105564391079976) (lf 1450033) (lf 1450033)) (node (lf 1549291054145634328) (lf 96767761055776) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2040055)) (node (node (lf 50031738707987) (lf 878307492936286266) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120705081) (lf 105565196386356) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 140753461313646) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 8657575985) (lf 9150593983432754987092) (lf 8657575985) (lf 8657575985)) (node (lf 61029942616135) (lf 1153009474127659040) (lf 61029942616135) (lf 61029942616135)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 1008916278163537948) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167571) (lf 98418102403120) (lf 5839167571) (lf 5839167571)) (lf 13503516619794991923246)) (node (node (lf 83418980840616371656237060) (lf 1135014319085289502) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318457409704) (lf 7084387488397454164012) (lf 97318457409704) (lf 97318457409704)) (node (lf 14967070931) (lf 127554355527716) (lf 14967070931) (lf 14967070931)) (lf 8389615723)) (node (node (lf 6241361941) (lf 13087801408) (lf 6241361941) (lf 6241361941)) (node (lf 1007675) (lf 7896071256936496496698) (lf 1007675) (lf 1007675)) (node (lf 70925010313297) (lf 7305703364793423233038) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002305)) (node (node (lf 29140078370853) (lf 963880281621315608) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 999895880608383024) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178813))) (node (node (node (lf 11208351879) (lf 3211649) (lf 11208351879) (lf 11208351879)) (node (lf 892973) (lf 8486529180390187106332) (lf 892973) (lf 892973)) (node (lf 5704818709) (lf 120955809267726) (lf 5704818709) (lf 5704818709)) (lf 2023651)) (node (node (lf 7822230220957885309060) (lf 954870334929666092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568007182266614972436) (lf 9298167914032467279916) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733455517) (lf 14898937924) (lf 121510733455517) (lf 121510733455517)) (lf 8658067565)) (node (node (lf 86441664369572614550798358) (lf 1026937276360065108) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389091357) (lf 136351925076026) (lf 8389091357) (lf 8389091357)) (node (lf 6913040483) (lf 792714902841458708) (lf 6913040483) (lf 6913040483)) (lf 3260675)) (node (node (lf 125905692598437) (lf 7895918118056491204636) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007083520135) (lf 9530433550) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 999920069864292432) (lf 136904835915945) (lf 136904835915945)) (lf 3260743))) (node (node (node (lf 1171595) (lf 878296495806578716) (lf 1171595) (lf 1171595)) (node (lf 4228243471) (lf 95668115193886) (lf 4228243471) (lf 4228243471)) (node (lf 1108007568553951430) (lf 129752305074196) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7852433461)) (node (node (lf 2214797335) (lf 11678081070) (lf 2214797335) (lf 2214797335)) (node (lf 1564851) (lf 123156980039726) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 15972810832) (lf 69825498701855) (lf 69825498701855)) (lf 70927023726687)) (node (node (lf 35736342749209) (lf 1144037463741677664) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 14228717652) (lf 8523358271) (lf 8523358271)) (node (lf 64328208785445) (lf 738678304382681120) (lf 64328208785445) (lf 64328208785445)) (lf 3424537)) (node (node (lf 11745435815) (lf 900814493943431196) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 11812134960) (lf 1925325) (lf 1925325)) (lf 876643) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 7084387479601361141788) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302181903) (lf 15839158380) (lf 5302181903) (lf 5302181903)) (lf 130307497500845)) (node (node (lf 10134659219) (lf 1144021518205829148) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 117659019165736) (lf 4362477615) (lf 4362477615)) (node (lf 6376104027) (lf 120957017227296) (lf 6376104027) (lf 6376104027)) (lf 2039929)) (node (node (lf 10404369013426366930962) (lf 1008908580441292858) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622761) (lf 116560312827956) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051153) (lf 792711602964217870) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345)) (node (node (lf 123708011454617) (lf 85772107743256) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 139652204838996) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 9445732852826087604256) (lf 61029808136231) (lf 61029808136231)) (lf 3457321))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 7181131811) (lf 7896161312436369653788) (lf 7181131811) (lf 7181131811)) (node (lf 14295916691) (lf 135805524607044) (lf 14295916691) (lf 14295916691)) (lf 1144045712696983758)) (node (node (lf 117110136283283) (lf 878307491728326696) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 105564659515436) (lf 434227) (lf 434227)) (node (lf 68725718605853) (lf 11811717168) (lf 68725718605853) (lf 68725718605853)) (lf 16980599019)) (node (node (lf 14765236372) (lf 1135014321366990912) (lf 14765236372) (lf 14765236372)) (node (lf 137451705688242) (lf 1008916280176803898) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510223393) (lf 8560081961807954444302) (lf 6510223393) (lf 6510223393)) (lf 141304224751841)) (node (node (lf 88253503491431971867082756) (lf 8265096191712208519192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 126459138850916) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 8781641067768174051376) (lf 66527500755045) (lf 66527500755045)) (lf 3350935))) (node (node (node (lf 11342651527) (lf 878297595049787416) (lf 11342651527) (lf 11342651527)) (node (lf 7315234853) (lf 9371972895929856196636) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206549) (lf 130851414065166) (lf 134705007206549) (lf 134705007206549)) (lf 2056403)) (node (node (lf 5838659603) (lf 13087637548) (lf 5838659603) (lf 5838659603)) (node (lf 1098979476296319140) (lf 9298185928430976794668) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218701) (lf 17180917828) (lf 139103322218701) (lf 139103322218701)) (lf 141304224768221)) (node (node (lf 122606352326799) (lf 1135023663659057236) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362444829) (lf 9298113881832055013440) (lf 4362444829) (lf 4362444829)) (node (lf 15772475619) (lf 792721498568917018) (lf 15772475619) (lf 15772475619)) (lf 3383707)) (node (node (lf 125906229502117) (lf 9150296715071022415900) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 417818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474212521) (lf 1071984262045827152) (lf 128108474212521) (lf 128108474212521)) (lf 3195211))) (node (node (node (lf 9961593105864873598982) (lf 878304192388087836) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403519221927) (lf 1035937876062027806) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 11006148634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114357)) (node (node (lf 10330428900450345598996) (lf 837768496066019380) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564823) (lf 136351119769646) (lf 1564823) (lf 1564823)) (node (lf 105784551419033653416149022) (lf 129757136912476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358985951)) (node (node (lf 53330676293663) (lf 15436636262) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 1117010368754810966) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 792721500716531744) (lf 130307497681061) (lf 130307497681061)) (lf 3277083)) (node (node (lf 15503515811) (lf 9297933718055750565916) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 974916) (lf 1925327) (lf 1925327)) (lf 16846266603) (lf 3244381))))) (node (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8486285986010308657180) (lf 1384489) (lf 1384489)) (node (lf 1794187) (lf 1466448) (lf 1794187) (lf 1794187)) (lf 68726792429613)) (node (node (lf 927837190347636870) (lf 954848892238331932) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458745999) (lf 9372080983420424912926) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272537) (lf 14764703770) (lf 6510272537) (lf 6510272537)) (lf 16443547829)) (node (node (lf 12416393365) (lf 1026927929504596020) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361316282518) (lf 8264979113515059462196) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 130856782774366) (lf 140202833862815) (lf 140202833862815)) (lf 140204578824415)) (node (node (lf 6510092321) (lf 17046790270) (lf 6510092321) (lf 6510092321)) (node (lf 12819325087) (lf 16644636792) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 8781442900588476366880) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211553))) (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 102265050841116) (lf 12416524453) (lf 12416524453)) (node (lf 16040714439) (lf 17181335680) (lf 16040714439) (lf 16040714439)) (lf 1135037413930401964)) (node (node (lf 46732801155093) (lf 864777999202385950) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 139649252048936) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255168603) (lf 140748226822176) (lf 8255168603) (lf 8255168603)) (lf 1153058410315284712)) (node (node (lf 51129505521691) (lf 1116999922454822970) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 125356405981236) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 720654011073822734) (lf 6510338081) (lf 6510338081)) (lf 70926889590849)) (node (node (lf 1008911880453062808) (lf 7084360455804573614104) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197630113) (lf 125358687682646) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777063) (lf 96762392510512) (lf 131407277777063) (lf 131407277777063)) (lf 3260715))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 1342130966965370914) (lf 8265105201110486532124) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1744981) (lf 9529671694) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586)) (node (node (lf 117110136316053) (lf 13087604776) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 1117002670294368300) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 127555160834096) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816699)) (node (node (lf 52229017165847) (lf 1638595) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362559517) (lf 9150593969139103825978) (lf 4362559517) (lf 4362559517)) (node (lf 141302345490593) (lf 1044913185855504398) (lf 141302345490593) (lf 141302345490593)) (lf 1157564759124410560)) (node (node (lf 99517145063587) (lf 9150593950447406153752) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 136354877866086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621353597059760168) (lf 129749620490308) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195205))) (node (node (node (lf 13490266265) (lf 1008913529116033048) (lf 13490266265) (lf 13490266265)) (node (lf 15839133869) (lf 9298275991627431346204) (lf 15839133869) (lf 15839133869)) (node (lf 134155184283796) (lf 96766955749396) (lf 134155184283796) (lf 134155184283796)) (lf 2007157)) (node (node (lf 10671546515) (lf 837765197531136046) (lf 10671546515) (lf 10671546515)) (node (lf 516135) (lf 8264952088618760306734) (lf 516135) (lf 516135)) (node (lf 9298167940976811344028) (lf 129755660517446) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139104664527069)) (node (node (lf 999887088878010510) (lf 1135024766928781398) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8389042205) (lf 9150611986836148224064) (lf 8389042205) (lf 8389042205)) (node (lf 59930162520133) (lf 96762392346650) (lf 59930162520133) (lf 59930162520133)) (lf 3326223)) (node (node (lf 8412490009117514285188) (lf 8412471988117571960860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745539) (lf 12013797408) (lf 745539) (lf 745539)) (lf 1117020816129196200) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 10920940896786378440740) (lf 6862999529118679597084) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695823) (lf 16577691740) (lf 1695823) (lf 1695823)) (lf 13429788191944845590572)) (node (node (lf 5436088335) (lf 1008892087766876188) (lf 5436088335) (lf 5436088335)) (node (lf 1071961176731410574) (lf 8412553059507934543912) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120868889) (lf 15972810778) (lf 8120868889) (lf 8120868889)) (lf 1040503)) (node (node (lf 50029859676187) (lf 1135014320561684532) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639541) (lf 7896071253637961613364) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 140753058660456) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099734106302)) (node (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 117661971955796) (lf 17114325151) (lf 17114325151)) (node (lf 1099008067021611172) (lf 990879885126402080) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 105563585773596) (lf 128105521225897) (lf 128105521225897)) (node (lf 16040714383) (lf 990890334245060628) (lf 16040714383) (lf 16040714383)) (lf 69826438324327)) (node (node (lf 83418980840616371656237074) (lf 1008893187278503966) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106114751766697) (lf 8264952087519248678956) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967087323) (lf 11006509092) (lf 14967087323) (lf 14967087323)) (lf 1153058410315186360)) (node (node (lf 2214830101) (lf 1008911878976176192) (lf 2214830101) (lf 2214830101)) (node (lf 9150449853405299277976) (lf 139650057355316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321745) (lf 8707583856803861233678) (lf 6510321745) (lf 6510321745)) (lf 14167680481138641207360)) (node (node (lf 15235063971) (lf 9150422813661565763608) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231053472) (lf 139652339056726) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407143297191) (lf 891809488611885104) (lf 131407143297191) (lf 131407143297191)) (lf 3473717))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 7315267629) (lf 9150593952646429409308) (lf 7315267629) (lf 7315267629)) (node (lf 7852499029) (lf 9530015758) (lf 7852499029) (lf 7852499029)) (lf 2007251)) (node (node (lf 7822230220957885309074) (lf 837764098019508268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639461) (lf 9371909854331165917228) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441811996) (lf 13288128580) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2072701)) (node (node (lf 34636696870927) (lf 963886881576763476) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389091381) (lf 9150611983537613340730) (lf 8389091381) (lf 8389091381)) (node (lf 1153045214564941984) (lf 8781695092272004923406) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157563659344150720)) (node (node (lf 125906229436579) (lf 6862900449926877265948) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 2023475) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659657) (lf 1153030364848586822) (lf 128108608659657) (lf 128108608659657)) (lf 3162439))) (node (node (node (lf 900812294652477572) (lf 756690508633669660) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 3288719375) (lf 7895981169550786134046) (lf 3288719375) (lf 3288719375)) (node (lf 122609976631495) (lf 120956211920916) (lf 122609976631495) (lf 122609976631495)) (lf 8389566565)) (node (node (lf 14429642887) (lf 954870335063883822) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 105564793733166) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 14898937936) (lf 1826911) (lf 1826911)) (lf 1139548161054703836)) (node (node (lf 999903581552427150) (lf 1117015865977405536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11658900736126495326236) (lf 138551351017536) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 57731139018789) (lf 120952453627930) (lf 57731139018789) (lf 57731139018789)) (lf 3195157)) (node (node (lf 3154452519) (lf 6641602571436743295004) (lf 3154452519) (lf 3154452519)) (node (lf 1695949) (lf 16577232932) (lf 1695949) (lf 1695949)) (lf 893035) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 8264952078723155656732) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 15570722920) (lf 5436465167) (lf 5436465167)) (lf 139104127639725)) (node (node (lf 149538950479904) (lf 1116978478823964700) (lf 149538950479904) (lf 149538950479904)) (node (lf 26941189365801) (lf 13423149096) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248956272664) (lf 10737975328) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2089207)) (node (node (lf 10404224882845128286226) (lf 109963646165050) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825541145) (lf 9298023803242437673012) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 666610811921399822) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2105473)) (node (node (lf 106113677893785) (lf 6862891440528599253016) (lf 106113677893785) (lf 106113677893785)) (node (lf 8657575969) (lf 125358553464916) (lf 8657575969) (lf 8657575969)) (node (lf 61029942616103) (lf 8191345248612301635616) (lf 61029942616103) (lf 61029942616103)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 3959808045) (lf 1026930676673052700) (lf 3959808045) (lf 3959808045)) (node (lf 5839151123) (lf 98418102501424) (lf 5839151123) (lf 5839151123)) (lf 13503584176538449985582)) (node (node (lf 86321931657363) (lf 878296496611885096) (lf 86321931657363) (lf 86321931657363)) (node (lf 105564995961004) (lf 102266124582956) (lf 105564995961004) (lf 105564995961004)) (node (lf 16846151899) (lf 129753378816036) (lf 16846151899) (lf 16846151899)) (lf 8389615707)) (node (node (lf 121506840682645) (lf 1116998270033264704) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341787) (lf 8265006138411358617658) (lf 4228341787) (lf 4228341787)) (node (lf 53332555735073) (lf 792711605111881742) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969569)) (node (node (lf 55528357437477) (lf 1008916277895102488) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 138553498501216) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1044931877553176624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195197))) (node (node (node (lf 13355835527) (lf 3309953) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 125354795368476) (lf 3288703013) (lf 3288703013)) (node (lf 7852433429) (lf 122055320911886) (lf 7852433429) (lf 7852433429)) (lf 2023635)) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 9371954890327439704108) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766813) (lf 15570108484) (lf 139103053766813) (lf 139103053766813)) (lf 8658067549)) (node (node (lf 88521357582479) (lf 14228676692) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510381) (lf 138550948364346) (lf 4362510381) (lf 4362510381)) (node (lf 7181475939) (lf 792714903646765076) (lf 7181475939) (lf 7181475939)) (lf 3293443)) (node (node (lf 125906229469349) (lf 8264852999531353325596) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 16577052686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 1153042459476590672) (lf 128108608430249) (lf 128108608430249)) (lf 3293511))) (node (node (node (lf 1171471) (lf 810733704162213916) (lf 1171471) (lf 1171471)) (node (lf 7449600047) (lf 98966650126366) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951382) (lf 130851816718356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980582645)) (node (node (lf 2214797333) (lf 13087653934) (lf 2214797333) (lf 2214797333)) (node (lf 1466535) (lf 9298167915131978907694) (lf 1466535) (lf 1466535)) (node (lf 69825364451415) (lf 17180917840) (lf 69825364451415) (lf 69825364451415)) (lf 115457138711704186634747966)) (node (node (lf 53328528793625) (lf 15301959780) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 1008923977697722454) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 8707601881097975398432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395)) (node (node (lf 11342766215) (lf 8264916049926136627228) (lf 11342766215) (lf 11342766215)) (node (lf 1679499) (lf 16577331248) (lf 1679499) (lf 1679499)) (lf 1007723) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 900822190524940316) (lf 15637749927) (lf 15637749927)) (node (lf 7449862223) (lf 16577822828) (lf 7449862223) (lf 7449862223)) (lf 139104127393965)) (node (node (lf 14161191059) (lf 783713205909569566) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869907) (lf 122056528871456) (lf 6241869907) (lf 6241869907)) (lf 8658034793)) (node (node (lf 10404369013426501148690) (lf 1008913531397734458) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416622745) (lf 9371900851529957670964) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 78070694494222) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609)) (node (node (lf 864779649745649816) (lf 92369177608216) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744801) (lf 9298276022413756923988) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798886) (lf 9445804910420125663264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522857))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 1342104577880981538) (lf 8265096193911231774748) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14698602707) (lf 108863664291910) (lf 14698602707) (lf 14698602707)) (lf 1144045712696983726)) (node (node (lf 86321931657349) (lf 954855489308098600) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 9298023798844391161900) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 108863462883376) (lf 68725987057749) (lf 68725987057749)) (lf 16980599003)) (node (node (lf 120957017759892) (lf 1144019867797536832) (lf 120957017759892) (lf 120957017759892)) (node (lf 137451705688242) (lf 1117002671233892410) (lf 137451705688242) (lf 137451705688242)) (node (lf 8657838113) (lf 8707655914397899292686) (lf 8657838113) (lf 8657838113)) (lf 141304224751809)) (node (node (lf 88255274378863047984037892) (lf 9150539907251877609496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 136354743648356) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 8781650074967428808752) (lf 57731273498665) (lf 57731273498665)) (lf 3440961))) (node (node (node (lf 13490135175) (lf 864774700667502616) (lf 13490135175) (lf 13490135175)) (node (lf 130304007577765) (lf 126454307012636) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 140747018862606) (lf 134155184283858) (lf 134155184283858)) (lf 1859795)) (node (node (lf 10268893331) (lf 1116987274916986924) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319124) (lf 126455380754476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218653) (lf 13288210502) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180253)) (node (node (lf 122608365609119) (lf 1008923977362178134) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140525) (lf 9298122889031309770816) (lf 8389140525) (lf 8389140525)) (node (lf 15504007331) (lf 87965493887002) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 125905692565637) (lf 9371657643955939688476) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 1466394) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 1153052355081388112) (lf 136904835670185) (lf 136904835670185)) (lf 3244363))) (node (node (node (lf 113811198697607) (lf 864776899690758172) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015240155279) (lf 13423067166) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510272597) (lf 11811553306) (lf 6510272597) (lf 6510272597)) (lf 16980549861)) (node (node (lf 10268893333) (lf 878304193998700596) (lf 10268893333) (lf 10268893333)) (node (lf 2023615) (lf 138550143057966) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 130856648556636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358985919)) (node (node (lf 2214830105) (lf 16644137080) (lf 2214830105) (lf 2214830105)) (node (lf 12953575599) (lf 15034024032) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 8117360113933724549152) (lf 134706081112293) (lf 134706081112293)) (lf 3293467)) (node (node (lf 11745419399) (lf 6862972507520915324956) (lf 11745419399) (lf 11745419399)) (node (lf 1695883) (lf 2023492) (lf 1695883) (lf 1695883)) (lf 16040943843) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p32015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33bc20d8411052a103c67a87011e053c1e29984c89d3b038474e4f058ff61fa240ec81d10961fa2781c74b0e8a0c9c1d48163050e144c20286428edf212c3b74f0185fa0ea277fc1f5051522be34d88ae9dfb1d2c3a2832707511dc641e87709df71ddc77cc8490f893bde0258e2a9d3712bc74d478b8f7a1e2a42dc69b10b53bce30085ff0cc93bc60ae8eb2811301d40444eef9dde3bcc66f84171de23142779cef319bd3bd675783070d4a1d3a779c41319c53bc6207815d1d813bbe66f8eed812632626e6c1e905ae0c1a6e5cdd11b9a107c6e54dd1882a104c6e84eeb84ce2af2774c09901553ace2a38eb29dcf1c2c2894ee5807e042411380729dc71c043214ee18cee1bba76fc6c106793b761df86648f6f212c3db4edb864a0ea276cc32307553b5e712881a9dab041c1834ed38666046a768c10300d51e2641687888ff7212c3fd4ecf840e01a2410c8211c3e132a766c4af0a253b2625787011d913b2e2578ec98a86144a763c40f1d813b1634086e89d8704cc2654ec180ea012c0424ebf8d361a5c28b4ebd8d361a5c2864ebb85ee19842d94eb9844e01ba75bc81907893ad616681e88efb20b43be4eb38e02144a758c52f18a93abe1cf83a5060d3ab616582c900653aae297853d1b2d3aa62978cf89d4f05742874ea39d463a94291852f1bc13a967518dd70a36376a751c5250a7614c46ea4ea1877637cc18383d907b607cc1ff84250066110423b4e9f8466041c0374e9d80da01ac194810a9047055c0ad83068b3f07c42cf45159016208a288c51507f614424c1c0e908ed1c4634b871092770b14060831f05bd0cee163833a926f260c4bf4729926e24ec394896c9d37151427447e58fca0fb274cc7c70fd10cee1c3833a8d571a5435549918d2a2642357c6950d5d3a5e1998c7e9d2b0ccc43d4e939d2621ec1a988729d270d541b488ce9d230ccc4904e0f802e007c192892f864601a2432c40707fe144c0bb850c90bf212c40e41858d2a383a0bec32d1c1d05de03a838101da05920bac177125e05d4432417782ee05f442f4177830a05da747c07510a30bc41768164909f21444274e8d811e330249bc93b126d3a2e254815102313a260cd83ae9d0f1d843e3c84b0f8d26462ef8990915f03b442dc43908f105f60be885a82eb05d40c288ae9d0b0e2c1444e8383f216d273fc37f1cfd3a062bc86649cb31a541958e589cff07d415682889cfb1a542ed86a89cf71a5472c4e798cba1baa73bc38d0c8124fe4b4897f0e5624ca233c93f08cd261e4b4871f130d39d606384e49cdb05ec03d8d2a927f39b449f4e73826a321a19fc389067d39c634b86bb0e1939be162831b0d060b7a4c1c9830e4e24ca4b9ce6b04211e76419879c867f0b1c19f493f927e1cac4b9484190862102453c67f0dd505de0bb88a685c70b141714e6d8e3e1c844974e61858e3982735c79d10662112734c2c506360b7a733c363069621ea49dc93b12e21c9c497493b8e4a1cac49d416b870205920b3c16705fa05aa6b0c3331ac1399634186ea8f831a0c729475b8eb61f02731c5590b0d1dd642187749cc30df419d4e5f8d2a19e472e82ef0d5120d634a867d06421aa23aec75d106a191a72ec5590b691ec63ae87b105d1396e3df879b90861e6a72cc6770d51395e35d86649cab09f41834e538d761baa728c2c70d2e1b1c33242dd858a0b72170c2c505c126361298cc88e531ca44c6428f8d761c3a146c28d05f60a3a727c137034d393672380ac9c9706b41024e498016001c000845505a20f0c0588e478f961dce41687728de310e423142db858a0b6a376c6f10c961bb2722c2c70d820d02721c69b01ca10e423b4e3f8d2a19e44df49c1858e0cea464c6951c7d230e34086ee917f230c464848b117d163e34a89c08b131a640fe855f0b650ece2c4864d0b1d0ebe1d982ed075d3906372874f09c638fe195867b0d5938f65b68bc90e3a2f2a71dc3a3073a0c1a40cc7cd0b8e1d663ac88189c73207c3e4c83d0f9138de17d83aa9c6b0c9c3574e338f8e212c3f943d987760f624d8c69513230cac3574467932225b4391893686f315ac5df437786ee0de44d8446188c2193c2334e318c96197422f49c78596039c6f949c583f216da4dfc32b0d5926f64de89bf138a11fc4e34e2f818e118a716c32d0d5d270619686ac937b26ec4e08481137926ee242848b137538ae03a80869c5319e43534e2780ea0214043806d00d603b41c583291be5389642487a09c4715ac3054e2186360eb270fc82d0ffd38761db857300760f123d4c7590f51386e2fc840a9c33040c0654e1780760edc1e281c11c2b1f343cac80b0f29384e25a86648f47212c3d14df79bee1e8a708c5f304e20902707c6770d55383601d82090ade06fa705c23100d90ec619283b09c13213441b47cf90921f3a703c023003601b2702c5ef0c15380e1bf82929c03088c0364dff845601b23afc8490ebd37f608083069bf721243bb4df98ef237de42587608f2320f43c840bf8ada182a05bc0b7017e00ca6fac42b0c8937ce34c81f9060d0cfe363833e9be310bc0454def839207640194ded864a065c0854deb8d2e18ec5e3c2010b712a965e385bf154937a60fc85b29bcf2ec42de8bb29bcb039423b421d845e08741834bab8d221a4c5d54de380b20f722cfc5550b3d074e0e281d30065) (ReplayFast.packedGroup 6 0x1b9c68cc6df1bb234643324fd1870a209a7e7c5f904be18927e6c4291c553f2e00483ce9f93012c0c5815b02ae3f1e6e580689f8b1b843324fc3881a3f0637286209f7f15bc1e24fbd88b20f0a773c25f1dcd3eee3a7874d0d761c52363c3890d8e1c52740c57f1d013ee62ac85b2902315dc40887dc9f6f1cc43754fb587de0ff43124fb3810a014c1834fb18f961dcc0594faf8efa0fb27d6c5f90c493b9e01f8223056a3cd415d827d1bfa3b9a7d5c49d099137f60848dfc9f5311cc0784f85893a3e127d2c56f1f493e9e3e787c49f4b0f142ca87c50f9e0f3a726c4551c9a0f0a7d1c5810c493e8627e8f9f90121f527cec6810dd53e6e0288f99845601a27cbced704813e56380850c9f27026409581189f230c1c7c7c0e701d600ca7c6c07d1bee09027c5c02100d53e260d582409f0f1f1425187549f0b146c2644f8380a200ca7c0c75510353df67be82409eff3ccc0344f7d8f561f927bdc64710a53de6202863c9eef1c543a34ec9835e3b227bac3a7033d3dce1d381a49ee308c415c4f6f84f209027b6c44d07853dae0d680329ed3128c08d4f67874e0ae27b2c5af1c953d8e22c83c69ec31c043a54f5f8202372a7a4c0411e913d7641786349eb7128c7acc09902393d5e2ca83ce9eab0f3c31a8f53905e1f5a7a8c0511e7300fc79c4f4f84460aea79cc22300d13c661cd8f389e2f040c78c4ef1850638aa743ce8700f93b9e79c80689dbf109c1eb4ec98af616842b04ebb85063ade21780889d6709c45544e9f8852015c0454e418b4e0812717c5ed04e618da713c249057516962d283d89ba3002403e4dcb843608b418349bb8852015c042498d881a390242bc3b71d6d21360258e26909710bc78b4849807a3a7a421c42b1d6520f62178ef0907710ac773459f8d22167a41cc24b131920de3448e2e906712444dd43c3876e0f0a1e3c3b7078d0f061db83c0878b0edc1e246a18d1a1a8237cc68f0df11bde34786f687970ee41e543cf87720f3a416c5bd170d0b5615e82d4879b0ee41e64827858e3b7a40bcdcb0f8710446e847bd88563b223cfc7c30f3d191e42186468f571ef43d547978f7a1e5a3c0c7bd0f011d9e3de87668f67212c3d9478f90961e3a408c8331021202e42688368137213404d48039016215a3ddc80b0f751fde41687f68ea720f43a947f5907a205a3f1c83d0fe91f4e41e87d28eab21243aa475190921d423f0c849104d1f7e42488028c8f20e432347dd9076191a1f6c7e107d91f6e3ef83ec8f671f741f6476b8fc60fb23aac7db07d90ba63d982e881371dac04d40138eaa004a3abc75700251d4e3a980128ea31d440094e8380ea059a0bec69502f939f634c8e82930711044c1428f8d2e0a3a72fc32b1cf917362e68e5e9cbb1a6472e4e298d2a38a271ac6951c6926fe34a89be938b1a644e243dd87760f72041c075010537c603a8df0811701d40454de38776378a386c6970e190d0616383408e2b1a5c38a470f8d2e1c3a222c3bd08891ab634a86ac8d531a5435446a78d2a1a9a389c6970e25028616580a085bf0b1416f45b58d3216d25e3c699178d16e634c85b88b631a642d84de98d3237a22d9c6990b6516de34c85b687b70eec1ed43d787760f5a2b0c3bf0ac106c616481b0810b01d40424de58d36379223ac69b08e911f634d847c88ef1a6c23b447b8d3611ea043c42f010d196632c8eba9c7f176c71f4bab8d1a2eaa404c82d10113d362d782049e971a7c2e54f49860e041416b80ca9e8f109c2054dd9896637627a2c109045a01a279dc1031e3608b410d88231e76067a7a1c46d07da0f343ee884b0fa13d061f783fb09c93cfe13d8306905f202c4174f3d8dea18da753c42d095e15147534f3b904601d41cd82ad060e014c0414f2d82063cb279cc3a11e653cde02081e69e6701347994f3587360a0415c4f33809e0c1a796cf2d01993cc62f686369e5f10ac25785450a1d3cb601080689e570f14704ce390c1501ce118807180e20054039422985d2191c70487b283db08a418341e583da006c0f2408780ea015414280869e530c740654dd9896219926e5cdcb0832106c6ec4f2784660c1a781cf0319353c963d4877e9dc31d2c770874c8ef3212c3bc4f238bd2179c2ac85b89a431a8c3a74d19877a102a68bcd19025a04d468b4d199a3204a469047ff8ffe20b43e54f2199f204b46444f1f8d8a1c4277cc6d90c191e8677c87a09e3b034409e4f1b80963c6601e80689e2f1c0c14386429ddf0ccc55b4ec79d8e04940998c869d8f32740968c7a90430f941f186d9104138b634a8e2c867b0b1c19e47779dde1074208877718a511e634d8478902b210c40a47778eee3bbc20c84111d8e05746774f1588721992789c32500d13c46113810700d12086410860c9e1f0c1c786c6a50e8d20de41b86469ae70ccc6b94f0b8046079a775c02303c53b4e769811c8eef3bbc2088cf31dde10443bb8c9b04b63bac14a8267027627ea775c13319d93b4e00682448eef3bbc3bb841119e6104476985431dd6326a781c12519091dde77787770822326c6798eeb84b60e4c14a83af1dd51dde777841119e63bbc3bb8ed38832104467747779dde096c1f28f030c1a3c2c40d88490eee10442078ec90282326c1f18c85024a3b4a785c41b082233d2784c5630c153c0e777841d0822314c36784190822)) (q (ReplayFast.packedGroup 6 0x8fc0a0909aa293207430547fd9e0e1fe43fe8dfb0f92046400183c2a28f0f0c3ff84c6a28b0dfc145514381da11da8a0c5810c4544fe0ae89baa27b1f241e0513b84420aea847c4af0a86423a809c05b2025407602c901ca27320ec2dc5137895e1094286513588360f32899c02d003603427a3c3bb1e8d44c619283aca25f039423c512d802a408a895d02300d141b601e906d00d143d620e90f4a10311e48408476a20f11dc419435d86ba0d8c1a88b0295572aac69089ef068627ca690caab068e0d345564ab584be42e2555c9f115560d6455a4abfa20e32fa55cc6e31a412ace8958abf15660d0c55c512ba2562ad41a78aaca2570d241ad8aaaa253038c06f8032a24f2f5c0488c0aa24b44745f951238ad62dda890c5730ada335a0e1c20905a2070a88fc56b07894476603809117a5446e6688091189d385670a81c2a23315e46ec5117988e0264622511581d200ca889c5ab07b94446622809118d92e066648c5b012233ca5bec0e700652dde65a85731a1526e60488cc6936f1b8c34284e6936b26d45bb89b7090a26e25bbc489090e2e024dacb77136a12445be510f808a107403e510d8826148c219510b80720f0a5d2ca1714460d3c528466d880a0fcc310430f8cda0c3a5cac5c114bd2e4634c86970c792e3602080ca937b174c3564833937a20cc5c6848709062e525c6cb91091a2e92419c48f106612245c6507b8082033c06682c520f5442654b8b830b862e1a883c46d198944162f684150ea9440e0a084690a01440625184caa1ff127420987b289db01141e744e789ce0fcc27640eb81d6038403550fd8ff2132a87dc6f509fd43e60af81591b9543de23690f5808a0f32879cf5b01660d3c2664f9389463e4a878c7ff099943be22690ed899243ae70f87ed0865041608283a1034d43a622690e7878643963ff84c8a1c71474209849d21c310cc83187e8a1bf040c01e839b07423fd4799809d1f8d43761f08070a1b717bc12250d99d320f0a86bc333143d396e1888e5aa1ab10bc71550d3885e3bda868c04b1de1433e389870d05da433632586aa8c57177c4df46238c460fd431550cb80663ab40fd83069cb7084472d83988d7b1af435f840aa1930a1c0ad8088a18f09c412150c587be01442d250c38e9a1d2c33b89bea183066c1d64fcd80ae3f3285fc6b30ded42f6324865708c542ee341893aa17317e431350b78d761c4285ac4af0856102a859c51d08651f5e2ca87d69beb1c046fa47d78b8e1d643eb50b1871e1c52857c535086542b63aa881b0c191ebe3ce87ae870f0e1c41350ab8e021d32854c4050c49429e20284e4a14b150c7cac42b1f29428e34a85e29fef18ac31286bd1fed4286112909f84be0aea82ac3cd20aa121c056509d8dca152427484050c41426e1368088a13305043de50979d6a02c284ac3a70575424e3b387f0904b1d543f347978f2e2092848c09b05d1423e37284e2a11b06ac0df508b886642263e987eaa10f128c3d94eb9820e3ae2842c54309d1420e2d48306a10310941ec4f2b876e3caa83fc5f90c8541963439064a0fb089c10b81d320f7027418350799eba1daa83bcfaf02393e0612c8f809c1b00ec7064f818bda3e0482950759c2a06fa825c24f209541ce78387ff07853f7e20d8fdea0e33cfc837c161010941b601080d0a0d717bc1278f810c1541a62168084a0cf00ec2b983c6a0cb077416e50638bde1eca830c5f90e0218f282fc5ef049e090282ec5ef0481416e11581e8909b10a4028884c9f5711647de87ff1f550c3e18786a09c1b3efc70a8e0c9e5715ac79550598f420f12723c0990072391a816c09920593ef601c8fbca0af09e47c64e9d9d3a01aa82ac47f0799004e3be80129e0f113478350538ae64062828c4470f920f0a826c04b1e7e372c826504f860e41360838f1a9c670f0c71984949e4f087c793504b8bde388a824c4a9208f107c3aa5039809640e481e484d87ae21341ec4f3f810a3cfc715504587c240da821c31f05bd391e22a901b1c8e0f0a820c285050e0c1a81fc45b1ff140f60258f38a07705840b18306a0730214715810701fe3cfe1c58f3ea06f00fc0258e00a06b110423c4fab8a423eaa819c09f206311bc222502f839e00ca816c145205712a408c50298be60902813c42f01093d5e20d8f56a04b041c7995023804607a280ac3bb2029406e22a901aa04300fc035501f81fe0c1a80ec05b060d406e07b80aca03317b43055017881a1b9c22e84ea9fb73f6c33245a5884e169219cc7a90ead08a619b8339045140562fc8f46a02716a41ed50118dca06127eec67d1fb93e6601f8f98a01f11b47fe500d88da16545bc500b80da40260118ff0a00f032c34480cca00b05742168ec0a00710bc04388231d8140062a484e89fff11a42c883dc9de310bc7784ffd883616541e54ffb8c360aea7fcc5fd1fef17ec3324ff58196033434482dc9fe71a1c1714ff183c6079c2c282de9fdf1b943134fed859a02c27f5c7d30ff93fa623683cc9edf17cc0d58f6e9fcf376433285fd08153f9603a842f1fb317e42c08fd89fc7158c1e24fe18f6620127efc5f30f653e9620d8fa49fbb0c843554fdb813e111279bc02d03cd035679b82de819f035400c80ce9fb33b247ea4fd78dbe199275dcebb0506021c10ec15b02ae208c10e83a105713f5620686211fa7) (ReplayFast.packedGroup 6 0x4862929c145095213f27d7c4a91f5e40b2928c125229916962d2842900ae0f642d491d2a49f40a476b9052a49b15cc12c860aa3a726ec8e98fcca49718d4924c26d1f99491e0498ca2a48b024c649524384e218d2920c093198d48fe31a87e1103548f603a804b007e3ab2044c27f011240be1c082b683c30784817523b83ca39bc15d4f3780323cda91cc22105ae0792837c05320dd48de1f984050c4d48d634c869b00ae0f72872d0e51f7948ce21c845ea4631054917c53b086548b613f815b010548ae0328070a4533ef477d8f92a27f3f3413f827b227e10a402b806507be0f641eb80710d3237943318dfc845f0e8411782ba985f113422a8c2e9b3f040c78d4d9b9b3e14a46cd4d9d8a3a14d46ce52278ade48960d58d2096fb01947e6827f04f626ec21483bb009601d401e91f11e363ab4083904d2402196634c83dc80cb3f3413f89bb085243440258231045a2df403283d907ae19640768df296fb08b41188fcd04fe09ec4dd84290776434402580751d5a213490083dd0d3216245be5223809600f4910c3e100d940a60d590289fcf10347f351ef87de47ba90fc41508654876209921b89521d52823c49d0be6411a838c42d009641c290cc4a9028a046a705c04b007a382a90bc0e701c22e3290ac52b0a823782909c22700d148460258ed0a41f1a7c24c520d885a0574044520b803a00c40f1520987de0ff4314520786fa209a902c68705b9480e325865b0b153ece4118fb2a4031a6c0768306a1471a6485151ff8a761fbc21951fd8a5210ca8fdc7e10fcd3cf620f8f3c96fb012c03a8dcb00ca2df28fcc67f0b1547de34a8832a3eb1f248f9c455221547c607f8f1aa3cf038479f507581c2042a785c0e91e15348601d9074838700dc0e1435d86ba348284ec40d2139460e20a90ae9f4b00ec7d2501b8072406a723c1231c8d455e12f91e6a2a7128c8ab44c582421312489ce29122500462a39182801f004400750f7883a43da860c31b21813ea601d8fbe80b301647d44fa384be3e8a04dc2c301353d8e01c8f628c8b0e043225151807a4542889c03f22a513b620e84eca193109c88949bd8cf626f27adc42f21913b260958f5a8b3f16fc2cf4e099c120f120bec73d02f9216e072885a8bff17fc76449838d36260a72fc6791cbd47be1fe8626a3db17cc12240d581aa07928f5ce990789479e2068231007e16040f28fcf03ce06b40d786230dca47ac01191e6a3d70f7c2dc8fdd0bc5479e8f3806ea3d303840b651e782fa17a28f2c37f0521478e32786aaa3c3127427e4f0b81ca11c478551df8d0e161a73bce770c7946a601f91a8a3bb15642e88de8a3b71514272505384b2414a8ecc4151f7e3eae74c8432826304c47d54f5fa3b201ac7af806ca3b3013c0268dfd1b9601c28ebc52708da106427e4ed1807a3b428eac1031e71380601f8e00a3a70e2c1454dff807e37fa8e8c32d0d55473e0ad8f26a39b165442b51cb807a3cb28e4c7910f4941e620f9078a38f11347c251c5817200ca8e1c4d3081547062348496a37f12742654edd877a3b72816c123205946f633d86a6a0eb41d41e251bb887211d2322c191226118fe32283fd0c7d41de19985f320ed3dae1dd805b1ed53fa620c8fe8818f1a240639042833303040cc4865880e0ffc43281910a2546e618c86a0a36f0e2c14951b58c5a1bda8d9c67b0c5546c618d91af8d060b728d6c73f064e06128d5c0c10271346e1998d1aa353088c0f351a78cee1a9a8d2c38d0e25468e35986f8a3430e1432149138052005c7ee89b103d123f647e8912913f054444f48fd91fa0d6c494519f9c4a37ec121823f07d6003408e50f9a1f201a28cec07502ce101c1ff81770e821cd4286498786020a4a4bfc98712fd466633e91989d070e041d6417582e23a0c0ba519b86420b7a8ccc3210d59465e190867d05b9465620483f704be189a8c9c40907ee0c740e8826905ba1a1c341862092e31a240648e6892a31ba432d8586898b130c4b884c512a146361c289c0833304e40cc918ca3230664271518da31a04f28c7c1ab1c2d4636060840707ee0c7c16f90bb0d12138a4aec68305bd130e8c684c1098625728c6c887097e226a8c5c7c90fb546261dd83bd225d3a761c5806b00da03ac74e810703ea0c1a8c3c06d01d63c9a8c2c67b0b1d460e382815f0a2537e60a88e8b1bf2443a8c0c329060d45fe4c88e2d00d145f60d58e10a2f7015c01951798cca3bcc1df90b4a2ef128c1999157001a426a1f3c39507cd431e2f990c6a2eb10a402b89bb07ae050423484fca2e70c7c16d4eb9807e3ae28b8c0931b15022e02b87ef011620bc1f58632a2df0144036516d88a213228b5c0451ead45a62978432a2cf14f42194f059e0a132a8b2c4030065401e1418fcc904b20942194f0ba00e117c0664015802a3c2a8b1c82f0c6d458631a88318f5620c28afc05107b145762ac85b087d3012c116821b1046020a1f3c6d706dd003e1f3800f07d2455c199915b8efe45663d48244a2af0ccc096811ca2ab0c7416d45a580ae16928a9c217035a078a8a8c09d01fe034231cc5850afa1992045c4290fde1f9c41787df09fe13ec0a0846901160f7413685910c71063e0c789baa1530fcc854514f90a61be28a6c5ef04aa0ccc1f6876b0efa1ea408e800d21b5452e25181270231426e6fd8e250236))) (q (q (ReplayFast.packedGroup 6 0x4a6e1c18712a4e317b42b99270a52b09b431f51798dba1b8c8bc5177825a45da949c46d06d94866234836c8d931b241a050d3866647b2842c5af07b93f8609283332431202e8188664866b08fc12083350bea202a788c4af2109204e2f6860c898f0fac3e387fb0782181426347078e0e1b322d2c63b07b9058640588130b3d011e0238c0b008e2fac0498bf6808f011c6609295008e05842cbc597195d058602392951e2233d47f0827102c233c41ef85a49fc34a540238f1119ea326c66f841b21a633bc293846d0bda0edc7f04b8d820e2e32869c047252a3c4467a90d3045610b401f804b049e09c482f856325364a4c0d6828b02c6021294dc42d1ded4a160d681e8a1a7337c67a8cf107c215ac9424f11808e4a54025842f1e22431467892831c553c460238c9b252a0edc66f8f1119de1064293846d0bde3f866428f5d89523f84929436d81ee0db2788d0d3050a0a1c023842f180e326c0258c851c8e31b47888084852f16542b585ed078a382442b87cd052e3d728a5c0031bf6452a94cc56b00720f14825c7cd0a2a412a94ac04719e54a2e22684a3024e41ca93dc4a3220949c612e8e08a4df486c3f3910ca4d30b748a850ab8a4642aa933c7cd0a2a184282fc5ef1c0a382440d80051c4a417a928c06b1f320f82925c381075143567d58e1ca0ef12a483b50ab88da0db2784c7010a861d32776c57324ed39ae40d80051c4a4172719c1a920b93846295924908da1f9c3ef925297eb39ac3504bf1807615cc12c8e088fe30b1416481e88f6f12a4928478b8ad625e2229c77101550db601c84551c6508a616282c90ca219842c381e8808f011c9254111807a03fc04e80cc81eb089c10b8306808f03d47088cbf192a104494585ef1dda09b486a822b01ea384465f8411192a012c1db8f9901e614f48558ccb08661fa43f787e70fd61fc442f87a30f6e1f1c41787e30f1647cc31b863518ce1bcc2cd859d23e23f7c023808524d210b4662404789361f3c1368bf5192a2fcc5f8814101020e2c76b816918fe128c661804708d214342a18ccd02220b3412a8333072e0db2088c1ad007e3c24889404789560f3424a84970012011c22982470452044418a8188a15732545f9804b085e0a1414380851dae499c6334f0983d209247844eed81ea384465f8411192a012c1db8e2b085a10bc6628ccb0a5617b493884329c2349ec77690d50096024c94a8e1124de10b4042838b21554a5e1248e08a15731ec127826713823bba708d0ab194a1fa43d1885f045600fc70850ab84da2f9c208804b085e0a141439297086614647cc808501c20c1c937832d064a14ec8558ca6a52f08ac01f87e910be1e8c702929720bd4a5604990d5045600fc02590d3194a4a543f4885f0f4638461278e051c224a5e2b181a925254a56937842d1c550db636a836ca527099c0f34ed79e223b5a948d1f318ed4a3e638921b18c14a360048fe8a50303841834b8d85ae2e32776c0f51dd9435607a9281197e325420890d5251732a470e91678f921fac8b350d5a502331c07a8cbf0822325486a826d251a332c2f685950c6a20a441587c70fa64a2a946c03f17e6012c217808507c23a7286accc700964a3486a8ccaa51b38ac2168cc524921fa43f387c70f9e4a2e88f80011ead4a263e78f56a50f03fc04e80f0a50b2e0c2ca915d17094a060498ca125024a0e1368160a5033284025816104e24354652527f9c3a1f343d490538bde094c7c441618ad617bc1278161000a382207ad24b01ea10a4025927f192a32a470e9281198e43141ef83d90b22414a940ce1d0f921fac3e685150a7a10cc1f288391c4549fe07a927b812649ea93ece991c3949ee64985979c3a15cc2cb52778bda3822936c7e90f8e49968f98e1d18c91ff622684a3024e1ff2923c4a3025a4532841c4a3024e3c1a76bd1f102d13b2e8f988199d3244322cbd2650f9905868258ed720bd03ee40c83c081eb491c6648c9524da49dc6628ccb082a14f421987e90f8e47cc63387eb0fc61fbc41787a310be1f9c2f68bf517e210a402583b7220a31fc25584a31986058474f826d0c6a18dc2c886f307b20f7476583df08d23334663869f223e164c2cb8493092e001422980fb01ea08a41234161877648f4214804b02c605848419275198d49e622383c0a1070f7c424908307b149de9238cc924da332c2f68415192a0edc9389248a4e71fa43e391f2a4db491c64a8cc924ce319c939926d077648f44dd80871e2149d62f782551c4549ce64a83b7198a104c92485ef24e31f9c934d21b18fd499e7238c7ea493104c2958432a48f49249234f11807e012c0b08f10a48717cc9215249877648f401f92690f9a49241ef884ca493499c88f80052096206c712924920bd49be049910d193d49a693483df007e0eec91e884ca4b300fc11392589e233c44183526d82c649ae1438e9ea4d3145482592678126328291ac4292469499628a8e04a4c7096c77c4e05849e381292fc4a324bd492e65180931991414e3e6882f20a6332c20a85ed2495414e3e68515012632948298c92a4c309c431b50ad8bda42b292fc1270991497614381631be1495e12c85ef24ad3e061db8f8083db08640f64eb583523ad40595257a4ae493292dc5a71c95496616b81e2a49f09c4127924ea4af3b5c7c45255849a049419990c71e4a) (ReplayFast.packedGroup 6 0x49441f08101256d4cb62548f7ca4e749cc918532b8f961dcc05a53298d0e410a1f6c3ed1c3e1332993c225007e45ba1edc05107b53e1e7c38fbca64b407423983dca64703cc05a53219e323ce298fc5ed0c114c762b9856b19694c6e1168ff4a633182c1f28432a62f00b400d80d29e5b00f409b8f2ca62b040c03952678ae6499c70e52918ae64a42989c41108654c4613482b4a61f1f243f59230a61b48c43f4885f26171b5440953098d2a1a5c3a653079d5a37f2982c14100f94c0e2b59276a60301441f052ffa5fe069a7b2c27d1ec9395679a8e54a5ff03840d152fd8d9e1bcc3a552fb904e0cfc3a5516f87be45ba97cc5631c6738cc0f452f78bde183a727c1031c9d4bd66fe8f7ea5e70a04381863ea5e3026483b52ef81e61a7424c52ed83fe432a975c05707ad4ba67d492e79d32487a972c9bb02ae4ada560c46d15814b8e2a292d4a4d34a1c21cc4750c9e10e493452b780964acc01f9005077648d491e92b6a12f00340d49096a5c317bc7954ef3880a111477952df87ea190a8dfc521237d4b76199919ea5b7151476652d980964acc80152d78bda388a3a4c6f30e914b5609b84e6a5a7106490d52d1877e06bc01952cf858a03426d1c5730ad6368a2f8c5f1094e1d52966c5c314ad49f620a927ca5970c6c18352c98ade3482961c1ad035e16e283cc4a920f14a9602b842907b2064e7e6820123a5011e02381931909165e09691c6808f064c6608cf3008e165c67a85ed17e232bc96189bb19be4a948028ceea54b106c2f68c0b180e0edc95252c3832633cc660859719ea17b45f88caf1816301c02383b702ba33bc20f92a5a4361f148f992a518d9165e0c98cc119e6165c21792c31d814b1e04f845ea58b1514257883aa587064c679804702b6057467784a919de0edc2f792c30086015c66f84191e854b0e6058c07085e021c9598fb2a18f0ccc8634453813204a408c4371813204a4168811906e21dec0798452a577012c04152b18c76178a957cbf1195d49f62f686348fff14747de87ff24f94a462f78e08a51f17bc90e52838ac6178a93ec4a308b204ac264526d85ae033a870c51d093a4382932c26d24fd43861db90e0a49f06ac2b782511a41489693e910c9b7b20742194db19b7636c42ca8dbca3171a6c34b8510a16712a4835505f83a2033a1b8c129013206840d38141072204643bf877b0f761dc41b880b30d9e111c2734c2f84e217cc0d58f7c94ff15bc1259224907310a41ec89bb0b52056c0ab878f9e4e37f403841938326011c8028cc5082633245f98bf70f1e332c2f6910d10721fa465487c7254a47cc6334839999200ec2b988391c111e3e8028cc500962fcc5fb83b720064acc63f8ca90bde12a48c58e1c898f113429783b7221a1fa426390fe852f104c859428f8e6a0a3a0c9c047076e012c802878f03260a5c957928f14fe367c768905f185e08cc801924f221a1fa43f387c71c3a32c463e927b197130be95883e125063f3253fd265103249b214bc1930f1e011c802804b007e4acc92880f30206040453f8461052e08ac03683df08f64a44801923d182230bc600846d129d4a461db87c324da44343f487c7252247cc2f690ff18dd49b667c925798e2448e2978ac39f563ef20c9c78f008e40140c98137020600f4928905f15860b2c16280caa0bf1a6c3248655246a300c6098bef0b1a11b42b98ba69587011c0c9810324a2012c7688d9f026e1e3c8028ac30466087c1ef88230106067c1bf8f27250e46ec08841938f1e011c802804b0326417c2178e2b04da49943e487eb221a495c659505fa49e49b48864ac3a2460ecc135825b15860f847e6826d20bd4a3e1f2841317e232ca0c9c78f008e4014025803f24a203cc14b822b00da0f7c3bb819318222f648558c00832700fc025822b00da40140798a7f02024acc03a900303263b0404183f904ce4a3c6fe90cb22263cdc34382dea51f0edc1bf838d257614649478432a577068c95f81e50bb24aec3a68523258314ec68452bf87f60fbc06390bb09c5064e02592b31046064c0c592bd04ce444a95ec0c705be1a0c2734297808e401492880f314fe1e3c14b86630ca2198491e8bd9182e118c2c384550ad62552947c7e90fce1f1c8f992910bda4a3a95dca9f054a2d8295cc96112ae12044c04a7fa46a300c5ed90ab18250a5e02392510202012c959803f0f1e401495b847b07c20a5c0368b7b042e03d4411808314fe0e3427c8b8aa56f01d41dd84291f9a26ec0ad88232196080495ac98307b9494602592b3007e494403483bb085248d44dd8217247a056c7d952b3807e042490952af97da30449578c0ca56332d467d8d03255f3874956c51d08263eaa955c81d0c214aa61bf83aa852f40146718411052d4a9e6098c111045493e659924f1a0d0a5e8028c1318e2338c6088d030072400c14b8d068f1f011c8028d05254e32dc01d878f19fa113440c83c2a51b1fac886478fa54e32dc01d8047200a3414025825725521fa43f3878f0f8e1f3c7d491f30786342c63a8447026e367c7688103019e081c1ef82cd037a4a3467352a9a00a443468252a7808e40146828c1d183e4a94886927318e94a9601f804b1b3e040c10b822724a2208c4dd460f878a38e430752a3813a00ca950c099025202b294fc5ed08361eca8a9cdfb22a54a7612d86d92159)) (q (ReplayFast.packedGroup 6 0x4ebe29585f308da3d72997c23123e20ddc0b447938ee61e4a85ec2d1038141469979346814b4dec052478985a2158c70b40a5814a434485e8ef704da035c01d93af0f9a1ea48288788a75f0f0c8f990d3889a31ba85ec0a5085a42f46498c65196204c465950bd885a10a48ec90d1085210b485e840f1e1e06ac86993ad98e2391c64f50d38be60edc25487e50f56434a052c0a526f74e0412f903707c24dec7e64a07940e32ca9d5cfa90f921fac924534780760f0c7d4845518e542f685e8ca4a65b47cc63151d9a3b2326a949c2072592305c60d8dca824732940918c62a3b331b466f8cef0a4e4a4a85ecc771a0e281c67443379826304471d92731a11048e9398ca6814b029406b90d11dee09b4025808502460cdc9968a131f521f343d49051a05247646524337895e3bdc118827b21a201d430a83df04da103409c83370ac64ddc85190510c421b949a35051807610342f586171f1213ac82887a4824709fc13690d102d2038485e8122a73f10542098d0682474344136932d04ee048c19b84150ade3432996cc8b273e1e2285ec3b7046201c41ef8277102e3c3c0d590bd23b217cc8148f7d0f4a12a43e492efa3e631c28ecce4718ed42f6652932d193d3c3e6418c7b18c23224503c53d2525048e1db81230ade0cda091cd0318e632846868099024641da052c0a5085243441f0827701ae42f40d58a0705fa0bb40858071040e4b24509cc731c8e3282503c42d04ee035c8688429014a42f41f08f0f04da035c09c8a07066e081c50990d7a2e601c2509c56f037232840928a12866f00ec1e287a1066d42f601d8c8b18f6323c29e91d89e1f012c041816901c201c41038a07940e04e44e090d703564b245d5c1251941281e9138c8a814b08c41bb80a501ad0dde025827f01060e0415c40d7992631f47238c64814b10b4118842900964344052827b0102035a13bcc851936391c63640d784da00ec09c837701ae09dc2a88f41088e0f0c3e687c50f524b743c4d029191d0dde136803b02724eac06b82770aa23d0422383c30f9a1ea40d58333047d0cde0d590291c2e0b4463b427787fa0fec20686e523de188427582ab0afe42f4231865d0cc61c5478740d787f6103417880d71e8213a434086e52022118c1d6865f05762f1c30d85e281af0ff41fd840d0a32154437291ef0c4213ac15585630afe111c37883c508c61f2c32e843d0fee1c5407892ef0e8d029601d83fd138204e411885bb085a0fec206804b21a20a54041938d057205040b480710722035c17880ed075a1c5c372862109d613a42b185d90b9e111c28c873b17560f1c3e687cb0f2a1ea43c48139014a09dc01d81ab211a385c19b81f103de281a19bc2bd061608443cc879f0f62211c19b830f145109de63d8c6101ee0622052c03b0356423470b80a5069a08fa052c2bd061607bc10887990f620ddc13b80a518ed4eae63d812f18c138567d4856f1c294ea6025922d207a00fc9a68dfca74f4e6c6cf539987de4e647da4e798c9e39e2983c063260d18a626b86289eef012c041819105710cbe352832f05c6192c3418f76a65b17cc99653a5874e15240d353998c420aac0cf93990349413e8f8904ea6f7088c9d0937b007e40f413d83e1246a26ec070935ea5470fe47da91ef0cfe162c32a855b25460c1a9d1d205235e188a9d0c25f007e4d3481e827f04f6488c8f881070b02428c18353478c2e1b7c373934708160bac76e539f8f423ea29cec38102d14e6e11883e0a733137c09e53978096020c0c882b09e4703fc0354e0ba65e3ea25bcc46d16f11856118934f009601b400e80711c16434403a808501c2185408592eb1e454e563d091f2a727141423b52158a6e48526eac5391ba94e464e08aaa9d8b0fec1f78f411d8a13a29c7c26905611856070810b064a0cb415d85e90c2a1874205843f0a1211da9c6c04b01060ae4070938b864a042a9c4c45b013e033254bcb87170a170454b411b822e046c00683eb04894e1e03d8f689e6f085479b520f8a76483a9c2c0451f494c8e111801503ca3ce41669322842b088410a8306a7071f4c3d2538184be4dea9bfc0071fd14df686581ff060d4dee1128581247645029bac2ef26e94de6118803d22dd4dde31186251f5a0aec15a85fb235a2f1c2f1537585da0a4a7edc40d202e13ac36f8fdaa6e700f408880d305960c1a9b8c3030525476e257813723b5347e0a28d1ea6df1014275532182064c8486f536d86fa0ae29b5c2b507360a4a9b4c6d7099d4d9e5c89358a6cb0f7c1eb5301820600f4038930100d14d8e07f8f7ea6c3195c22f50fb884612a40a890faa04b00f4036902500e14d7e9a682b505760dfc71d9130a52b164494a535d8b22010c1e7535b9fba1aac33c81e8a6b30c1c9a582b926af0e0c3215355846245ba9a9c6dd0e954d2e13e934aa59f0b2c96753518a763eaa9a7c6990d2a179a911cb7d24454d3616282c903c54d2e1408306a3cf479c042534982864cf29a3d3450bc62f1c1df855d08154d160c286ab0cf613aa6e6c0410fe2008c0298dcca5970b1496542e986620ba29a1c26d20514d0642786f8a67f015492d533d8666436c0068116a6771cf47ee5339844600fc9105337874e3dc299ac03f0d2a17643f88dfca66741243f353319f76430c4df864b0e293c8e1968f22a65f1e848145251a06e) (q (ReplayFast.packedGroup 6 0x32e4052c0a5142640f408092b7044600fc81b804b245a4014868881724422ebc99a8eed066e2f6c5ec8dfc9ddb302c6038dfc866f47cc3e487eb24e610cc7658d090a320cdc7dd4baf84462ebc81e4a13814a02046328caf200a3b2c659427784aa4cf2052c0a504ed048e12a9302814b3bb420a8f0f1eee0294631853d08661fa442f812318e6095496b412384da105421987ef105e49f42c887eb0fc61f9c3e787e90f8e217c5ed8bd90102319481e80f3044645bc635812318e241c419683250bc6158c7139018824711b47f484970002035e34e9283078902960408eed1eee048c052842d20de00e406b8a13207a088c981810b04920c9415d412384da3c3c02590d1046201a4052842d20de042c1968325082a47cc3e687c9105e1fac79884330de6146429e874d02453dde0408f7718ca088c9c6903c9eef012c715842d014b10540524f0f810200fc06b4eed80ca31d46518e4719191e26216906e8c1f14f497440818102183c8688cf521a2401468380651a220edc70e87c5251e323a307c08121a20fa66528c771c8e323a040c11d01010876129930281030fa4040900500ca33cc6828d0b043a3ea21f4c11d010208c40328cf318ea47cc93987cd1a261ea499b83a704da0aec124902886e3436c70b834f0c1d0cbe6518d052756342a11cc03b1dd9047601d92708103019408e842d1dee020413693470f921fac93f8cf3194614f490f411d80ca04749a387cd0a2a08e46788cf304a64b5a11cd3470f921fac868939f014a318c9248c70823b08e464d8cef18da4764293811c8473019411c8c71244a31d211cd0d1273e02968f987c90fd64434219853d193d020603290d1010210b477b826d047249fc0524239a4fe3232040c277273e02046308c7b1e1e14f408ec42907be48649754081810217b4052cc751c8e328a040c3b725261f1470e932d25de3ebc63a4065809601d4052922d00ca04748ea8d9f17de2fb4116821b010104760528065023a434465c8c23207a088c12f93a904f64e5a08ec11d00ca0294802925118ca32cc65791f3043b148c973411d80ca029480283b7270244fc6328cad196617cc8f987c525a631f2032c04b014a01945be93a71da102061f4932f1f65019602580a5245a40141db90d10102081c116821b0462019463b8cf5184630846838d0d191e02641f48dfd10463ea425482ad0f8a06ac0cf8dfb243a4b24090823902390196040823100ca012c052922d200a43449a387c90fd61f1440b83b71eee17cc10e9079243a4b04219421d874e4cc428c921e810302940408ec102823bdc13d804b245a4014868821d065e31dc67a8c231842341c6868c8f013248a49cf8dfd09523ea467f87c50f9237ec3f5811923fa04849d28d14865f087404083711ded08760528081200a434410e8c771a0e323c12881ab23e612a4094833321361f1210ed0d1014a401489f881701023b0477b827b04da06cc025922d076e1e2410e8109065e08bc12485f3035640a47be87a50f924bbc254907919090cbe1d3832e843b055c7d980eb254e08745ec4f77876e337c6788cef190a17cc96987c51f5103ae5f18bdf060d020621480a5200a434407583e100e203cc0408c7719ea341c8558ce8975f09ec7bb408181d6012c040808306e309b41289050810310a407580a507c201c40408f7681d710a4207803b00960294916900521a203ac180827b08f6020c99b8f71056a05043898195031a09245d78c771a0e323c91484a906e233fa5d7c3b70be62ebc6368cef043a32125d7d07923e231ac6388c7908da1bd45d751f1876e47cc93987c52092342283ccc9124e63182075c03b21a21e240758c7720ef323c04c8fb1825247cc22a82d11f611e265ed90a304a206ac3c440eb814a103c80283b701d62f646088bdf043b0264094907681d7012c052922d1bfa03ac040821c81d702941fe803b0096020c9cc826d0ac60f143e687a904a240a2052c0eb275a2df40528ef704da0edc86891f1044608b41188cb917de2fb46568cb520e217cc2ca8c7d20f232ca8f8c0eb275a029477b91f127424eca8fcc3bf07e2100c31391f90c494eb6075937b01ad4d365f692a3807e4d32509ca1319154a4e1db90492759404674c8fa8a01b04e47884a0787be1852052c0a50492281c806922304464042817c56f23994046911821b045a012c03a83f9007a3ab4951827f205e020a806ca07014a092411893b10569281e214842d23b203ac214842d26f631946568a07192503ae12880a5814a403477b827f0096021401e8b7d2022488c1f0822301d64ecc0d59292a0233bdc13f826d046247c49d093b300764ed481490590f4a158c3e490a320220f0c826844d18194ed677b827f21a2308c610904ca7673bdc13f8bef17da413282cc03b20b240a2808c40d04623c6c08391f11dee09fc01e8b7d0096434403a90a3209a19847568bc70806178c8088620a01b029480693b1809601d401e83f91d5a10b42078b7d21a209ec13f932f244e413a997c03d07f23ab4111822d04620aa49515227876e300c5f58c0b1846304c9d78be2a01b012c052842d01064cbc0258083014a00f45be90d124460f84103822301d6403465c92271a194036216847b21a2271411183e1276232d4656900d19654ec6103842d081e0edc0d592c91a0632846788ce51916) (ReplayFast.packedGroup 6 0x94c5f64f7784be3cee11192a29e47103480a4f0f850610bc2fc86409def0b2416583bb1f053bb6328866308bd28c6518834f14393ba62068ff70dce188a719c57f1fcd1bf6239846f0b4616a437e4e278e9e1d2c3528705060d1bf671d85431572199437e93529c2316442e091c107b9376e056800d20b9375e2ae85b28a43375c2908dda9b47158c93c4c3ba6064b5c0009289103530e62bf9118975f27148ae858903cd2df61288f88953b0fec2754a078f8a3f8a415d0ff0fd20a5a207c1ab081d1db63e7876c8fbb4cac1e145f1863e4af2280c6e50c45103e04c83330ea61e94207449584a20ccc2074337826a1b64267427ba08e1fe48df411f8d060b8a032c06504f502062f6841b0c6a20a441587a30fa63f2c82e40658a02020481e8065023e040495b83371872020481e811f200a040495b832f00ca0cdc91e8c3b08af11b44b04337810240f40258336823f019464b811f092a02040328456892b0194040822317f6488c81c83ef07fa3e8c66c4457a6f6336208fc06517f6047c22b8b7d199d115e0328bfb023e281c0408223007e40f40328ccf13763f3483a826d063e14f490f87e904aa368a08fc11f175e0ee450384150102088c01f903d0366019414a8bfd17f231a429e84330fd21f9c3f5929f0fc6115c66a842d20e23bdc192831f04da389c6d144578f9e16ec1dc83c901e613bc23685f1094a3fa419783cb092a01242cd84570fba1e741068a9c9b47217c3d192f9203134462b187a91c652ebe1e490450101284e2dd83e081030204280c06517fd09fe12985ef0ada4524219427b80ca434466d4081a1a2019466d806517f602020dfc41b0dea149423685008103020413d81bf16fa0194667427b84f600f45be804b245a367c79d8dcb045a3f24934427b885a41bc83882ed209906fe040811f80ca32046688c970096047c7158083085a050466a84a923ae20243f69248823f00f45be804b04f609fc82782311b960f84791408180ca31a40df8081140e40140328cd5199e26ec88681410fd232043bc809909520ccc08f4081837e0204032900519aa185466840818102019466b41bf80ca32ac12881be932f1e0440646158c2a403a27bc06905de41d20dfc0651956019406b80810096281c20a84f708523f346348cd7192e4d0c0d587a5132e1e443f1859107ba11a429e80f7092e16f42e081be89ef281c20a808100ca335c6678595132e01940258e2b085a335466785950772325c20a92490fd21fbc3f3882f0f9e3ff42f98fdf09ee18ca503c06519a126a61fe83ef1fdd265e13688078be6458481446158fa64a322e3c8cd03722362197c0e508f5020603280810bda0cbc802913f19a2335466783b9221a1f9c8248c80865f02040328cab04a60204301806518d2325c097832e881f06ac8f643778aa22ee2197c13904d227ea040c081200a01946408c69195633542548129066606ac2f9825122b63d62040c06519b2019402580d70462020403480f3271a09b46348cab192e17cc09782d104a23e243d287711dd23202040c0650be6334464b8cab18d2035c04082f105de04bc168825106ee0cbc2148a0686ef01946348c97046204bc17780f706ee10b430a8139138232040318333132d0cbe0328ccf18d2325c07b823119aa11ec236832f04da3e243d287710fa64dfc055432f86ee4e3415c92cb1351035e63480371955020683880650102105466a8c69192e333c64085f307723eba040c9bb07be41d49154065a1a201946108c23065e0194040903d020e03fc02591d516fa434479f9071081e33d46748ca51a0e3844647406581020cbc81b8b7d07c20cbc040903d020e03fc02591d5044600f45be8065076e43442e380d70d360bfc181869717d6307c60584150a7a10cc3f487e720c6126c913842d0a1a03ac93d8c0f0a8630ac3fac2552619171e0d98c1d180e2f9c9a687f10a7a105412485630866207480c40d7865e020481e8107009647545be903920e2103c06b8cdf193633bc64285270149035e1db808100960cbc8ea806516fa171c2f687f5207a03cc11180d7076e0204025832f23aa01945be85c70bda1fd481e80ff0446322429e8255024a0ccc21987e7233e0ddc13681690105035e2f683b70a5649243f487e70fd61f1c3e7921b0fc6320c2368fe90796125c000859101ad1fd664f8c7b266644322e3cce7194633cc68293af19190fa6129908c865f43441978c21184601946888cb9010200f4025926501060fa4868832f009632e40328d1124ca38ac2168d0719ea38743e487eb249232921f4cfc91e750cbe19780811b3e2df4025939b1da10cbe032808116fa0fa49118207065e32bc6798cf11b46337c01d91cc865f02041f49223045a081c5be832f023a2fbc5f68cad192632d483885950ad632cc2e392490fea1faa197c08107d2488c1168065196e307460f9071065d0fa6032808116fa0edc1188f1b020e0fa46578c0b180e33cc66f90710bda387467787c525a632121f4c08104623c6c083806516fa0edc20a83e9196e2fbc5f68cad192617b4838853d196611b47ae8c7c87d3105408e808104623c6c083806516fa307460f8ca319ce41c429e8d05191a0296236814524a612a40928805100e1de43e9937f0231020686880a51842308c040903d00960fa419bd22d175e37f2040d0d10102))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc551886f03e645cc060831f240a25dc16e8649232e0b1415793a31b960e041cd806714f921be06391b103e60fdc8b980c1080e13ac18f920512ee10241ff82dd0c9a193c8cb85bb058a21bc1568df326ae37a2437c0c1018e0f54763819d117e170c4b68959129211fc925896287ab225c2e1886e83e70c7c16e864d0c9245cc06091b1232e48142dd8e6103e64b2c1c0837f0736296c12489eb07aa27845458b4b06a22952545ca930b822a3c11b8a8a95272d3c11b8af893d70c7c16e864d22e603048cb92050b7627ac9d18067170629f66ba882d147205cc53e4a5b94b60abc0338ac493d701742da83bb13d5296e8b9831f05ba19348cb92050b762a8c1eac5b5077644241ea89eb8abe07da0f9d173018a0c7c902919701720b1416e86490c9a49a40f99265154527864f5835306d227842e18a2893d7296c1a889eb0b86299a52dcb530b7e2a4a4fcca5b144a0d4c4fc526583fa4992934c2fb1b962a8c0188025077616ec10092510b612a962e188c695472a8c5528bbea4cb080c0fb526398b232840478cf0a4b722344448481113129265f58133181d27564ea8a49148e13e45294a4989ea13cc52449d593ae275427889dea4a7330c0488c54a237446c65e5251840a39042d79220a4970f4c23c524984b633628e3c31f05be1a1c8d451c583c248128e0c2c51b9507de06291c483e707dc0f94feba38e3fac7f44f2980e2006479491c0a45b4ab47de522b8c2e1bb2913c601081548963538e290cee18828c0c42f0096021c035806d2046038c8c0522384464c023dcc1d1160507ce0f980328ab7156c019436b83560ccc855836b05363eec3dc46c38d861c32823c3b7208d48660fa82909c3701d42178e1aa14f0fd48535057a1ee3e9c70e4df7a21e37dc11f44198be6415a052c419014947c613c8f529cdb2c8c1a18b6295ff192c8f84a8595fe01ec5424d778cbe193422f4bbda1860ae2546ca9f154e2a3453684f51cd92a8e5de8aa10b7a2a8a5dec5c30b822ef26bacd751aee15bc6c54d758ad615b46ba51f18cb6163271ec5d51cf938164e0838526d9157e0fe855f03611e5e0a8826f1c790fa61f487971c0920063c08800a3db217c30850e982b2057c07a50d1807a040c02883df00d53c961c083aa9be30a1c6f84e3d9ed23c9411f4b69894600ec8744b03863a46ba56bc1f516d12b3e162831d060d2b2e1c0819502d929c61b28353160529be5378acb14e213e456b4a6f959e29bc2788a72959f13cc27a8ace96170d141af835716152f368688e3d179a2dc2868c6f321a1400620690008433086499f51d98432496a8bec18d2495367629b8d9c909b40e44264e2f884638ba819c24b22f916ae2be85aa814f19d40534fef807e3fba7fbc03d1fed12d625a9032a3af057c962514b809a4a1a81ac25f228103a6074903498872c146214ea1a03a3a824c6d3091319022e20f808a9e0f050c299844d09463c1c873914b0ff145b6297916ca39b054425485231f413de62c884690e023e542158f78a38301c400c8ff503a2032a8dfc22b22dd45ee0288dfea0a31de47c94e338af238ca2d5c1af0b5641427c5c6e5246e40025cec3fd0c41006600c8f8a97372e6c5ad871d17393d4e8b58f530b2a17b420d8634a2c3128c28d81511f4145763e287cf21e9456e8908caa9ddb408c1454aab95563bb407a5149a1a6334c2288c68a1a71154869513f86fe0e2c0d250d19c7a43445e6c7211799434638c8b6e979b1c9c5e64b6987164802594cccf008a313a589cb1316d20d5c5944b1386be0d945894b77a1a22dda88cc259195543462b5856f196d42f684490f6a0031b948004f61a4061882408c05107b2477403646b58bda498a302c5471ec1155e2ab86050d6a2042847c40d211d42ae199919f0f6a0daa84dc1fd0abe16d2617c24b185d3e86210846d1f4243d221cc43908f541e607283d3206a16d402f806303fa00ca83ac3270cf20c363a186aa85ab067489883af06fe0ad2053c30d014e0b520b0c6910aaa0582555c64926c128765328a610e3e29321aecaab06ba28745078345142128761ab834b1439285e83a8a1681c703840718084a0eb0d2c1b18a22a0a317ec2b050298e6218f2457c4af1f2a22bc3de50239c560e2c0424ed3807e408c0374c1d881a1b9485c4441888203a40504bdf8cf61aaa54aca8d053a2a523c0c7810f563b4a582cbe70ca2198c16282cb160a2f64081803d259e032c09b845e960b2f9c5828bd317be04a45fd9005182241441998f5923ea1dea582c2f505d60be417b8b05066603aa582cc1d00ee44947bb8be717f640a43288663160a41c6081803d08be4b3a814cf77058a0b2c5ef8333160a040c01e9028960b2fb43288663058e0b145ec82d108c61154582506f8a5e1324831c7f920b737ec9c3919e9c3300f470c505185ee0bd417582f9209b12a40754ee388563b8a822c25f044a16040f2503d88c6138a53fc20914fd0b2616482c5008207a281cc07505920b2c1dd917aa06f17e420690b4a05304dc0654ffd8206118a7fbc103259d3fbe16482c50b02416a7f1c065008d2fce25784ea97cf2fcc0498be69fbf0b1c162890b1f970d0c4914fc986b60d245844bf397e62f4c0478be697e701945f94fbb8f2206f21b8ce1d0f9a1ea41298573007617bc0d583709f5f06ac01b90bc9f07) (ReplayFast.packedGroup 6 0x2e406282ab06fe274253ec0c71cc20b5450e8a491fba2524510c333144228a42458a2292930c7c06382d5143a018c16c830d0332006c0ce805f00ce224c4a481f694b701946234a49863e031c16a8a1d00c60b6418680b9018a066400d83a700ce017c4a488930065252606281cb039e06b49af90a31835221e443848b111d0c364449189111a120423f8899061a2242031c31f05be193c05086870cfa19240cc8a1d22e60b5406382c500ce018c02f810b073625246fe82ab0396392c925925b0066221c44b8481111528760cb91aa9403019462c49d1863e4b2c8e092ed0569273e645812d19f50b5600d82d514b606744bd810314b525ee09085f112b1238e62e86e9811e32922f3c31f139d15860d681e685ab0c7c16a856106070c0c17f8c0f025a03aa2b0c31f04621ba490281cf0d0e0b7c16a85610172179c0908199018e15ec02f81e08af70fc420084e48ac30bfc2f381210332031c0ce805f226207dc3a08a4907e2100427542d5863e08c4374868705be48142bd81cf0ac2179c09080c7058a238c6ec82b506fe4b2c0ff81f707e23b7427284eb0dba0b52471c31f04621ba434388e305bd1ba62b0831f058a428c37485e30cfa465c06a8fdd035a38ea374ca890ac304842b0819d0dd2040c2f846e992f61586763856107e2179c2068199063e017c08581f7039609a22b0c121018e158476384eb0802158415785e70242066400d80c7063e0b1427384af00be042c0fb80b914b6072c8e290a3232e154450085e28ac3048418f91af0396274412f81dd1cde1a0c15785e70036031c1628a5b1d8e428c27290a708021afc6ec86e90ac228069328e3a93a339bc2f3819900be1d040fb864522620fe420091890706145c2a845e78242066400d80c7063e01d41ff83f7080e179c8c989d1033a05ac7638a5b09d61a0c8d7817d0e82077412f91310aa2178c37483830a2e197492549d1880e0fdc063812109ca27422f3c1211cc2226c0638199080e0fdc73785e70e82019c16a45e78242139447141998bce066400b801f1cc2380403691b1055e226a4e8cec712f7040c4ac4963994231644bd8c8a8bd30fd49b745e78036031c2f386830cfa1a1c4e891730182258c51c84e7033a296c11885e893eb2ddc66b49638bce27448b980c10c920b1486f89d122e603042f386870cfa1a0c324801b1cc20b144b1839d13e9258e8988a01055e17a44b14a01952625b24b1c06502d6296c4fa837f12c527d66e5902493a3380418f85e70c920b64085839b009e4b2a4e7c5f1033a042a2f3c5e7063e195608182de8bcf0c7c16f89f512760b7400d80c700ca05ac2f38a5b0caa0aac4b1c0651402273c4e84655863e0b7c4fa893b05ba031c2f38a1d044619544b14a5f87b60f5c21385888cab0c7c16e822305be02e406285870caa4b4415a81ff26bd179e18f8a7d0446297c2f38a8991c20ad253ec6ab235a1d0c2734a5f84464d3c16281dd204a17a41ce86aa943b28744fa4a5b9756322a51dc6950d2e1d1250ec31f05ba097c0328223056a38041bf81ff2262307414949f593ea287250fc5810bd1287649d9131063e0b745498fdd143e0dfc1c1801b1476154c50e4a3b9fba0ad40ee85e91a1d28d67798642946728cc51d84bf1469287e18f822305b927d618f82dd0446006c4fa934f183527d618f82c5073a409416f49cf80f631624bdc3330286273a00dc5bb2332006a4b6ca3b143e0d4c4fa49298b5e17e421381f30c8524965308b9513d1238e0818ec691373a4c471892906a2226a437c20300a216d2416c4450d9a19920f9c69707064b2a00dc01b105a07cc43782b503ba0c7c55181cb03b625dc8848925040625e40fb82df03e60b64327801b105a21bc15a81dd22122a8c0638a7d033a492c5cb8ba708fe2ec2492c69903e616ec18f92cb0736017c08588df81724b440fb83bb0b6921be437882d1cc20aac4708aa30d0e24ec46f85c116a22b7c1a88a5e91bf27a45488351151121be416886f11c22a8c343893b11bd23861bf869904024b2a46fc86f055639845708a6106a22d52437c01b03e6398418f8a5b12da21bc34382df0172237c492892703c2017c59f48df863e39840f9801b14b625b4437868705be02e44bd88df11c22a3c0f04a9387363b1a547c05f158d25ee52d823706a2282a4b6c82d003607cc0e581dd12ee25ec52c9109151e006c7308b4f1cde0d545e2486f969e2be411b8ada905b088c0f9401b83e6088c00d44c5905a2e1200dc96d098a07cc00d81cb151621bc547c05f03ed2a2e552898090df21bc53ec31f021527860478c4e803707cc4f0801b0082471a4f0c1f30ac6079c0d6886f13c244c417f935e94b703046f64a55991a049465149eb84aa33624f0c563058a38ec34c8aa292db158c8844963802a38024acc95918c204b46374959825239ca4a4c31f058a0b7c3248dfd035a46a245fc2df0c9e0282437c1f30ac62a8c1cd86992596080415a81db040606b426285bb063e040c92882df0c9e19342d880a11ed513162b181f3018e0c7c00f801700520fdc203819907aa079c12f82ab15461a6443782df1cde192c2758ec7033a0e6c1d384c525964944387897f1a0121be34c81990812101c1fb83ff03e616ec063831f058a0b640818ec709ca13ac3a091310dd20bec32d93590b6507ce18f9205232e)) (q (ReplayFast.packedGroup 6 0x447232ac6030bcf2c1460345e5808e30d22e1cfe317f515861378c2c822b045486d455f811e313227acc63188a023c63644e58d9a3b72262c3f10c4e1632261ccb10496330a1eac3830e210cbe6408cd3025631a2062c03f01890afe1c0837f257501fe111807e83e7011c5c04199998632740498cec832310248b2414d86fe432a0a3c08f1895031610b856080ff00fc00a806c80c32fac5fb80931815017664e8ced011e315200dc06100360c7c02e82fb0752040c00d831f00ba0bec1d4819d12f50186030831f0036017417d83a9032e06740638a4314c2122c5264061863e006c02e82fb075219f432a405d828e16ec8cc8147143a22fc2af801b00fe16ec18f823500c2017403381c70107220c442803280ff051c50e855f00fe0c7c0418687029a4812041c55f143a051c49285bb063e442415f808305ba193402f85b507760662041c55f143a051c15f9109124a16ec0c8838100fe07cc18f808305be179c32685b30b6a109c1e98643080a145c085819d073e3a8c2f440838106051c2dd88bf03220bfc03f81f31cc2031c02f80c4857f0f544bb40c585b20314162882d25a200c484d858920f20f4451a4083828e28742af807f0036031c18f8683235e39bc25f814d057e17a4063801b0abe28740a3831f235e39bc25f807f0d06053415f888701050afe06285bb038e017403384c5110e237a041c07f0322157c45f8a1d028e1a0c18f91af1cde006c25f814d2212249406285bb070207cc730805f25a2020c46f8103006213d483c8a570a22170c546414d8b76075c4928e5d0ab216cc4948e62828f0c7c0a38683029a1cfc355414d8036051c25f8e6f143a157c0c8838105fe01fc0f982c5029a0cbc75780c5063e46bc34180c7057e4aec52d822b22de29342618a4b05aa144423c865d0cbe10fc41d84e50b721bbc2c085e2857f0afc74f91bf14b5130e0bd848b13a50cbe00d8147065e39ba25fc19d0e820eba197c103075d05362af8a1d14c1051e0a681f3028e006c197814d143a031c0a384e70abe06441c0807f03e60c7c085839f097d0cbe0818745075d0afe277832f13a905360a3831f1136419450e855f03220e0417f81f31cc2031c33e919705be076c0e581d1233245bc15f832f13aa053215fc38105fe2194288882d225e017c32f843f227217920a6c4e719f20534416805f14650536261888e828f226c50e855f03220e0403f81f3003639840ce83af0e2e1d0c504831f018e0dcc8328a63029a28944ec8a5d14822964505814713ce019c51b414d86e6298c3378a61144e276c532814712da27a20a3c2bf0d1a07bc18c91b9107e213c3d891a3217e051c0a682711ab925b60e88260913728742af807f0036398444d856313da25b431189f913f6181c66449f9945608dc4fe496d9cc201fc2af8a1d13da0a642af8a1d13f5226e50e855f1cc227e418f92050d0e0b7c0e780c71cc2157c50e889b03220bfc0f9882d00be25b24f6c9ff141a0d4c4f64a0b8cd619c453349dd863207bc10744f594522774505817b1a3512fe52184bf14ce122c52844bf9fba293424584bf13ba29a4505871b09ea352c9068de094d71c9438d8a689417277403d8a0a94b7296c535808d0122364a535cd47012634b252aca5514d9296e6c18d3d011e36da52ac29b14e9292e6c88d81012234aa2f4ca4f1496170c4f244c5898a2e0a2afc55f003606741d7874100fe07cc063831f02423b1c2f48a5b0c8629547e19065081a189a52dc3ef1539157e090807f03e6006c063855f075e3b1c27390a71e821b943218a5584ce295412a8a5b191e3acc63f4a5b84aa049464a8eb3194929262918eaa905b0b6405c80c5058a07dc9688401080646244164a3f947e36240928d6e947f04cc0968d5e944335fc6c780911a51258e9298cec8abf040c4bd430d861a157c68b89630122356a4b1cd17025202446b8455f9ab204a46b4430d861a345c0488135025a3542186c135025a354a181c12d18fd0b561f783f30a25064618f801b07524b2c324865480ff07cc00d8e61018e0c7c1bf88e107524b2c0ce8191032e1a6c34a918b05aa0a24145807f061a0c0c4ea8a2118650c36853863c85ab0c7c00d837f075206440d8c289204e0a2a0ccc31f22e60b740fb864d036105ae0c8939c80c70dfc0ff92ca8037066402f806303320c341fa83f107ee0fbc18f81f700360b7403381cb035a07cc15a837f11c218f403282928037018c16c8e61143a22fc18f830d07de066416286491e7e05ac33e83f707e207dc8e282d50036019c081855f12c522fe18f80b9117d05ae0c8816a92c7178c4b14887910e225a4e8c71f14d525265278a510e32294a186c31f061a0b74327864900c6031c90291b1232e031450e82d50332006c73082c512920e9c71d806500ce017c0b5896322de178c89788e103fa496c98881f7081218824b1c06512c5016e02d842721092526322831f061a0b743278063018e46c40628a1d05aa066400d89491492274451f839b00ce343c8b7912f14b615445f98552947f28fc0314a5b93aa14446844a4980c60e0c51fc10322612746531871914c90c36524830d1293287416a8fdd14c10c3618680c705aa28742458a42861b031c16a8a1d149219147ee894914fa0c7c03182d9061a223c5278a3f13ae1204523869b13a2281403d8a5a93a3) (ReplayFast.packedGroup 6 0x15c465d81e926b620dc4ad88c10fb70c643ed45838b06115c6668d13006200741de8025046246a40348cbb020615cc63c88d9118a11540da8955120e1a24231458388ae33341df801d004a160c118858d00d21a1433c810318f20aec22a819d1279160e012801d1e8a08942c1920b23aa0b7a696c45700ca3332695c2a923f1115e67b8d2b077a0eec6968d0908ea115a696d0050f1b024462f436b866606ac1b582a5053a06f48cf878c9a570eec6754d1b8252346a49ec953127a256a68dc0391451345e00e802522fd24f61de83bb09221214430912f129d2206440891506aa24f260dc42d00ea12dc9134c1781fe01625f9cbf318c5076e0e581db00652d06028804d08f12cf6028936480bb33b464e805d012601946614adfa17a4432095cc8518da04ac6764a3196c20a7457a4a2b94620d0c1ad8a2a95b7097465a4a69894604ac8b649e78a8a393a25ac581096a31cc66b856314d233ec645833313cd29a656d86df0cba16046458333096a31cc0948c1b0afa161460b8dd9081a29a466b91f30f8a37ec7ac84a91a06151481e4adb8b02322c19984b518e604a42be858514d20d0460b8c1b18e602646ec8cd719e22b6c3e287cb1bf61f3c3b98f59022e0f8c25481411a06151459e845518b22b7c3788ea6967b33c466b8c7308aa00e456f86f10a1e109467283e1008a415459e4adfa11e2d0429d8d0e95b747cc66b4a698b0232846788adb0b02498a4a5c527014917ae06792c7019512d62c08cd70afa16142b18cf1096a316420b85eb19f611342978fab078117ae0208c1b182e37640478ca1026e400468785eb0f921fac9188d0d1372306c60b8ee68bd704dc60d83c1088e040c53444b58b0233c456f804b0b02335c60d857d0b0a305c2b18d1719f637642068075076e1fa43f387c70f9e0f141e08001088e252c6868d1b19ca0eec2148fe70816322c25a85eb2092340a68dc5811a1a16141e4913507c2120475c86ad170d252e025840d00ea33c47918e1b19ca0f842088eb9079a1ab4240894a9a2f335c678844d07821f243f58adf95be40148868d0299930bbc16f9112987f127428f91469873104c8fe4bfb97f604cc0978c6e986f2c9c72e863c986b1cfc3544c3395c22b9438f8ad2984f16247dc81e88ab70efc2ad455d8b6a16dc2ae870b0856190a610d19701a130462c5825f0b0d1f961db87e498032144741441b88363d525fdcc63026a3272377c6c10ddd2fd66bf852f1af92fce64b8ca7193649cc6524beda4b200b45c647db97ea084a18bd13d0fb5083e18b820f0f5e029a5ecc17b00f6349a085c10b05fa0eb25e9c0ed27252f1601e8f2897570c8c15783aa974f065c76d4b9786460abc1d44b9586360ea25a9c1f104212d4680e83dc969f19ec35449b59c6a26d25a5c027002e032a59fc69904020c1a593c63d0402190a57cd20321612b7e6508adb812601946634ac7a13616d41df8032958b17e431e45398a724da20b5c0e102d52a9601d85ef04a63caa550c03b2119283601d8a0c953b206c3f08e2e9527297470d4a918ad64bda547cbb5176e1c9c5b04a8d8a921d3a3a4ca8d200118ce3a48632951b30e484e4a8982ae473a53ec209205d29b63098619081529a69678dd9081a4e247eb84ea94bb12c420383fb1c652966297921e94af12bc2a188af09c524be1d48edb125d292e18d832303d129062f782530c1528de1ad890a946b1b6c3708edc94671f2c70f87cd0a2a04d436c84cd0c130fac3044a298132128c22c8fbd0f8a1f2c6fd87731c3e43ca512c4ab1eb127364e6833b13e1287629690fa941b15bc84645098a12450a505c38102d901fe111807f1c0e01c40f18687127527fe27f826d0de6190a4fcc05107be01ba387c7390e1d27b60488d2e93cf3b2477d8f628aaf19bc2ab49dd807e46fa4edd129021527662f782551df1274e74e8084811317e42a68ee30aa5014e7158053056a022410a497b93d20a9451744dd89ba470a354c3270d5125b61c58f9092530e2c94049258cf6474246fc67d23350b8633e832105c103be077911491071b0c738862690cb04ec06647b188da0fac1f285230f62202427d862f221a42241e547b18fda44323c7c7b1009e01343c747b180d601b410f8dfc8f3f105c20a8c5c8cc70e9c302466189b2117a164c5f308361f92114c5e505ee0bd403286630c5a0a4c1648f771e7608a46218249180e2f9c99b879e8593179416482310bce180c33042c98592179a330c6631886301c5fd86610ca20b142c68bed0ae61ec459381b51541198e5fd85e71106308443285e500ca194433182f9180e2f4c2f784170592431423c88df17b20b2c09b907091bf0bac17a82f905ee03ac1db8f87181a12bc2a291f31f2a1f2461387eb245d0b262f786030bca08a47c182c8910730842f2888300ca2fb46038bfb17a6304458285ef0c06094c16490c520ae300244dcfa721ed220e2f2806505ee0bd417582f91eee08a46219327180e2fec5e98c1118020edc20b90f70bde1f4482687b2845317947bb8223045121965f38c0690771e340de482d960a30fa3d8c23916091e7e9868c268e2319a44ee87190f3e211c8dc46ab807e1fc2165c2c5059638622f2d125186e2c1430185e48d1b019c4194229807e08a2164cc170cc219445fd85871e5600e401d8bd917da088c16445c38b86))) (q (q (ReplayFast.packedGroup 6 0x26042de897906230ecc2c586270d0e0abc185c90b06b624d2172c1ef055216ec4c28223003a00bc472894700ce46cc17282af184224d41708a3685cb100c1f886210c0e2612154c1ef0462100c1f882e50c42342c0f7830b05ca26144bc82a911ee0eec1df8e7d07f2100c32080251c56350c1578935263a074451b430b85ca100c1f886211a160b9e54588dc85cb07bc1188985077e0b941578c11126a1a1c51b42e5930a100c1f8862711ba38dc1b2890a83df36944c282bd06220e9c46382e50b761c5c14a840107f2462417386950e861ce4286822909b61acc279897512be22c41bd84f92346214c3cd82bd0e860a5410681b3232e241418583650422235c0f782ab11e513ce27988b28d67038450544f382f625842798c9e85cf0b9c8c4896b12c212144c042e7a3120c444638985057a0b942dd8717052a1cec0328981131621f418c866923721acc070883f108a2b2c427879d09de084417386f890fb0af438b89611302262c459866923721acc1bd84f9268220fa351c35b069223fa188c985057a0b9415c88c70b761c5c14a83bf07761a8c3a38deb126a26044be83110cd246e40f889728d470a544c282bd05ca21f439b869504520efc1de86a30cca100c20088c48cf716ec49a898b06ea19ec2e9897d03e2396c0bc833b116521f61df8985057a0b9435183bd0e96394443e83bf130a0af417286a3077a394448a802511020d3c487890090fb0af4351802506920d6c1b088ff10fa243e8cb893b1e7122f645c835b117905b68a8816c91cb0efc6a948c59c0a1b322c3c6270b0d0b2e16593208ceb0be433a48bf813a305a45bc24d218d0b261dc82c88b87170c11448af80a2297a142c35f14e1037e06f88be84330a1410c489d8cee30d2284c43f0a110a3e1c1828e857b1b3c15e48799b3e3b5a407d3091c4d103e128840e80bf017c98347dd84aa4d2238dcdfb22ed1c3e01c87dc8d1f00ec70a405580aa373233ac2f1264919c62068f8a8b9b049c78345c78a8622ba0e1c257038515de7bb8ee68aab0efc1dd8e3c857b083c4c5871d057a0e0c1d6820f13161c7418d890b069e0cfc49144db804a0fe419291e68377171c46288b9037622da1b4c15118f50af626d89350aaa083c20083f1057a0c840cd84eb033600bc00e819d019a256446f889d10f20cfc1a7887c857b1554107836905ea0e0c1be82bd125619f41a7891086d30da42aa832707550da6107898b073615541938369219a1c3a1b4c55508060fc41fc83bb06d20aac32085cd0c4215541b482af1b5a09a21b4c3690aaa3f746a843698aaa0c9c8cb8369032e2f7c20083f1003a00bc3384369841e15548cb8577067e0da2338c0d109c604f22bbc8e506ca24422aac55501621c946f0819b067e22541aa892286d30da443a835511a10da61b4835310f9155668c80b089cb043403d8c46841f02c4379820f1bc110d60668958857b100c20082ff06fa1392107c0b10e3a1c6c19089571fba0af448786751c6a41d42dd820f12990af6058871b0642255c338871d1c6a41d42dd8947041f26442e980b1130a1a3c359890b12f2231c4be82bd037215540f8820f2312258421a875d101e1b542bb420f9216083c434471b930a1c6c4b5471d89b624d233dc01d004a01b226dc71d13090c8600e83bd005e249433d8bdf09b60c846f6471d8e3a3f7451b44db877a136c71740a992ae02a44854e199c3224d2731cc690252320272ac681077a117a71bc3bf23bd3546018801d1aa207aa719c96b0e56260270cc98b0e4625aa6b7c3bd077635ba303ce1911ba25e43038cd89c5f19ec22f4e19877e19e42c64df382f201ec6244ded8196118a6f0c98113161c644c24dc98e3e26026dbc681077a118a6d6c031003a0c9c9ad4da5803a00940344d9388060fe46bec37f26ad2a2e4bc86071309249e5458978920f065c03442e5803a084e01283bb2441083610982e50419171e2e381b5036e241a38ec0b10e4e0d2438e833f124d35d6240895e932719844ab498f924e0d0c48646618d02198238ec9930e3a263a6b8c2ef1c6d35be28184749ad3075411a45c18b8226026afc6970d763b726aeccbd04ae32aa6adc3bb1b5a16546d24d538cf2162a6a8ce5f03c5352e4c0897d0b8317044634d439b9209e46a14d4787c2251a697c5f304f2165420d4d2d8b9e01b2695c6c11f9534664c289810e4e24d2392c96b130a1c944c04d138ef21e8c13b495b88020fe48c4851692ab07e42dc40b1816233dc46cc8d918be01946668093194d23660478ca68b071a24171445792020d3c48a40b199ba0eec0588d0f08ae333400e80252442088c65d8fa90b062a94689458388ae33342c1806518bd160e3e287cf077633ac61580b11a1e115c1148ccd0806007401283f922d613b468a85910c8248847738d2a8163115c666840307e2007401285831f4632ec01d88d907861f2c3b9823100d203cc0818c7905a202c404c8c9091b3115c66682290b0634b420183f11f4632ec01d8c5f088e113468083bb19d630ac201840107e20efc01583f91faa158c2bf83c51a321f1427187cf0a8a43d42368d088b0716ec22b8ccd1a5a08a4201801d004a0fe41dd8c5f185633ac689858304923d1411880690206040463c803923e611543e287cf09da164446c92771a2a395432048d9806200741de85630ae6) (ReplayFast.packedGroup 6 0x39f2147cd931db108de0c3828f097a08dc33488f7098a0cac11b83f9004a09b471584bd030e0c6446e82670c360ed4130822b1b82353c0488ddc846f061c15782ad11ba481c47b8237124513164c583b18c6225f21aad1ad030d0cae0c391ad13010c6614c8cca85cf00947684263946a098a15ec18701621d040ddc73f12d6122c4c041b1a24e2fda0c3c1b1030e00741de802500d220dc0dd41ef88aa1c3a0ddc187003a00940dd918900d106ee95c81870362466416281ef0e3a1e2c1df83bd0cfa199438b81bb08061004463896112ae11fc4b587370cf61b32109c48112c107be0d88187042606c418d81ef07520bf400d832a8427007401280690202006a107c1f31b5506ee0c388c7130a061c152829b11ee0dfc4e0892303760d5444a41bb830e0a940f7801d004a16320d8c18703de100c01283f903760a944c2890b069e083c14d8923036223da107c187118d06c61be833f067602140d88b27051906ee0c381ef003a00940dd88cb1172083c1b3834f0bad083e0c384c503770b9c4c0821303de0b9c0dd820f130a181c2dd91b9108a1e7418c8187003a00941088d2d03e225f2107c7171a321c9415e820f070635bc4b383b1091221b21d8c19d0761175e43888bb06fa16365d380688a0f011c65e41bb830e07bc20183f10062007431081e90375131645e88ca8657061c6d24213803a061c10942e7830e0cac33c801d004a01b403485d90b1d06ee13582e703763682195c187006200740f4840307e218840f78263030e00c400e81e908060fc431082e7037632da185c403003a00ac01283f9005e0eec5938ac70c790a9646382a51269061e0f7818703ea2614195830b06fe0094485834f12460cec0d844579cfa0ed2185c32b130a0c2c351835f12690e262dd8d4686170e24185898503aa141a154c02507f20aa21c4c38906560c2c3018985030e07d40f78403077e0074012826b05ce13141d985dd0c9208cc035845706fe37f41d444578c0609ac351825b04ba32a21c4c30b0c0607bc1df86510b1a09ac173432b86160cac20183bf05ce075c34384c486570c2c30181ef03a209aa185c40307e20cac310862706160c74832430b87e2100c1958985057a0c2c310838908ad0cae2eb830b130a0af4195831d08af1d1c19f84568d47234c1ad88cc8baf061c0fa81ef0bb5115e351845686170c2c0c381f503de0c8c2ed81ef08060fc413086268617061c0fa81ef08060fc418581d50c4e175c19185db8e862e022ebc3f108060c2c0ea8627130a0af40c381f503de1e2c5c082270bad0c2e4c282bd0bb61e2c20183f10c42061c0f7830a8f171a5434b8746861707d41858031003a07ac5c0831d0bad176e20183f10c42061c0fa81ef0646176c8f28743808e30f42eb45db8646100c1f88621030e07d40f783f9172239fc2ebcc43004a0fe40428047104636ac8b88dc68a0f0b9c185c1d10615136e4c083b592fa16f44bc4187830e0fe42018643097a100c1fc8643131623dc1fc80251c5607bc4be86310a0d0e262ed84da830f061c1c1871d0bae1464382870307120e3c1fc80251c5607bc2aa8743076a23ac47d834911d10ed61dd87c3076a1e2c03d8d3b1a8234742f984a910491e2e45a88a9069222923a1c55507f200947158d671b7234dc6da81510d6622822ebc18707061c743a18946830f100c1fc81870c8207e41df83bb0b6a175c4a346f9811a326a0c3c985057a061c39d88f7097a0c8c1fc80251c5607bc28386f90f16024403d88b303de10041f8917d112a13a418192528f1707bc4be894707f20094715840307e20eec1388d351a66165469e85dd0c4225e469f8573045634c237cc3f9004a38ac359c27904e234da283ccf50a0731740488cca897b0efc1dd8954830f24d40c38555097a0fe40128e2b03de37cc281818310d2019c4a345038bca1a5c1fc80251c56100c1df801d0776312413c8d870c8207e42da85d7230e22aa0c3c555097a0fe40128e2b03de0eec47585031af605e40c385070d65140e4758555097a261415e81ef0a061be2283c8a10a0e23ca281c8ed0e861cdc28188f911e21224033885c8e870eec3a785df07c11be61fc80251c560ef41dd86b31b0211b423a88f08d67060c0bc885d23d222822aac8f7053a24d225ec985057a0fe40128e2b03de0ef41dd84bd0aaa14642a3854908ea1be46268cc5157e494c24e86b28df30eec65f455583de0fe44c282bd0d2e100c1dd874f0aaa190465f82bd0e9e15544be81ef08060fc437c84db0c42331c2ca8d5b0f16370a37cc5e5003a177c3c744bd857a100c1fc8d37097a1d3c2aa86411b7209e447b44bd877636bc0228da7057a0ef428c85470a9211d46da8db308da3fac25e86b391e201ec7d044f38d66218c27988608d671acc279848712a51ace4af848d129d161e359858712be12444b246b390ce21ac24288628ce710041de83f9077611d423c80ed0a2519a60fa91448c0f19cc334890c8b0f1224243896e89e7120c23f88668623256444242e593a638aa154ceed0519083e15e820f132907be17281ef055216ec20183f10622260426d862112f215ac2b78223196d136e20183f1077e239433c81d50b0d0c464c283bb077e07bc15485bb1cfa25f420183f10b7a25e4111831085cb0eec1df81ef055216ec73e840307e2088c4c2897d05ca)) (q (ReplayFast.packedGroup 6 0x8a40538665036606d430d8afe819b00c405880c90152061c16286831abe24d44c5872126762602018c18701921cf401880cd0d06098c0b9816b03020c5438b818306ea08dc1cc817b0375098e2c883bf0b76170426d81d70b1508de3df884102d6060418a818701921c5c350866b057905ce066816b030e02a40b941838192061c399898a819b03240c387331316061c064818301520a9414a83f908061ccc01885910c7a03342aa4183830608dc48541bb8376248a11bc16b06ea060418a81870e2e0eec49181bb07321efc4208389061d06ee0bc83871165060e0b583431215060606481870e7a2602018c0c9030e1cf44c0816b0192061c3998717077e0eec4be898b051e0dd42dd818312160c3c41f884f037600c416382f7124616e435c91b48063061c064890b0e661a640b58403077e0ef41fc86650cfe0d5c46e8343124606047e88643097a00c20ddc16b1a56061a0c1c18701921ccc14785bb02d6262c1ba8699062a1c5c05483bf077a0eec16286830cca1ac436086dd1246060c41f8847109e1d6c37b817b0c5a2f1c2aa41838d4219ac718895682f70e641a38183112a42ec4344031806200740f48699030e02a415c85e504c505ce15287b902fd03260b580c9072a08a40dd40c98192061c1df83bd01621b8c36e82371fbe19940b984e10d2a1a6c0bd82a106b2240c242890c85432264242888c82f724141ac889082e702c415086950d3605cc0bd893c85430a84154869b23ed0aa60c380c90dba1b8c1df83bd1fbe1992150c2370192061c371801d077a00bc2708dec846f061c06486dd0dc60efc1de82c50cca1a6c179869512ba161c20083f1217639d20b6c6bb0cee3eda066c1f5055103260548935019a05b414a8229037602c405482a1030e3b8436080c9046e19cc72a891b08fe246211bc0cd02da0a5411481bb016202a415081871dc21b04064874d0cee0d1c1a18237112903260c38295045206ec05880a90e9a19dc498891f068624141a388912176032433984f282db061c0668295045206ec05882a10d76230c173816d12ad0b9e17380a902760694081813c85cf061c06682950452357c34181bb016202a415086bb1186007401780d303460c420b6c187019a0a541148d5f0d0606ec05882a10d76230c00e8025005e0e3c17387151de205b4069830b06232fec44a430b804a061c35d838f0e2a3bc405492ff02dd05b600e802f062205b409f42e785ce061c06682950452357c34181bb01620a8435d88c30e620074017850b06160e1c195813f01a205cc4c7432b803a00bc188c18b1e390c2e00e802f01a6256444c848111190b9e0c380cd052a08a40dd80b101520a8435d88c30e6224c449c848b125906ee05481871c320cac0dd42a18152061c9848a34819b02a40668934830302a40c385551fa2248a066c0a9030202c49848187019a3f7c51a4237921642ec0648869091a255a066c267015206040589309030e05fc2f28a35019a1a0c37788dd068a248a066c8dd06ae242a064c0c9019906060548181037738cc49a41818e2e02a40c386771ca638620bfc2a311b905ce49e918902e505ee4b7847f12c905ce2458d7482d702a449a410d808e3342054c18708060fc41df8031003a00ac1fc817b02d605cc17e82ff05ea0e040bf80a904c2099c30d8fd30616068400d81e90206019c18840a982f605ac0548187021a12fc0c084d912ad060672a801d005e10d4444410d82e605fc1be8381004a0fe4811816b02f602a40c383bd034204343408ffc82ff05ec200817306fa0e0c1c083f905da0bec17a82ff05fa05ac0c383bd07760ebc3a081bb146a144c2ed847d04aa234443a8a6f11ae06046b0410d911222b448c88d509ca04344778c7f1cfe0a84460417382d60074012892f0152255c0b982e7030e00740bd8025005e0eec08180cb00d246c411583e082e736dc0c3416b830e08dc3a0839d074e1cd400e817b015200940b58b9700d225ac20083f90776255c4c5889510b60604286896109e2327a0b5c295030e08dc3a08229074e1cd40bd80a908020fe41dd83551122254c46b8681076205fc0b9886702d622c21d8c3bf077a2fac1a886650d82247a1aac295030e08dc11483a702f60d5444a416b90b614340b5435583022fac51a8ca304aa237211bc30b016208dc1aa8dc912d508de14a8229030e08dc3408d5f13150cae33b8d5e8633061c1de8660861702a40c382bd877a264a0bdc187077a05ec11bc0a912ad06ee17f82f5146a099a0bdc68109c2117a066c3bd09c21192054c237040e007401280a9030e033485d8068819b061c0548e6f088e007401780cd021703fc00d40a9803a111c017817b01a6042c2bd8895015225ac2608c6e82f705ec0dd8197027106ee11b82071b4905ee0c3810b03760074017844701a2065c1928645075a0e0c4ad838306fe0bec1fc8025010a042c1df83bb11ee22cc6c9898b12d605ec2dc83b11b362f62085c1870216066c26f813a8217111c0c3801d005e042c73782bd019a0bf400d410b803a08dc1038447004a00bc0698069030e1d04192819d021506d648581b511b9029e05387af04190af67378741003a00bc8608e21033a0332157c3bf077a352c4938699051e19fc72b428f877e0eec18585b0846f100c1df83f907760af438b88c7046e0a3c15686410462) (q (ReplayFast.packedGroup 6 0x38ec07080ff0f7a318c7658c9e87f310441f8c6d50c1a14548ff43bd99420eee7958e23000a206c712818104890ed664b8371192502061098c970c063f8c624841117ce32942f6811d19260ed41248279010216443fa8ca707760aac1de83bf8302090a1dec5ed0f5238943d187ef103620a4219860d0c6e146497e43bb803a088c01f8beb11ea0ae41ce83a31e663dfc7258e3b01fe44a463181a923e61e8482e43b5844600fc6528beb17ce0ad415d837f0fea329c1d18f7f07630a4c180801b2225084e301817c83e336746cc40c38186325a09cd02302d20212061c01d0272328c01f80c318c600e40f8825f04460ec46528213081a30747e78ab5194e158c1e287c90fd60aec61c8e6f193e078c01490368427030c10943b180ca3124022821322ae34bc650439984f217cc20d41f1818600fc5f58be707120e648c081f10427084c631439998c6084c2068c6317e63b2c372900d193d084e64e8d1b18f5030e061825f0446084c206915719420e6455a82bb056a227413e83e102d50e6610991571942097c01f8ca5175e16541f08b848427088c12f8beb17ce327410982bb056a0a0481283e1070f088c12f803f0b02411491c810b1efd084e0328c49082232940628ca122d61f4c3f59168818b088c032825f0b02428415a80c51c05030e01f8beb17ce32541098389018632948c081f19fca0f82061c41106221ea43d187ef1052490c0f8804b081a3e64918910d194e327c372908f01863c42188c8b718f5084e64a8beb17ce0e2403a804b049a084c652842f010e408c0428311028231ec763813b058f0ccc4e64213849a327463d8ec7055107c62ca8ca08273325c10981f1003a328c6498c6300ca0b446248045058e103409c8ca10ade3ea47d287cd0f9232943ca87eb070e307485c88d90dce30e41718c9f121240da1c3c2491f5d04e600e80651892318c118838723e61f143e790f7193e40dc63d81391c0a04a474a4387992601946248c63194a0ba68f987cd0f520b861288f6e858f324c0328c4918c60b445fd8c9d08b23ef438787c50f9e43d45fd813f1926318c1688461142a12248cb8a448427325c0f88be7192a2fac6518c9304ae084c1c482c7059e06ac1c342c7992a084c6498c6305a2095c65282c719422fcc37282610c462ac42bf82e285bb455486b42cf803a103470d8a5d04c242a2109cc9318c60b4401d8257082204fc5fd8c9d08b23ef43e687c50f961e543e78773016600340038e0d1c2e06f41e78ca10ac6081c2c885e305c2118450a41f1992e007416e82131946324c0328c4903e209241678ca505d232847d487c50f9e0cd481b90f7193d0cd61f0894485d301946248beb17ce0b4c64f91cd18f50b4e00e82310bf200f481b842b003e00a403480ff020e4d2c7209366859f06ac022803b08220ee420c8f6f0be61e943d587e50ea6044c63d41f180ca3124022803b081a2f945f483b9073232947d68563078a1f343e287950f521f3c27690f504a206ac5508e170ea2081c0f882cf05a6037421b82b504da08fc19a82e8873300740328c49008a00ec2068beb17ce3e946508231056a4ddc136856314ba0f143e287c90ebe1f3c3f5910f21ea43dc918814108d2327c46c89a90a86143a16ecc971926327401d8411046f113486c91688427098464982dd04a201841c48c97046e325420681ab17ce0e1c1cc821319490e6681982710f5241643f785632462140446c42139f5a15e410942dd84c2324c12882dc871332540488c4885bb31ec763813b066627c41a08e4513820df432589fd05da27cc16e835b13dd0e1e7068ca086f7415421943759c4a1f3c7c4929509d90dae87883c0822b00ec129811486ab128c01d82c2868f1f148f9432b8f021f92190d395116d0c664ec85150fde45a218ac4a325390c4600e804b20fa413a187c6cb06810c2e007924685cf00dc168836a8593128c16142c7807629f2161c44d0a5e439a160c7e90f4640ca15ec4430c710abe3b880ae855317cc25183330f020b22152c5f9085e3c3c5c885a104250a861288fae851f1b5c88041f983f240d2131c4af214908de0238d8a842700742fc842f00ea10345498fd4840b1b6430688211b79080e32784b883fb0b4465741f9885e17e4822828304be089432182b30d761cd473241bb85820b0c3a841b583f2174472e41878d0a3c5208ac5ef035638743e687c50f521d5408a8750830704943ee40b5816a36a422a8d58816b11342288d54815f02d400180ae83030ccc63d417f863a075c902417d9936325c64a80911fc631220bdc01d03fa080c0194173803a0e349be416ba212397454b40cd877212747a140c982a214947d040b1809e0812054c4850865029e01d8c6480630bc4780402f85e60bfc1d5402ba0ce38e4926402586f613e48d1401d815224d40c380a70192260406685bb006202c4054801d0056009401783bb0e42262c6af82eb05ee08a45638295054a05fc6b484da819b16ec1df83bb0ca219fc22b82ae8193029c2dd80310192061c00e802502fa345c03540a7815224d406480310162029c4c08721131603344ab8d6f0425033618c80c8814f03344858031019202a40c3832102fa255c434816b12f2251c4c882a5118e06e4053416b830e03240be886900620c844ab86770d2a033448580a9077e0ef472f82a5118e) (ReplayFast.packedGroup 6 0xec1188f170042040c01e8c0f1e3206ac12883331ee209b411f87a50f921f4c1e190f5088e12042418c21135d0d1e2fc840d026e0ef47fa816f0742067a0b0c375054a08c4022841d0c5a1f7409e895908c21f9401c834718fa2f74643845505a209440d58fbd0586278c70b87c50942127c2ba87cf02c20f3a1a3c0450772026441b8347196120de22c8a42868f00e41a347e598ca31bc1aa8c608fbb0dd41e482311c0a0a9404780810c062c142fc840d0fba1fd441b87e5239a32ca41bcc891047226c8f947f584623cd421583bd1722007c00b80291e8a01a40808dfd269639023f2c099007201141dc834783561d441a347dd98c20ccc8e68c7112420ef22ecc89b07850dd61528091195201dc88d803b18fe0dd492982c986060b221bac2a50792023c04080910bb2319c08185f9081a04dc1ba8e9b077a279c8d88b4a8c0345748f945d9854a024403b911b19520f24047808118fe346c4b1837523ae3a5c4e0826104a22ada1bac2a5012231fc1b4d1cd19890c2601e9362854b011430082a5195e326c6768cd100760944099844d06d23fac1e183eb19de1f143e583751c3e1c0429c8cf6854b334430082a5195e33b42ec80a30076302c0b882950452011420e85bb077208c47b6803d0206025c79a8f7f0f8a1da418481ab0f9e1dd43cd875121ea0f3c06e8b5301fa267a300c601054a0a5411485d91816326c1698cef12963212300c2a50bb2302c300867d19dd1e3e1998c848c030a54114813718161d2406445d980ee12fe3008c84854b01dc88d82a5008a10742ec842b12c632bc642844d0076128c09683c321ce1f1429887cf19ee12fc1e746f99a3632122ecc2a500ee446c03b804512c633bc642812d1fd50a9615285cf8df23302152c077224a06c42e782a5026e1d243b645cf881a01dc89281b10bf210ac1de91d70a8a005c130878f183a18942e785d90eca35c449f8cf6854b31b403b82a522351db60648cee854b33bc01c8caf190a0b4404c812908aa43dc3b680b28193321467b84a9019107e615281f88f8737f40394601877232bc6368c53006e026419981ab04a21802001c7f90006454a3dfcc85180e302c1e485f9081a0ef48ed813723ae117422d8e9b13821b7c19989170cca17fc1f047b9825a321237dc6fb0e891ece6038c0b25b2314c87b8cee86d31134839414b82960da22c3cfe5059d12f62c384bc8f5f32140a88cee8973027c25c46bb8d761ccc37547658c8239dc14445ad8eca3c7a101c3bf04061baa02ac1af008201d402a92d103d207dc05d80bd0b61072e425842f1722010403a80550f5e072c16b801d03ee02ec04f809d017a16c433290410b5a392a3d7c1e90f56426c81447ab83d2426c55147a198ce31a43ceca7f18c91d9617d8e5d1ced1d6e1268c4c8eaf09346604755820643723a1c25f044600fc2bb922105e6402232bd2d90ca64b6420d90050cae12e223cc10308f11cf622e903e8e6f0a040b24725889a15ac1e045a7a3ae0e9c98482630f7a3c240ac86a5269648042d38df48c93097c2fc8577044619243298b91212a1bac8f74513881a144a38ec12906663d622e3c40b0a8a40148eb85c7188e270437783330a76247238dcc5718264b62387c66d0dc21302377cc5f18564b6236ecc0f181a4b6462a46cd8252311a365c53b1a0112de2fe84b68d8304dc80046bda4e631c22e8c5f324c10ff62a48fc30ba20ff40c58ec08d73085c411417b82f62b1a358cc5718aa098c62f44c589421312351cc4f200a3352350c06518b91a4e86190948d230e3c6f84687813204a405946838d06313a342c54719b91a0e14a822917fe3aec66d467d826e0b2c4f3467b889a34e2339c261183911e613187bd026e4e240ac84788cd71ec490e44bf8e0212fa334c6db0e8d198625586468ca346ec23a84b109c5056e0ad92ba8c8b180c58282ce8c531c2c32140bf84a602fa304c5f90c52106a303c59503b5180602285db0bef1d5c1f591588bbb1c6c3f345db825202640d583330ea61dec7ac45d782860ccc092811a8ba31b9451d87488b83040c82f91ca8b6349b483d455788d6155a2d0d0030466367a2c3c42b0b0d12de25b8212855304b4154458d871e41fa2c5c50d1459018e011804d00c6078a2c3c4b70c02084a2bfc005212d15ee36c860909b50bfe18282ff02ca3afa167c42f0bf20a945c882ce8af315042958d088aab125462345138bf23f02286c393072e3332285c4af085a084a279c7951f5d103e01b840e89e320c479e44dd80960b9226dc6d91d850f2e3488693079513162fb87b2898310ac1df84bc897f164456244bd88562e4470982128103020464c439981e6483a0edc0450731007600e81da8917007460d4485803a29b223fc01d09b911f600e8f8e88cb00744b6445f803a4df2077c01d01dd115e00e89da829b00740a64435803a44a20fbc01d03ed106e00e8e1a8817007481b405f803a017a0f0c01d03c1100e00e923c880300747f343f9803a3ab21dfc01d0d790ef600e90b4876b00746f74213803a102a05bc01d016d074e00e81d28067007401940c38e021532040c0c3192e17bc12a83bd0186325c1098081076a180c7f18c490bde095420883f9194e0c6464e840104da0efc3d287a90fa61d9487b910f2132327a200c223007e2fac5f382b9073a0e8c7998f7f23b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2400985f902a5113e2158b910436372c2158281089d127e081803d0596067c232858d1f8d120667d8cb1249e334a0a9c103007a0a5411483c90c5a0f8476880710032013c026822d1fea048409b8153077a10ac5c88dcb2696113e2ae8e76877b33546598ea919f22da464441538822040c1dc91cd21ee11b429187d10faa1f4c3fd88090fd62f745f08c87093a131487f91e1215e13ec2fa814102a6324437b8f7510a604841de8f848893242420543bd889e112432342e79e8a0b6a009c01305ce0022195c0b3091a02aa173c0491402312c622823b189d004e02480090026398c1738c8b06563182173c12918ca31cc2b78251066606ac9648e17040e0d9c7028b57156e186c5a640138772012402282e7068e004c640832b98fa08ee2b782d104a2463a009c04905ce02640098249077a32ac01c8d1b066632c42068fad2172158c72283c512421f142058dfb1d1632ca009c099077a32ac01c8d1b066632c40098cb30816475c4e089208027011420e83b9095237e4745832b0476004a1dec0450772036a1a3ccb501b6322a173cc6118ca31cc634856f0076094419983c50f9a1f143d48dfb05934b7403d811a838700dc16881c30f2602ca054c6d71e0a42ba004c04905ce446c20882c918b2312c62682091f5215bc12b87cd0f8a1f2470687590f9e1fac00485cb01520f32164c04905ce446c1648411079202446548cc700763efc3e287c90f9e1fac87a84ed0b220d1c9298abf085642bc8308ccc868f01241e483e1157e3b4400f840a85930b9c024834718b2312c62682c918890d1e1dc8045012232a463380db18fd0c96677916119090b9e88d804919820b4e65782cd94fe33c2164c20904ae0b4434742c7859231fa152c61f077e399207cc72114c9026e12582e6809301242c0822b1fde428c04d825f2702428415a8281070d026e024822b0b02428c7f7809b079203e41ba842f010e3f940258e2b1f320214811892910f20c942308bfb027e08464bd8161816a290a07cc0490456026c7f7858121464b6488d803f0bfe17e407c81031e2e44b416c8c53188e10440b09253037b128c297844d025a43b20b0c40d026e18849c48fd681f30124115809b1fde160485192d92236314c6238c4523e610443e587c91c3e1fac53486dd0a2648bc62f4049813605840328049188d0296226803b026614e47c290e718be315c1f58ee304da2df2024c1610136019415283c9009202046278c4b00760294945805c814b0a941e480490102058404d806501f214f45eb829504520b4c0528c5681f30a9404d816107920124040806509ea313c7238c4680930a940b0809b0c5a1a0c1188f3502e2104403282950b7618b4625809503561da412888150f360124622803d02063c5c010801f009a312c01d8c47068e3154251812d0585012601d82d123e6385c3e687c50f2a1f3c0de859f079e012472480f904210a960b080650136314a0b0c2a501360f240b0813b1d8e0dd4217804b010a09840a082cd0102024c63f8ca904a20b1a166c2611d8e04ec1664375989a0dd46294161854a058403a842f059e012c17c82f5010a102c0b4416181360f24626816106eb024c0404355807608da152c2a50822026c2fc83bd06ea06c488d848112c6312c623812d06a912060818603160a103409b87491896317c01d853b08661fa43e383c3078a111c2b191cb019e2c0c31043bd877a04f44ac84811aba09844fd4481877a256409e82a504c227ec23084c3106e1f921dec2a50136191488d8c451896311c88b80391f610a9604d85f9054a314c1bac03d00ea10bc0258ec117220fe45448d9e854b0a944ac813d04c20b363ab89fa854b026c0b0cc07059e314a04dc09b0b0208ac7f790a302c2097c9c090a1056a0dfc1c3416182c2024404d8077223631fc11583c9011e02048e68cc50b020ccc1528c671e2e007c00a840b0492494c18184a3089a41ba152c09b01220ccc03b911b04560f240478081239a3314215858121463fbc022841d0bf200e48f981290132346c3e287cb12c61f3c3b9840d1fb2151482a86211c8a24720b0c09b00ee08ac2e7858121463fbc2ff85f902c23c5c00f912d002a013c02682cd05b20b5c1248307054a3304642896304de458409690ab19de0e5425e815f19ee0fcc42142a58bf2103428983bd0ed9058603b911b18da00e40b08959190a28a44b14161813608ac01f85810bf2103428986210eda1b9c1de801f00523e6482181e882ab09b4743409b86ea0a9404d815481b700dc06d41558792023c0408603160a01141dc823119562ffc64091cd035609441998cd502aa040c78b867d1e32334c7b884a3025a14bc136905b1bee1fe40a084cb034a1b5c3424155995631a406b80db83560ccc12885db013217da04dc2a507920dd404780810c062c14022841d00ee0ee42fc82311e6a0584051803d02063c5c010801f009a0d1c2408c7d17c6321c01d8f1904a206ac2268f71078609b43e687c50f521d7c3e78751047e01f487a90f701b610dc198815501361e0a240c3c9011e0204081803d04623cd42408bef19623dfc2518333025a1134297822f09920924831448184620f2404780811e2e040c7028045083a00ec24084a3093e10ac5c88f191ee209b422682c3078604843e2819f0ebe4c1224fc4a30076473479082c28903) (ReplayFast.packedGroup 6 0x3ea43e487eb0f9a1e542b781490c062c140aa80590136086c61c8c5680f301240a480790ce6431488d89b9082e02446548ccd00764d447df40798092180c582814900b243140aa841700a202ac1db8257196a322c63991f302520d1c128833300f1016621380510bf2102c8eb8027002e00a413a810102b2016213acf451722372c9b3934b24a1095e02490c50c062c140a481550136095c11fc23f1965095e01d856f1f7e1f343e487950fd648bc10d409b8a26152437283a701361d3c17886790d59086e1508c788137144c2a486e5074e026c3a7816f0cf2163c7b940ab995631a416880ab19aa102c224801705cd02ae64084170a4605440554155884e17e45c88051007a040c09b8f171e8a086c7fa8027005a027424f40ab990212a46558c6901ae398c168809920561dec3bc8771100a02cc055848309f905260a48049218a109c172911b02aa312c6588c7d1976105c09684a30a6a43ba0aac27518b2313462a8c47041214bc12b84a302a90b962fc911b064a0b94380863d0b220dd46258cb118fa105c0de437580760dd462c8c4d0ade082442b437586ea00ec04882c6864b0c941058c4a864b104c01d8325046e3152192c32506eb02446614325807612740488303058509d64dc84171f5202443e48cc3199a1fac857426f8122315a105c091195105260a4804904160f8c20984171896315c62a844d0a5e00ec8a386cf0dae198c62f420b84de431402882751e2e081c2408355041509d64ac87e5007209d46588a2918f90b9679083bc84eb00ec8698355078633ec63787cd0ade13ca137c251041632c211fcecb18c9082e1698c7c82ab00ec22682c3228e273c1b3868e829301246278cab04a2334c2978417084e17e40a48cd51902128c09680a919ba3b8c331826d0d9e4b7487e41498a5e105c65585f9093a3204096815103560ccc7b4877f0ef21ea440289ff047d0126004805300120a5411481490416337c2fc840d0fea01241188c0318a2333c656803b04de040c09b8f2d1e2e0b2c0cf844700863dc40a08155078509be12883b718d6320c8f981290666036c03cc7c500f2467a105c009199e3394656856f035609446908e17040e0b443aa8c6a8293002466f8ccf19c20b4c64140dd9cba18fa029ccdf18a2024465f40498826105c6a240139722014a004c01301ba10bc0048049079200fc0328403009601841054013829209bc024801284df0374217804b204602140a48009079202040498603160a021c03a8049198e01846548cbd1f521f146fd826f081631fc6628169205a0bc46338235061109be00483c9010205240498cbd195201246638fa90f8a37ec06e804b085e02140a0805d04de00f43d08f9318fd09be00481490792012406e804b00c210bc3018b0504170f8417241bb8096408c17880e3046a3dfa0a4c06501bb002402483c901ba0524137825f04460ad415d8c0b00c7088c01f806282930374004803f00920f24040808f06ea2f5c12f8223056a0aec031c063267103760a48c5300120524657804924c6334464d81bb014603720ddc4bf029300241e48081011e104402492631896313c01d91671f7d03767d487c50f9e13b42cc90f5083a0f2c01d8045077206ec6fd87cd0f5209440d585d725921d44105843701ba424413a8331029237da137c5cf06e908ee7d58fa881370a04381839d17790026004823b0136100c60592d8813708ec00483e718da314c04d8325198209bc01f8049079232141998129013237e4677840b23ae007c4e0922111ce085c14443e7801208ec629809b064a33041378045083a32143df8cef0f6605443ec876700f9026e004823b18a61924660826f12c60f9c67b8c850666026a1f3c0090c9208ec6608c532236258c37c8c6d049a040c1378c85066604b41f38cef0403151c10043e79bf200343cb423b801208ec2178603160a0da696c86970d322b1211dc603160a00241e4823b081a0da404883e72222113c2e391da889f08ec192800906d202441f3875b2222040c09b803f271201241e48c5708ea0f845e28ac087cf0da40248009012208ec192911b0c062c141e48c4707ce1c6c20583e10b8e11544a043e78c062c1425483e70dde30e43f487790e390f9e09480390a26158c1e287c5066637ec7ac436984760c9463f83e718ce040c1b4840b0a8a475c10089e71c1e0eaa1b4c36918990f9e11d832518fe04a488d803901323134022804908220f241f091f3239a1f143e58cc50f9e1dcc205854520aa250a192c00900920f243a182230ea908ee004864924a6446c11d8091188e0b4e096800284770024324911b24a608b663f83030005080621585f91dc61c045628201227e0a22001c4a3089a14bc16180030991054e22c90e48137093409683e725ba1ed2009ccc105a63342004c013001210bc76081411eb6270402483c901360f84908409b84c210bc0258e2b04da054c116809b195631f4914803902520ccc1268cb113e2467c2068a070c11026e12b81ab0136398c094823a8137095c0d5809b190208ee7068c8a845b31a43ce8c7282a732a46638cbd0476319a009c065001301242fc80090026054c081803d052a08a41e483e11da201c400c804d045a113c6298ff5026e0c9467641538026040c00483c90092054c6278a01189615bc12881ab1a42081c86e41538092)) (q (ReplayFast.packedGroup 6 0x2c1421385f917220104192805101ea0d1e04e8f0b01fe485c07843258c062c1421385f91722012402081e9005a06b40208347171a0c921a3d217171a0c1a167c7b919d90386024864902760d1c16780e0868f109c17242cf859e012412f836b068e188a1b5c95d1cde44ea070c2cf17f60dac21385f917220a54114804904be16ac1de8585007e01441118cc903c6128425f83070986038407283dd08c20ad431d89c107c615344ea8cee89873d4402444bf8092088c028803f1e251286024849f8446427a1dec04904be088c0f242cf884e0b94024804106d6109c2fc8b91052a08a412f83bd059e127c16b8f03138240740f0919510f621cc1a2887f1c421cd48ce8b270649127e024825f052a08a421385f917220ef402080cb17da444c80f42cf8092097c14a8229084e17e45c883bd00820dac7e7923907ee3c0c032901d06ce3dac019816702ca038416785b10cea485c4de81c706ea33c21b5c0490c920daa240d23301e111d601481e2889f1c042a3874c88931a04919443797722ed43908b6087cf04b464843cb850241fc38187c086eb27a49668a6086d7401c14a82290092097c2d584270bf23b1c09d82e513820dac1ba8585079600fc028822308c20f8c7f881e310a24ca473490210566224c25e81e107e611042d283c887c7109c2fc8b91005a00a425e83f30c321c1c40543cb80920dd42c2836b084e0b944e0813b1d8e097c1f18ec7027627041e543e39cd229242a68a2d14460d144fb43cb9492153450b89f686eb0dac1ba43c9884e18f41e9851686eb012412f8623044648ea1b5c049084e401c172813b1d8e17e45c882950452097c020836b077a0dd41e4805104462fb445f8367064a4d2c0148f4c8793012412f82950452109c2fc8b9105ca0ef4020885102ca407418084730cea038490b82cf10ca07844de88971116122442c437582ce0dd21dec041004200b404e821503c60b5c183934b1e990dd614a822917da0d9c524854d111d0dae0248041084e0b9409d85f917220a54114825f1f9e48e41fb901d06d63dac0198367060e038490b81c700d10dae04e8f3686cf01047b5832485cb012412f82e4864b0c1c785914a850b0c945598285162e0d2c59d436586ce0d94591835716c50d961b2835f16210d9e5578ad506b62aea1a3c25f0b0a075c73482ba867b44cc8a88ed4864b0e445858ab285cb0a0483f8383056d0b3e21385f917220b3c140858c859f480480e8ede83e348540f842cd9aae04a46b342c7889a0daa161c33f23420cf2125c5f910963bf20ddc13502a5001e003807c82371ff463f40a988d213ea052c4a3025a02a2024c0a5195e046c86280a5009206ec16680a519a106ee0328cc0823702940048cde814b01240dd80a50c062c1403a923500960194217811a814b02940248169195632c463e9245200a32cc14b87e90ff6165a0ddc009014a32b20b4c0651951046e7608f230a120b3a052c11b218a01240328075014a05c41258169081601749208fa90f96387c049908318fd05a612580a50092046c86280652482180c5828fa901261f146fd8171246a43140258065085e31fc662902d18ce021c0429023007a06ec0b4424b814a01240e0c0930381029608d90c50092019412590051942029464b424b82364314024806504960b0c16380a519410b1e91a90c50c062c140258065085e01d47608157058e29fc1728cfa858f331c6628cc31f521f243f58c390ce63332161d0c5058e12ec01d8a7f1a06322c25489cf05850b1e01d8065058d092e3018b050496325c91a804b00ca10bc03a8ec102ae334c172cf23096211dc167c40d0bf243247e982612171092e0e08c97085e092c64080770d46177414b41c180ca32f208dc0090092070408d8080838300240248ccf200a180c58280651806338c65f8c8303820b3c2d08ce10ffe31aa0e0ca7f19c905de0498cbe8237024c0328cbe814b29fc64a405999e21a7c67b40498382046c02c82e5014a43140248325195e102c6788c53190a15bc0a189772406102c1a0833304a2233c451861b1d1e419447e817704c63002192c0a5195e012402c80a5023607048629263190a33bc7f0877b0f923ea2172c0a519da070408d80a5195e321401d928a84eb173c62941c1814a334208dc0491936029613a811b00b20294862804918b2312c623856f05ca070420542e5989631647d487c51bf631247f08c5684eb313c08dc27500b2029486280490236023c2058c7b192632842b781c192ee480c1a08e90823709d402c80a5218a01240b3808f18f6324c6508c9f007615bc0a58fbf0f9a1f143e487950f5237ec3f58c39194e307428986e50492480c1a081ab066629e40e08367023509d60478274814b0b9462a832500b20d1c29b90c518b2312c7d487cb1c3e1f343d485f901490d1e172804918910c9662782e5811e0b92173ccb31f52340a172c04904ea327420b8355192509d60248c9684af15042958dd284370ebc2a8858a82ab0024029414984a232b2055c08f18a10166024800919be314404780808093016402490c500a232bc6788cd10ade06ac12892c91c2e081c1688f1718d9026e62c8c4b189e315c62f803b00f315bc8f58c3880b301e40a48049218a31646258c4f0ade3ea43e6875900b219cc6268c5f04123d2a02cc049218a01e462c8c4b189e) (ReplayFast.packedGroup 6 0x74c21384830509074e0ea8f17027503c6024801d084e00fc2c285eb020603c42fc808281e317e430d848301bf3b1c1b540c38e9e030c3a3408988e203c2041c48306b901ae38c8bb880830c241ad401d808204f4028804100920074311806b01ca2572035c01d0092038403584270bf20224113848306ba13141d7401d80a2012401f80410bf2020c07281d112ba01a406f801c81070124028803f00d6010407084270bf20224113808308ca256424181d310ee21ec1a1887e83a7187c02481c5084e074c80a8443040602843c480e7086a067c13a4089884e014404e8049007e01ac02080e100d20224716836706e9039601f8227063e01a2041c3af07e62eaa035c0e1084e01242fc8b9100d600fc02884c9042e019c76f884d01ca13cc04191251d5d020e03580e10082012401f84c90652019c0288edf09e60fdc370895d0b1e113c4c1813d0bf2109c36d8049007e0b0c028895906ba071404143f78bf21884311860507ee260c0e944f3909a09d2264c049007e01ac21385f91722010407086ab011204042648eaf00364a12264c041027a012401f84270bf22e44070804100d602241b384c90dc2163c1bac95906ea0f9a264c0510d56109c2fc8b910c0a119446f801d0e8e260c381805b1bf911962fc842702c32564241836a81132fec09f808912f602c6018938a811311840b0406b884e17e45c8804101c2012403586e1007e01440348227042e02241b3813d01621194742873520fd119637085f90162069c742873320fd02262fc842700d6012401f805100d2089c5c880e101121cd426483a8811309d410b822700a2109c0428fcd2046100c81d80f515ae15346f1863b218501ae21385f91722010407080490cda188431183f7007e0144034806b044e085c0e9808906ce1d941e48465027a0682232c5f90092089c10b87650792119409e819e817b02f41a7cb39162a0d3c5b744658e7639fc32143c98716271a044c049038a01440e9803f1dee085c11384270bf202241e48465172e1ce4264c37f0c8511962fc8b9100921d2c381827501ea039c04243c98e9e1d143818b968113109c2fc8b91011215342328701079113161f983aa898731cc09a8cfa897f14d42948cf889070cfc8d089c08893068479281a687c727945288a4f14a617a43888a0486b735cc4f88345849a3332184c78d199904464a48a6b13a2299a060c0511e2d02ee4dd8274813b1a6c32c4041809201042fc809d00a20d6c78b80c101760c22060c35b0bf2109c060838b0206038417683f3034a014478b809d00920d1417a8449022226442a584bf061e0f8c241869f16d9120e34f8b2b06862d521f1cccd19ee024437741118bf2109c73b83d305ea2e4402485ab0e06190c1c28111137e46cc33b80bd07c6130c1a78b5d1366120c5af44c3934e2c342418b0e87c72ccc4d58483166904461f1809f0902074c08889a315c212245664481924224cc1a18908889317e421380c107160384028809d1be204841f3d11b0007000c67843e38cd23f143a3434580a23b4409d41eb86662ce2060c051009202742fc804103d602ec060830900d107ae02480e10bf20d6c0f582a38082109c5c8836700a23c5c76882170eca0f4c8a580f515563fda0f5c0490082109c2fc8b9106b60d9c04e89c100a203840c68f172566085c1448765138e07aa14ec29d05460a64577429d95520a7455e41eb87c6074c1f381eb06960d1458a41eb83d62ce21f3c1eb15790f8e4908e9712660a7447a4003871236ec0018d6a8713024462c4367a0724b621adc13b01390d5e1ab8e6d16910d5e1ab835b069e2cda1abcb0706922c421a3caeb15ee0d3c573427584ea0c961c482c58126157a00ec6210c460fdc00e411182222c541a58b38810f021c7d941eb82222ac41a18ab682230d5c1a28b08817302e405ecfc9165a0d0c5ab40b996da16f45b5409d884e17e45c880490b5607ac16282d9013a0bf473b838b24d60c9404f80bd01721994384864306fe067c02882d9022240840e8862b07a642a428b854d220d0c9602481eb084e17e4028809d071649ac02083091e2e044676381108613071c0e8803307ee1892088d19907c502c60d0819f0e821aec1f3409d83d60b1402484270bf22e4416b809d0162407478b409d85ae0b1480e82d90082071c07a81d101fe044431283f7013a11f424040b183d6012416280b123320b5c21385f917220c2418392630b5e2a8a058c04903d60b1416b84270bf22e44192802d013a0c1c82080f50b5e02c2192c075009207ac16b82c5084e17e45c8901d008200cc7b58367038e21e20f5c4270bf2038419282ed0716112419285f9084e0e2c07081eb00a237c413a43258092109c2fc8b91064a085c1139373155601440208346864b01043f881e9005a06b40658b8d203d07ae21385f901c20c94176838b03d61126081819f07e70e7c954838320fd0f9e954864283d7109c1928049008201441f383f30c4607ac01693170196112403388ae87e7109c192805107ce3b1c1f9806714710fce21385f91cee012402080cf0bd62f14464868107a618841f984bf0a9a29245238a4f0912266a25fc42707161c2c1e443e78bf20e2c6f88049008207a40349317230a3b1c1f1c37524c50e2e1c7838b0c850ef61f38d0086d728ac5088a1b0692283a192c0490c06))) (q (q (ReplayFast.packedGroup 6 0x4e604482f70c06002400e882d00b6012409c803f040201d4802804b02aa497467282570f12018407a425788562a8c3d5909b054a079a100c009003a04e40294155906a396433b81e50dd6187c245413985ee002400e804904be088c8d481e5213620d45518ce48113180c004801d105a016c0448e59009217e40aa840d027201d4217841b08fe33ac26b8b9100be4b6418f8f03086e095c04041558c06002400e882d00b6022472c80490bf204e42178ceb02aa08042a74155885e180c004801d105a01242fc8b9125b201b418f84368273002400e80530112088c024408985ee180c004801d105a016c2fc82f902aa01d4217813919d60c7c593863d0b6a193432d86eb08fe022421b431fa16e0e3c1c68eb6827310bc024860300120074416805b106a39ec89682f102710c1601f88351cf644b4196806885f3180c004801d105a01242fc8155085e08020aac155213e012217bc60300120074416805b009217e42be85850c320be421584bd00ea0bdc0da864103ea088c3b242f78bf2180c004801d105a016c30c80490afa161417c84bd00ea0bdc02942f9803a180c004882d00b60be430c80530bf210bc20d85ad186d0be63018009003a20b402d80490c363d3a17bc01d0c0600244168ffb00b50bd689692b281bf04ec06f42eb97822d943938bbe85cb02046c642c3807e460206ec2fb07060dfc06e40879afa2e441d2808682f705ec84d809f1fe1038e0258085204601d401f82f1060a038c23e81c51efd0a8e41a83e1136238b4769429f885e0da2100cb9125b1016e024803f003a002402d8c0307c2460202dc05b02ab00740aa41a7872a0d3a07dc24d197d038609e81a68113338c2948cde80c7152c751836480b7007402485f904be47bc3118b910afa00fc11182bb004e190484d85b510de078c18083e100364082013c04904be018c00ed0c50c06179c00e80890816012407d86e5084e391436f86e7004e01d42578051013a16ac332846f2062138426c845b0a1e016c4288c0112ba0d7412f827480b717e4213808900a2027400e80fb0dbe1b9c02485ab0cca11bc257840b004e40c426c80e10a1e016c01f8dfd21d201a207dc01d0112102c03a840d00922ad413a801d081a012455a8089081601d40288e9b256603ec100818b0f7903ee8eb8545081a012455a840b00ea244c1d5872905790226024803f0c06022407d82f905ea0bdc582822908063bdc6208c31185a15840b78289113d03ee07d808900a2109c02485f9053e35f4078429f81f6109c028809d009200fc00e85ab053e144c60e858503aa37644839000853f0124213805101f6022495984c485330244366911083a71ebc62940fb81120a6403a8275084e014404e801d01f61b9c02485ab0dbe199414c8e45080e00a40138089007e10342fc92b303a6189414f84df09b21704222895d08e207a407a8e7707a6251214fce4f12ba12020e9c01d0dca01244898e450052014430d829f03ae0a8c0e9893e85470d1446d40fb853201d40448275003a0a8c02485130b0a00fc2a480fa85470a6403a808905460af61848cf6854701244898936853f4acc01f8f171fe10a662138051013a012400e840d0b5617e47e98f47042f12cc25886390c4107c60f88c91025231e20f8c53b0a4a33ba0bac5250a7636d2044c42700a20274024803f003a10342d585f904be01941118f770aee3f3c55a81f105ca307415981670b0a1b7c7e990b70aa2489433280270052119c0ba934b1fe203fc0444175807e00a40f1831f02ea329a108ca4b075e475c1d541f1881a109c2fc825f1f9e2e446be8c1d0b0a0eb411085ab05d60c6c6ec8f23002e11d20e9c4df06b9073e41a89b103c902ee14c80b4810712fc752406d817601b40418dd51b21052e0a58d1f1a4d0586080801b222637f2035cbb500d62eda07dc0fb0e9d042e5b08ad3053e2a7a070c38b0e16145a068c03918dd02ee0f885211b29020e296851f1b1d01b62a08d9d0a52365a02fca4d14c21cac517401d884e00740248585007e03ec0688051013a03842fc80831cd235f407892b3075602ec0cb8101033a017c32a80f480bf00fc2c280fb00a201b402f8959039d017e2138051013a017c08591128177012402880f1007e109c04e83670b0a39a403481d50392195407a813d12b202ec73088731cce21da05dc46101de446c8698999148a122451e4083803a034404180ba81f7163c0288e3f00d1020e09e80490b0a014495982df084e17e404184270bf2186c0b040bb81a2012401f801d01c22fec09f80bb03a6089c0e480fb08ad074e2308210817704fc0288049007e109c2fc8069044e03ec1da844107ba0f2405d410b839a187430d86fb0215073e23088868217109c028809d007e3bdc01982bd202903ee4ac889281a30144024803f003a034407d810b03ae01a207dc0d100920074070842700a200fc2c285f91afa03c408192b30bd645f415140f1807e0ea476d921281a30144024803f003a038406881d7039e01a478b81f700ea09d2068c049003a03c401f84270276040c10b861901f6229c1df8e31004e034207dc049007e109c028809d01e217e400e81d3222604ec1b380e11e2e085c3b285910c3238fc10381030242158c22786db01f6009c25c901481f700fc068844707ce03ec88d421780a203c42fc8049003a) (ReplayFast.packedGroup 6 0x331c1ca8a9505362bba031c063034e331a031c0b905d5017e71482a2808300fc8969220802f004c00486231e9e005c38986c7071e4694176829d008205fc1424041807e002440b92210046010c7f88103034a14640298cc1096a10cc3f387cf1eae332a00bcf4f036a2f346668009051a0a72009c00900264a6c71a8051002e097c146804125663a8c2a583ab06fa017c0e8834700d60c243598dde80bf00fc0d980691e2e065c18683e28083004c00b825f007e01440ea81dd1d46152c95980691e2e0eac0cb837d061a2e9200bc03f00a200240098e3523de188c04e85851022152c020822323ba05fc033801707ba260c9198f1c808300fc004929b00d2065c0b0837d0736017c1de804080bf04441678f210a5201aa009c0130d2a1a5c5e68c2a8027004c004804904be0a34751854b151e28c466640499c52009c4d88835007e01440f485890d4e1abc1ee864f05e211da013c3ef1739004e31185850026009c0bf8062804f1a9c751854b151e042c66640138c4615f48f78009232a0aec0bf8013050a0e1415b401d82c23dfa009c1c9044237a410a81d901de2d42004c6030bf2012400e8013001216042ff882d004e01d42178219172201b4043805f01861b84260861f0f120c1c0f6801501ca0792061c009003a004c02485810bfe180c416802700da017c06181f9085e1c0456285f91dc6021c5c8914101be00c44708b97225a03c206fc70104323c343c4830681871c0403a85f90a8e057441e82d50e1d017e0368013004e00743018009105a17e42178b910b0e01240fc80750bfe03ec06182e5075e14342a980df02763b1c02f8a2d0a7a373a02fc5f902763b1c4f9805f0c3e19dc25e40df8026012400e8603001220b401381f901860ebc2fc806d010e10bc5c8858704321e24183804b01ca270406f40c3804e40140364087885e0a1c314406d8026009c00e8603001220b42fc842f172201240fc85ff0b0201b46be80c301c61b8436d87410e7e199404383a91db60c8c18d81e50c3e106c21d843f1065038e0098049003a180c004882d004e07e42c080c30bf210bc0368d7d1722161c8a0808707522e5c5ca8327225a1534071824a810f17e4061801d0c0600244168027085e021c03640c38026009c0368049003a180c004882d03f2095a036c013004e00743018009105a17e42178b910b0e01242c080c3009608ac036816d01c74ac4715406d8026009c00e8603001220b42fc842f1722161c024806d0272153401f8ac50e9a174c8c0406d8186004c013801d0c06002441685f9085e2e442c3804903f2086403a8581007e08ac09c806d05ca153c18f907f050e03ec2868abb0c3e0a941df81e91f3a0cf409f8bfb0435030e0248013004e10bc2fc801d0c0600244168b910b0e08648a081cb10960a7c06186a501c60c1a0e5c049002645042fc8027085e2e4410c801d0c06002441685810396012c01f822b00d2038c3488e2b060e0cb495841cb803a00240e58bcd19d5072e0138013085e2b1402485f9003a180c004882d1722174c1614027803a002401385f9002601242068fa300a5009e004801d004e014a0e3c6c9090505ae2dd816a836b38a40e741878d36061a0bdc04b1f31055621286748273100c96c40dd94763bd206ac40d1fa501fe01f807e81130edc7c3408585f6157202dc3a7151901562118418804f009c02480130b02097c81a90451f6a0f2c0098049208a160411290a3206a39bc3018009003a20b41c340278012007425080528027002400e80890026180c004801d105a016c02a8735004e01242fc842f10962e4461b863d213600fc96c8a4b0751015600985f901aa10bc5c8804900aa180c004801d105a212c96c80f5009601d402d802701f600fc372808501c611f409d81c72721015606e805501aa012400985f90c06002400e882d00b61b6c3708ce5009600fc55187ab2136079c0e5904300d1015606e860300120074416805b002601242fc86950e6200fc06a842f10962c9c31e909b0b6a07a402a88de81bb17e400e80130c060024416805b0c32186c02486db0dca035403a842f1096106c02586571722209c31c813b088607841ae40d5803a0024044c053004f012412f860300120074416805b00261b842fc84a10e6a0e8c0138fb50c7a41fc84d82ad01a9009e2508009003a300c009860300120074416805b0e6a17e461b83ff0272012401f83a3073a097c36d8639004e3ccc0bd863e802f0ebc19180670891004e00e8603001220b400b80490026022200bc1b5081a022402480dd0816005c01481551f9e08420aac60300120074416805b00920f8410040dd801200740da840d009203747e7805281bb180c004801d105a016c0da86df01120f5406e81551ae23974144863e82ab180c004801d105a016c0da86df01120f54024813902aa1d543a141b58092180c004801d105a02240da80138026095e21785f917224b641d74013885e17e412f8283002506d6004801d00a606d42158089003a01242fc825f1afa2e4401f82230c92009c71086412136078a100c5f90afa161430c8945097906d6004801d00a6022402485f904be088c32481551f6a07946be8e2082ab0124111803f04be02243018009003a20b402d80dd216e38840f1909b0c7e300c0134139836a0ab431f40898112007409c83350815)) (q (ReplayFast.packedGroup 6 0x2c9426c8b1e806731b466883b701b63212017c009002e1c5c14a8229000600cc020802f00d2304c68380490d7901a6004871700d21bd41188027154e01bc5eb804924e63112037c03b18721fa43d187c7078a06dc7b7406b8fd21e8c170406998460124031cecb18ed01261188062805f010401d871701360124683802f1a05012601d852900f2343461c87e70fbe43ec64540418e2e335466d8bff0dea010411880270092018e081813705963c5c7b8819f03fe46da024cc6905a22cbc17182db232e1b9c18d8bcc8083335466d86f5081a1c5c66b80230d3e2f2c8cb89b11c522cbc55381b9178500ce00480170e2e0a541148003189632e465986f50066009c56f8b8b07be32b2019ccb30a52002465c86f519562fbc2068717004632d461c823f0fde04dc165869f100629945b883610e5900be9878fbe80471b0c3868e711ec1005e00b8cd1076e33bc0048cf519da12746298717052a08a40018013195d007e4188636802f1c5c14a8229000600249cf801719aa32cc1aa8cf8802f1c5c14a82290006002429480170dea007c0118cb1007601e467d854b1772009e94d91a51ee1008e0048717052a08a400180170dea14a438b86d70a962edc7388bb8803f002438b82950452000c00b86f51956334c627849d0dae007c389838f1ce24694542401f9312004a00bccdb197233fc01d86d7089a30fa009c423035617cc13c82511ef9000e02482bd007e012400980170206000c36f86e7026e4e240d886650c7206bc77485c109b2393c52584488007005c0818013014201240319207003e39e400182d70a960eac17e844912e2441a001c1030142008c2a58002804708ac8968f9880070024738897f004e30cc915861f004610c4028911b1d463b445da8b4516420f446f3834d0005009e041802e803f005c0098009004e075c7328f170d7e007c02884310909009e2a580090092004c30d8063240e0284738806b1865008e1018212802f008c009802701420124004828d002e481c0198e6f09b2137c0ca819d008201a45748a7709ca2c22034c34d16aa2d0c24789ac80832674530848f148500ce0048e71014239bc903840d007e25fc0358c330c2e01a40e2804109ae13840cb8213086201440198441106501a601f912d00d2065c020c08703e20102035c02f049a05d200bc0230026009c20680a100920024738806f09a6005c4ae80e5063a007c035401780de137c00b84d9223602d458a834d1c8a2ce205ac39506b2319c22a8b1c805f2d141a58b208047004c01380a1009200241468e710c36391405a8e6f005e038c1d58381004602ec26f80c313f62ac41a68ab68187030c1b183511611030e513834b143102ee36f86390dce186c6648581001215f42d9861312fe03542188051076a110421e868d07b5008e01f81e3004601a40cb819d010e05d429d81d314a902d630d8009051a01bc14e911b09be319c00b82cd1d9649cc6df4027802602840248009051a39c405a80bb044e3a8c2a580271cf20eac17e838108ee2ee457a8a83174601ec27c8d4d04e234ea05dc0a1007e002473880bb0bc645bc0138e6f258607a205dc0a1007e00247388ea30a96009c737912d03d201a42c481971546130c52640b5802602840248009051a39c430d8ea30a96118457a8c3301762e4a031c01300c6028605080b5045606147ee82f4816b396418240a1807e160430d8e5f1cf620d406f4087949a2d141a68b2080df10dc037872b0e462f2a037c43716e21c7c5b6406b8012014400a84310c2e084a031c0091ce2009a024c25f007e002424f839b044601249b882b480930e6c1d080628083298438f8a64804f3a8c2a58436802f298407c8a2e8027002400985810082103431086c30bf610140139035057a08ac00b80490bc62f346b885b8809300fc7ee912d256601a45ef9191268901060098009206a0a34020929b057a08ac751854b00922bd414d8a9e8093152c7518ccb16fe2bd45dc806b0ba618c45d94041802640d42c08009051a0af41158ea30a962a3c8678fdd225a4acc78b8bdf173628c405a401787be014459e803f045601bc50f810923c63792009c013081a002400b929b0082028415e802f017201245a780868173103420282168143005c0208009002602846b8840d00a200fc95983ab05fa02e40348197033a006c27384e9184e390c1fd83dc817307540e280270c4206446eb92b4814335c4004840d23de188c91b86270afa3ee42fe8049030e01441ee404989c6066c2754041802e0e8402083e104be00fc1118e070eaa3fc2020c25f002e47bc1cd80511e7202740b04017893e0af4009840d0012005c5e689370d2e1c4c361870d11060bf4310865d0c96196c0ef81d5039a1004218805100663c5c050401780be002402440138012005c0618013008202e415e40e3807e0c8c18d80df9dd64aca020cd71001247942db8391102e1a7441a86a90b0a014c15e8041040e037c6788cf50d66165457d40df897e037c1c48cc681bf10cc3f787591006172439785950dae36c40488d488187005c00983a10736030c01f8223244230ac79940c38026005c12f86230012161435480b9a536021e1f08b8717161c645c440638446007200bc013002e017c12f8009051a10c415e8bcd126e1c4c36386c30e1a0bec36285b70426187403181d11546) (q (ReplayFast.packedGroup 6 0x15243728a3b009601d401e810324223c6c09b8e4f07f20f84800909d03420e7c1d284290a1247745a840a5809601d401e810324223c6c1fc83e1246a10a47e689bb204607d40ab8acf1d5e4cc40c780cf014a35dc6f483dc81cf411c3e240cd8f1a33da04dc21f1e4e3abc04d8e8101e21992065cc771a0e48b467f40c39f4e45aa043c0870186083a043c0c3197a011c13a80cd008e030c66680870272313463f80cb0276473402940cb98fe31340d885490452331c2b5813f18ce04dc01e81031c9e02840d0839f074a05bc79985230602039c4b48bb1046a0784065413f807204a404c911f1df63a2a09dc54907be044209cc0c31981033602383b70186021c660841312c6491c63f40c38186033466c40df9902071c1338eee819b033406f80c3010e024c88d817d25ca333c5ff813919b617b41dc841324de3202066c0df018603340439119012605f466e854904d6148c56940df99a2030e0f980df008e0c9406f8047019a021c18485490a46030a088c52316fd037e0f980df0217011c13a40f18b46178206fccf7019a011c04380f10b8606c406f803f045645bc02980a12222208c62940a18a92393c0508f1681bf314c657905700a6014486283df19ea3b442f680df18d903c60238c53076e021c2108cf10ad642cc64240e38766038a066c0cd01e2336207dc09313d903e622685d881e3011c0668b8081df148c86a40df88aa00aa06ac74f07061d12066c0cd01aa021c06f8cd3199e0ee487140df819a03bc04340cd81aa021c668804718a633b466f8421008a17bc06640d5810e035406f80ef808e131c92940df812605f4209911b19a614749728cab04b2037c1ef83b32242038e1328ad881bf32044dd8141093a45d4908880520a231a206ac08701aa33440238caf18a6258c01d8573084212747c08cf5218a33c410483e881ab33440238c5312c6108406a89dd19e1035624e83b70ad641aa069c0570852474c0c992b51ed5030e127826715a502964c180a501a502ee23d82f1087102d623689c3175a123c5c740a98fae403a030c06109b9029672180ca8143013c0268eae81371bfc3a6408b88b228cc7de4087998a33bc0488cd5008e315a041c56b089a412c1e0403384c2188a013cca5011e1a8200bc01719de009c00b803300d3024c6624027802e33bc00b8027006501060478c568067000c00b8c9e804f023c0328c56802f0104034840d004e005c0018717001200cc37a83af0a1a021c660871716e21c4c36386c30105021e20687170012220c5b8404180ca002400b802700d2000c67a86f5072e14b438b8041001233d437a87171e06052c0b380870492314c64284a9066628742f987811019021e206888314e6277c26f8627150e1b241a98a7a80d301a4013801719da00cc1db81330dae09ea034c01719a1009e0018c9b002f000c00b82950a521c5c1d783950aa22d8200bc003002e1c5c0048ccb192a1bd4034401780ca005c00187170012238c37a802700d31544294871700d1009e00488e31892009c12f802f1925009e38b85290012238c37a840d004d0126627808f192d005e29480030e2e00242a7801700ca01241d7850d16c1012600480491b0d01a65dc80410e260e3c0bc8a82802f14a438b801711c501262098529010210cc21480570dea104c29487e700d2022c3ef826d0b223a7c88183dc804f220c1bb40178dea2ee402086c71ce22d141a48bb68007005c6778017000600240138cd51a0e0e54644824d04e222dc71287ad054e081c6cf86bc804f005c0138cc4804743ac26540178092008c37a871700120e5400b40839ce20bb40d390650c41005e14a8271002e46945b88d71052a09c48a28b008047008c0138cc08047008c02486f518721fbc417841f0ba101a621480570a52107c37a87ef0fce022c41787df0b223cf41ee83eb0151008e02480030e2e0024011802700d21bd40d9826104a22b92011c00302d201243018b050dea000c38b800900ca2fdc65e804b2566026c034802324e6028463340238a521c5c01140698e2646940ad40498066012400180090c062c140438cdb010600ec03c82950e2e308c686806900c5020e0048082810f336c0438cb90c062c1414a87171846012c959809b1d9631dc050c1371b3e040c35c819e81370afc1d54087882614a467f80a5191d020e209806f807608dc67f40699b3e04dc081823315124aec954819e80930024665802780ca000a00fc0651995000e013800319dd005e580929b15dd000e013801700921bd420f806900061acc2f9801f2065000e38b8caf180e000a034c027002e3302024c0270067002467a402f8be609e427882e0804f005c013826f1989009e00b80090a06009c019802e80832ee494d8b6080670b04918402f804e002400b8503197a313401d8079198e49cc56f8c6721a2014a013c7170c062c140018c4b002e1c5c3018b050006082a011c54b1771005e38b82950452000c0048017081a00bc6578cf519de334460586f5004e012402c8cf1004615bc5e18e291795009e0178cef001233d437a8cd118a61c5c14a8229000632bc00b840d18da0b44034802700820f7c66f80450065010622a85250e2e01cc16e810900822c9458f8bdf033a2f32034ccaf18da0b44677800919ea1bd4668871719e2008c2b78bc31fe62cba020c52508aa) (ReplayFast.packedGroup 6 0x40145c0809b000201b466685470bca040c80281b12236330c09b8e4f014206841cf815921d23c9c654931d04ba038a04dc001200a2e040368001060600ac80286d9223614bc22684cf1c3e1fb46268417086501b6000802b200a0c2400090051702018c0008547020600ac802825b224a494c0d8911b026e393c05081a1073e05648748f27263a038a031c001200a2e04000802b200a096c048911b188e14bc22684a3025a2084876402b998200ac0008cf700c6048416784af2001018e0008cf70056018c64284af200204dc636800919ea4014629827319a2093405c4063800233dc0158ced001233d48028c5304e63344226806d00c6118409e828d1405018e21280510a8e302c6039005007a040c03183df167a27e4424915f08e611bc75085d501361b8406a4063990a128c226800919ea314c21180bb0d9e17cc03140bb801233d4081805118a609cc043839f1e2e486457889a515ea23242488afc810f1d2c3a7833f233202f2036cced19a201b437c8c6c80db334466f844d0a8e002467a900518a6108c1398c0b180a3024603803d020601b464285bb010e443c0a081a5073e0e947998f7f1f323c9c657914b007611a48ae83c2810f128c22683b70ec21d8c3fd87c7210e1f4c26683c3078243d401d855680db314c66f800919ea181c678402b80563302031c3b7089a0fb2015c00119e633dc2a3802b00c633d403680510bda021c63681291909021e0908c0b180e040c6688f17034243a4957406d99be3214036812918d901b6167900518a609cc7a98cf10bda302c6038cd117e232bc11580a080c700ac03182cf0f7a475c67990c519e233442b5815900a232146058c0704b604a40718c6d01ea3c5a015d00518a601b467a842304e633cc2f68087084a01442a3825b017633b42578011019631b46688455019a00ac6788caf07be37fa066c0391e55032e01e8103026e29344fd899d1412123413584910522290c7cd8a6105de117435640bb8bda014435a881b103e1f843e486350b220f6466883df0e4a33c2036c06d18da33cc04390c519e24a64668406d99e6021c8628cf1180e302c668856b190a096c05d806d19d902ee36c84a3058d021e679900518a6337c0318cf5077210740438c6d190a096c1398cd1017347cc05ad2dd0f89021e6428cf31816301c12d806d062a33b2031ccdf200a314c0438ced04c6018c2348c6d014b18046684087990a40146298cdf083a0ee49238cf280db151c0818137014206844fd90e904d5018e01e84788003021c03680a5000233342f28cc1197a332c6628bf7273e0edc0318cc30e92048409b8c6725e231fa031ccc5197a018c63380e723e5018e66285e500c6313409f80a7815232fa031cc7f239a434465f4001814a021c0368603014e2c14000840d00c6337466a85490dca148c88d813f199e11b43288ba280c7180c58280631a12341c6098749026e056a031c3b7016a018c765910d18f21f9c2a4811118c20f7c90e87b118d502d61db8603160a04dc05a910d0fd21f9c3e38157061204fc675866b192102d661187491a290006043806d014e180c58280a50002336c66a8cd3223604fc66780a98f62052a000c08700da029c9cf80a5000233e411b8039007602446388cb318ae040c0bd4001876e021c03680a70c062c140528001015204fc0658ecb18de31ac3d8882a815301b40958001a73e180c5828103017204fc9088f1b02f602ec2ef852308661f9c3e780a9000200ec7f48cac8153148c21987e90f8e08dc1e18ce1088e02d2053c0a5010e01b46038cf719de334467a8c0b014e1d243728121026e31b4642803908aa02640548c53006604e46574033807206cc16880330166158c3b987cb078d02a604c82731bf23a2c66f877b07be1dc48bd81fd0165029e66883b700da33d46778ced093a146c05380a9037631b2054ccef083e040c0bd80a8814f33b4668849d19ea107c1db8c53014e31b401c80f919be2774054cc2f195d029e6768c8522c2434466f40a5810e01b40528ccd198232f46658cc50a46487c76587e918ce1fec3e38157198611341818f84814b021c03680a9014e337466a8523223602942a486e501e22dfc73183e1149a26ec972818d00662be43a540a599aa148c9cf8cd3014a452424e832f21d9029e054808700da033405381531a12341c078815b98e20c84644415382a63454687910d0c2a1fa467587c725ca3ea465d41538a9203c4765910d022231cc3f483e10f8e4b947d48c64814f4e7c0538d0919f2029492b40a7a73e029c90880a507c234049728237007632ea053d14908c23b2c5ba8c6f07c208dc97280a6819b02a4043806d273e03340a9826f0a4610cc3f487c723e644440abc6e50a9204dc96a8da32139054e054826f010e02a403680b882573b2c88840b98172494c88690470fcd02e60488c5c8153021c0368cf119ee334405c812b015231b46428455013204a40a992e5195e15bc0e1415399de0f8466f8b7508da46ec5bd412b99a233bc67680a5093a146c636812b02a502e60368cf519de314c1398c8502a20a341998a7506762bb2054c6e50a9201b467a8c0b19de301c01e8137200242744db83fb080e02e46ec8563195e156410480a919be01441ee89830ab5052e1dc882a827f012c1ef9235107104ee28e921e827316041fe817a81e3))))) (q (q (q (ReplayFast.packedGroup 6 0x58e0259069085a058c7158eff09ee0a2a0ddc415027d06e61dc804502d106de29d8cbb18f20b4401b81b1835e3242012c1db0b3609e404c85ed077210540948255229a0ccc96e84ab095a090c40d87a50f4e1e8c80c88130fa61df4414866f21ea045c0128f30835f0264094832a834f14ec65d41a1894a191a0bac09902e906760a48cad19ca31ac628819d006e0b4413c81950356201c3d285bf1f7506760c98c5082ef00040bb8080832b0b848e482a083270b846564191988e3dbc63e418f8a5e14f464e418d8a7a14bc694418798fa06f4658418585a204bc0f74167895e10ac17f854304c61ef4380847308de05948bc816681bf17cc13c80de81f303e48f9417fa6164b7440d416787021d2a02bc4af081a10b403a82130bf648d44dd805703261cf40b383dc82fb002462b801718be1b9481a852302b1018e0318e1c82f7151465c85a7197505e61288e0a824f17bc093413b8276338a0bac1ab04a63dbc01b8338829f026413c85ed082e0954199930d02524b74121881b0f4e1e8c80c88130efa20a42b285690da2289408b86370c8e053c8a7416f85a226820b6c25f0dca0e9c280874f131a0acc2c293750d5905a665a8c73081e322a0b3c4af08de141420086e709c505862a18e3b101d05768298cb282b71a742f690190c1a16f4367863282b30e9c2a4874b0e9e1b1c8cb835682af15e464f8529194d054e2918d04825b148c7544127824e128c12a812c829712ec29b8bf4827f422c8b5400b8bda09e412981ab1efa002c7c6413d903a4c4a09cc2af0f4904b609684da801f128c2f9849504a21ea4007876a825b0ccc400412b84aa0c2a091c6d90a5e008a03ec41700fa424c219411982a2026487d89972055044601c810da3e6026409480f98f8a1f2c3e487cf0ee61fac1bd40f5807217bc12a8f2a81e30b441f082dd1631039e9a891f281c7206c7958e25000a436c1998c4681bf3cf48fd8c3881ab035463b40dd98e2148c1ab40d59d96341a066cecb1a05032e6848ecb18f1032601d8bf107ca08da012cf7b004902f601e810313f102ee40d881280a7312c1aa8c54800302ec02980090002000c80280bd199603242a2828d189a09e429d8af4819302f405d80530012332c0008cc30a6a460c3f487fb18fe0c0c14740bd998202ee02980090002000c80280bd012231741ca8c47051a09c419980ba817b014c0008003200a314c0008053000600248028cf5072a09cc6428333051a02ee5768e6115dd02ce7168fdd136238a48954023840a20841f58022814b105c2098c5680db105c628405f882e0c62029c06d041e01b465e80a5007e014c000806d0bca3f8c5fb8c4d082e48bc3f487ef0f8e1d648f98c670206017c7cd8cbf15be33147cc8021009e013463f81bd198604dc4f385451e920e040d0405fa3e6319c081803f00021c5c663856b0d3e017c2e580511d9d02960368cbd00a600040368fe3189a32a429d841721a9026e20890d480db01b466c806d03e5017e1f0805f170d01b6029800100da492488d930d19b610bc06f406d80a601b412d8fe30002024429d930d072a1b549338c5d18964314115877718a248bc3f487ef0fce217c3e388030f9e18448f9872f0ac6311434e85e326ba3c5a036cfe300a6000412d809118b214ec2b5869f072a1b5404d872e80a7014c66040638f9a1454520405380a607cc6e3405380a600041ca825b0daa33440318c6d00722a44678806d19de321404c8129014a337c02883df218a10941ec8cf50b22108c13985ed247e204a052ccd100720edc02291f30f9a1f1428a87bb0ea2183411e836e80db334401c8a9119e201b466f90c519ea204c37a8a9c80db11b4052406380020e5436a806319a2096c38b803d0206321403680b319de02ec05e8f9b00b233c48d383790cfe254205ed267195d02ee2a28103007a2b8c4e592e3176e09ac22e84911f361a9c5e440b3876e1c5c2108525095242b467a90c500b233c4397856b013747b442a406d80020e5436a8063020604dc12d871719be03249338cef195e15142248b8d00424aca031c7170dda33b45b78531176e3a241678a6280a7043462940338f9e00ae2768f7921e900060158001200a0c2403680010056018c004900522363134665879f0066109402984af00220a344e08c7f04f2026a029ccc3037a31fa019c001200a01b4626802b22360edc0318053008a02cc2dd80bb095e423c3729001088e048409b8c7f18ce026401c91f300661f143e58ca90ea21dcc01f84b504563ad205dc22d198502ce0048ccb0c0e331a036c00100c6002401590050122446c3cf8c5d00da44448f987cd0f5202ea036d005188e06f4036925281370ccc576406d895e1b02031c001200a2e04031802b00024014626841700da319c66685470bca32f422a91f300721f143e58dfb0ee6026c212823724a612bc00880b3199602f41ef8b3d22be2dd4239846f0b52118c37180dc817b00e40918cc6816700e486287bd18fe331c0a080990252045c08c80b307d60d2c795409b805647cc3e487eb0f961dcc3e287cf007200048028c4d082e014c022843318fe0264094905480c700048028b810056000480283090002401488d802b012201b488891f30f8a37ec3e687a900c6494c04d8c5d012202ee45b8c468137024462387bd02820a6413b406d8002) (ReplayFast.packedGroup 6 0x1943cf8025846e00ec0c34011800a334c0328c4f082e04ac6404005817200140088025017643140329263017e023c2f7825501c6388a05fc06524c617bc12a83ba8177004400280650102023c2f7853d015610ac25d84ef26261fa442f82550c1a1b3c36a88d90d621ef43808a5701da1cdc96f40058022001405d40b98022042c00880b88177042c05ccc97016b0c94049850681370bf418081550b123ee40f3402580ca0044024401d811e14f411d8c4a800b0044013802500ca1e7c00e801100fe17b403289dd24c615ac12a927725ae001440d85151c4a1fbc12284330a7a060203fc065009100960328011004e00440248025011e04746254025823a324a00ec01d0022009c03280110102278401280ab0b76088c0d98065052a023c29e8bd517a24c4c3f487eb10be1f8c12a9019261a204c2b8856711b21b442a18a9f041a1f6c3cc875d089611ac249402580ca02044f092630156095461d401d8022020403289e1028e097411c80268023000400e8051084a027400891d7004a01360288295045200fc11192b31eca4bd2012c011003a43140008051084a027433e8545200a0ecc0e5802516ee09541348ad10a7601fa012ccab189e456c66e825d082e1b540e74011800200740288425013a0a54114854500220f7c118932722be16a43e1839b02be3b341c6938e8023000400e8051004a3ce49598425013a19f48028011009a095404d404d8172336a008c0010cfa088c01f82950452401425784ef00224bd4026807d0492026e04d8c7318ee311463085ed25ae0ccc13c881b1c4a090a04dc03925c2343462c8c8b23e609e409480b480fb06b48d49329222501365fe8bf9189e336c66b8c69029e3202012c04d004a335a026c09b003900960ec8cb4803b000414a82290a8a401425780250856475c75e867d017e00fc0738063003a0924078804d00020a541148223057209f46fe81a5028200fc97a92b3008609b405d80eb00fa3112078c01d044600fc14a822907423c6415591d925e903ae36a85ef0c1a47d440f407d8a7601f200ec223007e0a541148f4f045e007205dcceb18be31e4648841101750136731804c81cf00948eb8545095e10ac75e8001052a08a405f803f07c23d7a03fcc7901ea343a026cc4f19ba32044f586d5066617bc0e4860c804b000405f804d0a8a4014257807f004a19f409b86531d8a3af2012c79f004a33a466d86a118ee323c05dc0450221009605c8255004a4c3463c4025a4e633ac62f8c251852009464840b999ba27ac986407f8002088c2a29005074e4cdc84a8ab913ce09b4124937505be03ac03f8cdb18ee323c09480b880ff000411190951c0a092499b826d074e279c38b900500fe039c05d40eb85fa261a05dc5ed18c20ccc1218b391c4a3f2405d40e78bda0004111909504924cdc1368545074e4c2401f8295045200e493b856303d206a40d681610d9e3e5c409407f999e2ff45fc80e7189d01360268001017e088c8028c591a1a1d546398c8b18323054672812904f209540bf8024809b000405f8223007e16ec910804f009a16ec01f83e1016605aa026c717000202fc11185bb0eaa4014078804d01ea31da026c0010b7600fc1119221009a013c3aa82950452401427783e100e23b9403f8dfd01d61a2c5eb8bdb179e053a03fc001044601c41d38545095e057c00887050346144495f807f168244b4327865f182103c66678bfd17f2313c66d80e798d2009464040bf80020a540b884bb0065026e0008051084a027433e85bb0766026c0008051084a027433e8aa519b6035c6348c810bda0b4405f881f0a2a1dc43f781af243d026e0008cb918ca32ac2f6803923e611542b592731e561f3465d8515074e4c7c3678b1306be0b8c3448b5880c708c479a83a7266e151c984844f04fa1a9497a4033810208a407c8063196240146698c5519c2026c70e81cd0a3200cc3e240638002151407880e700c6169c00084af0856151475e867d021e15cc01d8e1d0f9a1f2c3e485150ee61fac12e926726321b5463c82d10daa06c2087cc6919ba0b4436a853b1642047c5db406393ea018c66b40e7800212bc21585451d7a19f43169005196a31946558c4b082e039c0bd40f18b760ecc0878aa5000216ec087856d095e10ac2a28ebd0cfa03c4634410f800212bc21585451d7a19f48028c651956312c6568039223e105c3e287c90f9e1fac87a843308d2098c0d340f98102074407c800119a633fc67d8ce11962026c11c8231039a092484a40f9800212bc2a280f9020619f409b86531d7a4e9476240f9800203e40ee823103ae094c0ba8253200a0ee408741dd99ae07666868adb0471075e6348c7718d6026c11c853b0492425463c4175999e08e4674410f806e4a445948c4f19b605d464040f9a00a1e7c0008cb9196a31946558c4b195a0edc01c804524e647cc65d87c5266e1d7c882826d18fa443c04c810f01f1074604090050b7607440ea81d383a632c20eac1030002151433e813713ce0f8434d93a51369074e6698cff18aa4e1467041d18b760ecc040900503a244845098b8283a332ac65c8c4b195a319401c80c3223d072e13481ca839f4aac917405f80be31220e6c52f0d95072e1d387010a8e1a4a0e4c1c31035068625381a0838f0e9c04341c58d3e317a09ec13d0c15070e6fd8e250591)) (q (ReplayFast.packedGroup 6 0x174669806b22d101760008bff0cfa31a406d8c80808700140048043082e01dc02e802503a633ea02ec1d507c2105c03b806d00ba0672036c2dd000a002465c8c7705a22c6a02ec04503aa010c1db860702d1010e002800919b6333c3038cd6800b00140218fe300ba0a5400080fa80bb01740218fe3000a023c62d405d800a328c02e806d008601ec67e82d3191901ee00280431fc6316c60f807b18ea475433e80511a0a2b7c673407b808600147f18c5b082e00e422a91f30f8a1f2c3e487cf0ee61fac2198c8d013204a405680f3090e3ce487a805119cd017602e806d800a00046c2405d80ba00140218fe300da105c62d406d808600140de82370076358a02ec0431fc6001462d800519fa010c20b8005196e00ec02e84330fd21f1c7df83c323e6111c6518c751a1608c4796405d800a32dc02e8c1f194619f40a9405d808600ec0028c7523e60b443e58c8d0ee606ba021c00519b1010621283d90dfa0f5a00ec06b14b1004621480608017010c700400580163f8c031800b1fc600740088005011e010435090c5008f31444a58c4680830edc2f6910d0fce008e90e8c46800b0044002800b1fc60102008c01d004602044ee8023003a002c7f18005002202940364023800a00740058fe300220294023802300ba438462a405d93ba438467091cd190d008e002800b1fc602940298005003a002c7f180a521c232c482b8022808f001400e800b1fc6004414a80a5008e017404a876913ba31445e88bd504aa17bc29183b7027a20942b885670341017600e800b008e27741db8adf221a1f9c9478c82808f00140058fe3014a011c0778c4a808f0074118800500163f8c0528047007a02f408181371e2e00847fa81050a32435456f8cac808f00140058fe3014a3b2c0778c648023029464f801119f206f46444011814a00444ee8ce3007e304c62b8295045208c412a80471a0e3cd407882b904da09f497a92b30042017c02e8c7080bf04dc5c6405d8bde00fc01c91f308aa38243e687c50f961f242b187a90f9e1dcc3f5905d21ea4c4c243857e808f304c052801104aa00fc62b8295045208c43168279261a342499b83a70a9202849ba8ab918e20b7c01c91f324ee34443e64011996638743e687c90f521fac9178d09266e09b40ae400b803a001466a800b192e02d403f800b800200446679327001500460088000801732ac0008065189e104c8628cdb190212a40a8800a803b011c7f1805d008e3f8c1148063008e00747f18005014a01ec29184330fd2217c02f926280f7315c0478c9e809b3d7c02683e0803b0074111807b008e3f8c002808318b2033456f8c7301823392041c07b008e3f8c00280a50a4610cc3f4885f24e901ee0238fe3000a029403d87e90866020c096407b90be01ea041c0051826007411180470a7634240508c7123e61f3428a807b800a340c02fd275008d017614a8062803b011c5bb8fe3000a029400e812d1f5638741e0844d1961007602e80471fc6018c0238b771fc60014052805f00da0074931406d8a464354649405f8a4610cc3f487ef0f8e1d6470e83c5078232d401c844718ca3cb40818137040e4e942e5869f1975017602380051a062a946594047808e012614a80010105011e0028cd500da334c88687e90ff632f40328523008e0144024805f23aa0174634406d99ae32f403280470092017c0288f3901e6088c0028cd5221a1fa442f8065189e2ffc4f585ef0c1a1b5466e83a70a9201b466d8f35009901b688687eb0fc61f9c3af87ef105e1fa43d1885f0a46104c0ad8279092e3cc482e84f91ba1017e0028cd519ae148c209827f1955011e0028cbd199e3354008c06515be313a002c05f0126017c0088005010a011c03d853d008e023c0938d1c80bf0044002805f010a011c00080b900da020404889dd011502e60008c94810b000465e80838126325a02fc01100be011c0028083010a024c023800114b6011c2b58537011e19ec1e087cd0f96145470f857a810b0014008805f008e0214041c06d017200040418a5a817300046bf814b1a4a360c39284171f55017e00880050172017c0008a3f04b6048a05cc00100be14bc6b281271af1022e0648d22810b024c03dc08f1a7101b60008a2080c7000413a405f800236240498da880bb114419b403385020214979402399c2431405d4011800a004402e80650db2063c02f813304aa008a008c011052a08a4002808b085600cc02890c5013a018c036803f044601348ea82810736057c38590d308c23d9c37686d901662bcc5ae8a8117422e7c03d87210ddd01b60028011011600cc02890c500c609a40e58b7707661bb436c825515b9018e67d85ef04aa2a947958cb100724754637403380ca018c18c803280c710440364033811605c40088295000a00cc01f82230bde09540328c55082e0a5411480b900c60fc468040b987c233ec0388f2b02060342045c01100ca00143cf808b00a202e499391d5063233ec07a8c6e817302e405dccff023a32c2045c0650f3e0c640028011011605c414a822900ca33ec62a8c0f006633fc6708231007e076c12a859d261a34041d393370a8e4dd405d8103227e3dfa05dd0d308c22d6c54c8e5b06e60cc497d8b42811701942dd856b07c202ec05c808b044601c40818c7718d647c462240bb98aa33fc8f88ce08173) (ReplayFast.packedGroup 6 0xc0028009018a332a00cc0050012004c66586e900260014004801919fe14bc001822319b6105c9808ac318ed00660098005001201dc4718019000a000c11180130012336c980801d01a90066002800304be088c0098009007e00640134013811e004a00ec00100a2109479c809d020200b2009c07700c6000c002801d082e00240628013002a02046508051089a45a479c802f0fd603cc65387e3241d00560028009018a097c11184bb212a4c040e690d3243e1fa43f587c70fc63ef41e08c7318f2158c907801501e63ce2009c0050012000c062825f0446007425d8c9719ae4254980914914b2004c66e87eb00a21f8c1cc8f38803b01dc0318003000a00744ee802500a20024111825f005e06d402d804f00ce23646508c9f02ae154434f86f51776469494d82b080cf000c028802f23aa032c06f86bc80b7327468091d524e631ba027c003007e088c4ee80050012097c0288425013a026c0178f3901e6105c01688d9194214ec34f92310be609e43f787eb105e1f8c31a8fff092d00b679c800504be088c01f8603160a47549598ff100fa00b40148dfd0736057c158817325b500be0018f39000a097c111807700120ad415d839d07610096001801d00a200140488c97197a334c8ea822304be009466a8523212a33746348c811cc60462012c005081a000c12f822300a24acc8ea89dd19ae00fc03b80090a8a12bc2128ff102da00a40da8cdd1902084c29d869f06661b245a3401d8006001401f807700120204031822304be031400cd30107c23b94805401399ba333c29d81ba8007023c00c8013000601dc19240198026000c64b8c93193e020420b85231d9610cc63187e9007a1f1c7d493551941000e00180190002007401283df262a11848698b74804b105c001801d00d604b421987e90fce1f1c1738025208e32c2012c03b00f50076002800919b6000c669801d1955000e00c8051000a000403b8603160a002401283df00e64c540018101021200bc06586e5074e4cdc2a4874b071a1c541498b3f0cba4204809402f804a001400c83df0006335466e85230a922dfa012c0050012009466d8cb91a0e343401d807900ce3452012c025082e016c0178067009e1bd461c87ef0be609e48b14067800a000437283a70a92021a017c0050002340c01782791c161b941d3854904920aec91b898c80b70edc659910d0be61f9c90e8c7c809f343c40c8fa8805f340c684930f1f51009666a8523000a000466a8cab001200bc66e86e502b10066002841700120064012806b19b500960008019009e019c0968231082e009401d84330fd21e8c3e383c3078a111c8698563020641b48cb85e3032616440ed404f800a0064004804f19b632e467f8d071a1a404414b404f8032016c027807f19ca33847d48e99027501fe1db8417008a3e946818cfb1056147424e82970fce1f3c3ef83cf0c5e13fc0a88c8a809f105c65a8cad1962013c659405b882e333c6698cd519ae013e28e813e804b333c66980a919a900660028009009e000400280770032000c012806700fe1b941d3878b00b501fe6758adf1a11016e00080050462180c58286e5074e42542a4805b014209248cb8e0500da0372033ccad15be32ca00cc00500120064027cd0715be33a200cc3e10002013c01e81030eaa04dc00c931a809f0094027841700ee06740228fa50371013e0028009196a32b43038cb8804b00140048cab199e336c66a90f727060b82009c41700261094028802507be0f642c8804f000a00246498ca504f20944403404f884a01441ef83d90b52164404e80050c062c140008ed104621f0c1cd815f05720aec136838d04924b6c033804f100e01aa033c005001232ac4038cda804b004c0128c97000a00246498ca500de3282027ccb122463192012c417000a0004012804f00d60144212809d0c062c140c3803b00ce00f4081930121f222fc6e5839b034a146421987e90f8e01ee7d483c3089a33ea033c03b0002105c23090d307861f343e487a90fd610cc28c81cd074e2dd4033909504923dba033c06701c1013e0128cab000a105c66991690fd21e8c00482e119b50096002800100a2109404e80090cfa009403d80250a8a013c1748c7300df09e40bc405d8ade0652027c005000231949398cbb00871b940e34025882e00140048cdb1956335c63480d71902398c1288279100e06ac168819525ba16fc41d4013882e0204021805d002601ac027802519c101ae002800900de32e2027c001000a08c420b8077001201ac01e81031e2e0084027818703b6164403f936b057501fe13c803b04923dbc82c87a50ac61f242f183c3088e3082035c41721a601ac124807f004a31ba03fc41722161f343e487a90fd63dbc219852f196101ae0008461000a08c484a82bb045e2b240e693a317262c740cd83631485004e000804300ba08c403b806b00fe004c6568c6b029201b622a806c80ff0004002823100d6002403dccb918ee00ec83b406b807a040c33e81371e2e0bcc0108ff48027011402e83b7008601ac6328c61007606ac12882e1002609e41998df70f4a044c3a9406b808a0004118841700ee01ac8f984550f961f2403687730fd609242199095036d01b601c910b0f9a1f2c3d4877303220b44343406b8072043463e405d800a105c03b800919b632ac6678b290772))) (q (q (ReplayFast.packedGroup 6 0xc6364035800635b2017c00319bd00b60018cae8053000c6604027800633c200fc003181500760018c528033000c0008c53046200641ef916f017a01cc01a8c6d190a3344079845507861f2c3b992a08033000c0008231180e302c66f8019026e040c33e80a10596067c6778cf7028243dc7cf81be8033000c0008c6d19a2115401c8019195e4e0467983c30f9a1ea400185ed04f209543c782428033000c668803908aa0f0c3e5877300060b443438c848027000c00e801319da000c00c8c9b18a6007c657802580a2475200fc00319e2334400f8137004a19c467b8c0b0cfa005a012c56f007609242f9827916fa1e943c887c9141a0f1c10384471e59007e001803b043a33ca00ec01d00260044001801f18a633c464d8cc118da08a40288cd108aa00946778c85000600e404c84a902a2114c3bd87710f920f1c2b1856f195e088c12f8f3903ca03cc7f640258006302c6688051081a33c46298c6d0c5a10942578545190a04a402e8caf007e088c12f8f3902da009405985f100b23a6c44b848503c90096111825f1e72065c0c5807d1bfa0ac41c692da803f000c62980031936330404b8769000633cc6788cd10ad631b422a83b70bda108c6028c0923e60c5c3e685150eb24c7c35b801f0a8a15246778cf700b2129436985c50b26191a00fc00319a231b467991f30bda108c1db87c5003e33bc90d8c84803f000c636801f19e633c4668856b23e61f3428a931f0d9e139c2f68423076e115418b86b7105e301460482791e6218d43798593226e1bc433386611909007e00180510242321404c801f1e72334407980391c99007e0018cf319e232bc01b825d26063342009c01d0022007c0094023826e009200fc0030c5a326c6608cf119be165400183e119be04dc6058755007a19f40818ed1138a4e246778b4116f1007614a801880370a5400040198006000464d40158006337c0018cf1000616540ed8c52802700140018c5318da33c466f80c323e500460018cec8017000c6e2400599a2000e00280030052002a002c003000a002400f800b8032000e00980930036000c0328001003a004c00a800b000a180c5828cc3198a04c4633803d00460f7c00840238006019400d8cc3003a029c662401d8026006c0018015012601946618065009641a40a0811a8037004c049800300ca0004009853d002a002c0028603160a006c1ef8429167a11a41b68c67007a018200dc0150006019400d8cc5002614f41db8415197e2afc3d88f5d18fd006e00a80130006024c0028075085a103425782130bf612dc032800b0c062c145fb853d00360f7c59e846908de0db42008c670dce405c39e84e318fe423c74483410a1a0ccc598401b80ca2fdc0028075085a103425782130bf6012c0058603160a00243c48e2b204631fc793828b1c8e0bbc0fd8c67007a3c6c39e845f016e03a47ed401580260704001401380060194000800b01020f7c00280092549000e00182c50029000e001801d002a14f4009801b0006001462a800b00120314625803b07861f2c70f925f188d005600e8415000600540008023031a10cc3f487a30621005600e8013082a000c6248c55002a00ba00ec013003a009c16280050006002c8ab8c4b046205c401683df26aa01c401e80f3030a13d2016c003008e315a013c01d058a000c0028bd7003a004c0058603160a00b4055805107be4d54020803d004d00b600180050016455c625801d0a7a4c4c3f487a30aa90076001801d0002312200ec00b00060014624801d02f9008e00180011a49007600280130016000c8ab8bd71892312c33e8c4504a201b2005c01d0016008c014c09300ca000400280091949008e00e8065001600140048cca803b002c00cc003000a002462e400b8016024c00c401b889a315200cc019076e002c14a8001082a006c0c78c9d243e1fa42f9908718f5006e00582950002020400d801d00ea00fc0008005001200b40b180d2803b000c624401b8032002c14a8001194229fc64940198092002e00e800b003614f400c8cc314b211343f487fb24be31fa00dc019003a002c0018c4d198e2fdc29e921f0fd21f1c8f98c67000a006c01f800b003a05c43018b05005a05dc1f0861509ba10b4034401b8032002c00e8cc70c1e32a200cccbd00170074005853d0032487c3f487c7000a01940018a011f52006c12f82230012315422683c10ac646a40f2858923322a8a00dc0031895002e00e801900ca000c29e921f0fd21f1c8f98043076e311420a8003140214f42f988250936487c3f587e30fce1f3c005801b00ca000c0118c5680370194002800300a23ce407f80f30a7a097c111803f188e0494199802903c60b6449d801b03ee0ac48c6887a805310940288065000600145eb8a01081a180c58280090052162410983dd0e7a11a484781c5092d002e032800318a20f840058f568087000c50080650a7a487c3f487c71f52312a00ec01d017100b601f8075000a180c582800900ae034a00ec00300ca006400e8c4900ca10540218223260200b2021c065082a00be0018052805b000c6228c551d622b0a00ec01d00060194624401d80ca001400e82232602097c84a8027800631149398c5e804b0b2c727401d800a000c0328a0118963ea43e487eb243e48c428c804318bd00660328013989e000e04880190026) (ReplayFast.packedGroup 5 0x2e00180050016009c862802f083a17bc04480488017001401c800a802b000c000805300b6007c0028019007a040c33e8137004601049d293890596011c0cf8bd3002a009c9bc8231005e3c5c79a905700423ccc02f802c802b040c0518001052a05c42dd856b0d3e006c00a83b313922d9c5d48043062603643b4877501f900660018001000a014c1db801f006e47cc3e2875f0f9e00640138231218a00bc79a841d008a43dc1e6804108d23cbc0a08049221e0454136802d01e23dc200cc00500a600dc01c80030017002c007c3710059002e002856b0b76000402d801f007e088c2f7804d05020e6c94b82b08007013c0038009011a3a340018007800e015a001c00b0032014c1148077001e000c0128047009201741cb86d5066609541b781c30f690096862802f0a8600ac02487d100ba344a001c0530092009402380030a7e01741cb86d50e5e344c42a40258856098c3de80ed02ca0e2c019840907ea059a007c00500a6010421083b70f6e0122005c011004a002c01d8533024e00d2003c077000e003c0278005004b1734024400f80ee003a00ace2d0029006e9118000801f006c003800f00b2277402880050002113411180251e7200dc07991f30f961fdc13c805500a6097c84a8047000614c424c40558072015202cc229000e003c02c84230c5a0004062805300c304ac0244059800e00fc25d862d003e001400083e1005e009c7af844d0446165417d80710b6e040c2308b7280ab276409a82551036207c71287711bb5003e003802d0846003c0244015906a46f4067401381ee05ba003c011002605c413a8013000e007400a80550032455c0298279221e1d843bc87a30306012202ac9dd005d00560098007003a00b400a803d26aa007400c802f008a06ac12880548033050c0244015805a00dc07b800508aa04bc168813905c1001e0b882750032007400a805900a200fc11180050846016c00f8f3901e6018407f810704f2018c023853f072e05c4024805d02860ccc0c487870f0a1de43af8007022d018e12f86e50a0226a48ca82b5057616142be8401013e0532030c037007211540288f3901e6097c01f8223004e18b409785f304f200341e38563235214040f293230b12011c00180b301ca2574063876f0a7e48245cc8a9b0fe63842006c12f08aa1f343e587a90ee6406c057800d04820d2c1234059804e014c002827904aa49d47359302803300b4002801d00de009a009c011009e006400940038006016202ec0031e05016e0018c0680af000c67a4053800633ca027c003193501260018c84808f000c67b40438006025a020c00319dd00ee0018dc6806f)) (q (ReplayFast.packedGroup 3 0xf41fc801f1ff20064020802f1296012200cc0750a15005e00180650051004e0d9800b0b06000c032826104a205c401b802905a2004c1c980b11559002e001800b002b0024008cfe30009002e00180650052000c003800500ca000402780571fc600440238017085a1434206807500920ebc00581ea8023423c007c04124aa0122006c00d0785000e001801c800f000c00e8065000206640008029000a015c027824d000e00bc1548048800f26ec0a087fd0091000e00380090005002e364830f0425000e001805300020054008800b006e003c0139379005e1074030400f80a600440058037000600142dd801b001d) (q (ReplayFast.packedGroup 2 0x32007c01f0016103400480170006100c39e8019001e015a009c013000f001c00a8002802705c40098017072601740018171001600147f18065081a116c22e804b00ea00f41fc801f1ff200640208527003610a410984d509a20124516814500624e744eb401b8006002c0028fe3081a116c22e804b00ea) (ReplayFast.packedGroup 1 0x2001402740018002019400140058026000c0038011005a0014007800b088e00dc01c800900ae005c2f9827101ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32015 : (runProg 6 (evenMask 217) (s32015,get4 s32015 0) p32015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h30 h36 h38 h44 h56 h68 h70 h77 h85 h98 h104 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),(R Z5105 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),(R (R Z6066 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u101 Z2740 101)⟩,⟨⟨Z346,Z4148,Z346,Z346⟩,⟨Z1183,Z5283,Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R (R (R (R Z6922 u6 6) u70 70) u77 77) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z596 68),Z4428,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1390 91),(R (R Z5583 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R (R Z7026 u6 6) u70 70),Z2407,Z2407⟩,Z3245⟩,⟨⟨(R u8 Z792 8),(R (R Z4712 u56 56) u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1585 91),(R Z5771 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2580,Z7429,Z2580,Z2580⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,Z5129,Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R Z6094 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2800 u120 120)⟩,⟨⟨(R Z455 u77 77),Z4200,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u8 Z1213 8),(R (R Z5404 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2284 37),(R (R Z6942 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3074⟩,⟨⟨Z671,(R (R Z4498 u56 56) u120 120),Z671,Z671⟩,⟨(R u91 Z1424 91),(R (R Z5634 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,(R Z7062 u77 77),Z2439,Z2439⟩,Z3271⟩,⟨⟨(R Z825 u72 72),Z4953,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1649,Z5816,Z1649,Z1649⟩,⟨Z2621,Z7509,Z2621,Z2621⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5159,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z6610 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2855 u120 120)⟩,⟨⟨Z497,Z4280,Z497,Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5465 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2342,Z2342⟩,(R u121 Z3138 121)⟩,⟨⟨Z724,(R Z4554 u36 36),Z724,Z724⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5673,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2455,Z7116,Z2455,Z2455⟩,Z3306⟩,⟨⟨Z908,Z5029,Z908,Z908⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5858 u56 56) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2656,Z7683,Z2656,Z2656⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4088,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R Z5187 u56 56) u120 120),(R (R (R Z1142 u70 70) u85 85) u94 94),(R (R (R Z1142 u70 70) u85 85) u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z6901 u6 6) u70 70) u77 77),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z544 91),Z4360,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,(R (R Z5503 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2374,(R (R Z7003 u6 6) u70 70),Z2374,Z2374⟩,Z3195⟩,⟨⟨Z768,(R (R Z4636 u56 56) u120 120),Z768,Z768⟩,⟨(R u30 Z1516 30),(R (R Z5734 u56 56) u120 120),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2537,(R Z7302 u77 77),Z2537,Z2537⟩,Z3384⟩,⟨⟨Z929,Z5076,Z929,Z929⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z6039 u6 6) u70 70) u77 77),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2694 u120 120),Z7836,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,(R (R Z5111 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u101 Z1903 101),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R Z350 u72 72),Z4156,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z5323 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2233 44),(R (R (R Z6927 u6 6) u70 70) u77 77),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u68 Z608 68),(R (R Z4454 u56 56) u120 120),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1394,(R (R Z5594 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2421,(R (R Z7030 u6 6) u70 70),Z2421,Z2421⟩,Z3252⟩,⟨⟨Z800,(R (R Z4719 u56 56) u120 120),Z800,Z800⟩,⟨(R u91 Z1592 91),(R (R (R Z5784 u36 36) u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2590 u98 98),(R Z7447 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z5135,Z1030,Z1030⟩,⟨(R u101 Z1997 101),(R (R Z6099 u6 6) u70 70),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2804⟩,⟨⟨Z478,Z4212,Z478,Z478⟩,⟨Z1228,(R (R Z5427 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u37 Z2291 37),(R (R Z6947 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100⟩,⟨⟨(R u30 Z677 30),Z4506,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1428 91),Z5641,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,Z7076,Z2443,Z2443⟩,Z3280⟩,⟨⟨Z830,Z4983,Z830,Z830⟩,⟨(R Z1653 u94 94),Z5825,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2630,(R Z7646 u98 98),Z2630,Z2630⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,Z5171,Z1095,Z1095⟩,⟨(R u44 Z2118 44),(R (R Z6886 u6 6) u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2930 121)⟩,⟨⟨Z504,Z4302,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5477 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z6979 u6 6) u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z732,(R Z4578 u36 36),Z732,Z732⟩,⟨(R u30 Z1504 30),Z5691,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2477,Z7161,Z2477,Z2477⟩,Z3313⟩,⟨⟨Z913,Z5044,Z913,Z913⟩,⟨Z1765,(R (R Z5869 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7764 u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3635⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),(R (R Z4108 u56 56) u120 120),(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u94 94),Z5191,(R (R (R Z1146 u70 70) u85 85) u94 94),(R (R (R Z1146 u70 70) u85 85) u94 94)⟩,⟨Z2170,(R (R (R Z6907 u6 6) u70 70) u98 98),Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z554 91),Z4376,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R (R Z5517 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,(R (R Z7007 u6 6) u70 70),Z2379,Z2379⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z773 u77 77),(R (R Z4658 u56 56) u120 120),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1520 30),Z5741,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2552,(R Z7337 u77 77),Z2552,Z2552⟩,Z3394⟩,⟨⟨Z933,(R (R Z5084 u56 56) u120 120),Z933,Z933⟩,⟨(R u37 Z1883 37),(R (R Z6043 u6 6) u70 70),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2699 u120 120),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1014 u4 4),Z5116,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1959 37),(R (R Z6082 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R u8 Z363 8),Z4164,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1199,(R (R Z5359 u56 56) u120 120),Z1199,Z1199⟩,⟨(R u44 Z2242 44),(R (R (R Z6931 u6 6) u70 70) u77 77),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z628,Z4468,Z628,Z628⟩,⟨(R u27 Z1399 27),Z5601,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R Z7034 u6 6) u70 70),Z2431,Z2431⟩,Z3260⟩,⟨⟨Z809,Z4726,Z809,Z809⟩,⟨Z1606,Z5793,Z1606,Z1606⟩,⟨Z2594,(R Z7463 u104 104),Z2594,Z2594⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1034 68),Z5146,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z2009 u104 104),(R (R Z6262 u77 77) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2824⟩,⟨⟨Z483,Z4228,Z483,Z483⟩,⟨(R Z1248 u72 72),(R (R Z5439 u56 56) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2307 101),(R (R Z6953 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3105⟩,⟨⟨Z684,Z4528,Z684,Z684⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z5653 u36 36),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u44 Z2447 44),Z7083,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3291⟩,⟨⟨(R Z878 u85 85),Z5001,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1657,(R (R Z5839 u56 56) u120 120),Z1657,Z1657⟩,⟨Z2641,Z7654,Z2641,Z2641⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5176,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u44 Z2130 44),(R (R Z6892 u6 6) u70 70),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z509,Z4324,Z509,Z509⟩,⟨(R u30 Z1324 30),Z5488,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2356,(R (R (R (R Z6993 u6 6) u70 70) u98 98) u104 104),Z2356,Z2356⟩,(R u30 Z3167 30)⟩,⟨⟨Z739,Z4594,Z739,Z739⟩,⟨(R u30 Z1508 30),(R (R Z5698 u56 56) u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7176 u77 77),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3317⟩,⟨⟨Z920,(R Z5063 u36 36),Z920,Z920⟩,⟨Z1797,(R (R Z6029 u6 6) u70 70),Z1797,Z1797⟩,⟨Z2677,Z7789,Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z4128,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u21 Z1152 21),Z5215,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2211,(R (R Z6912 u6 6) u70 70),Z2211,Z2211⟩,(R u57 Z2952 57)⟩,⟨⟨Z560,Z4392,Z560,Z560⟩,⟨(R u91 Z1381 91),(R (R Z5555 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R (R (R Z7012 u6 6) u70 70) u104 104),Z2388,Z2388⟩,(R Z3210 u94 94)⟩,⟨⟨Z777,Z4666,Z777,Z777⟩,⟨(R u30 Z1526 30),(R (R Z5749 u56 56) u120 120),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2558,(R (R Z7371 u77 77) u104 104),Z2558,Z2558⟩,Z3415⟩,⟨⟨(R u27 Z945 27),Z5090,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1890 101),(R (R Z6053 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u37 Z2714 37),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z5123 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u37 Z1969 37),(R (R Z6087 u6 6) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2796⟩,⟨⟨(R u1 Z411 1),Z4180,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1204 8),(R (R Z5386 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6937 u6 6) u70 70),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z640 u5 5),Z4480,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1403 27),(R Z5611 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,Z7047,Z2435,Z2435⟩,Z3265⟩,⟨⟨Z816,Z4912,Z816,Z816⟩,⟨Z1631,Z5808,Z1631,Z1631⟩,⟨Z2604,Z7478,Z2604,Z2604⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1051 21),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2093 121),(R Z6534 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2831 u56 56)⟩,⟨⟨Z488,Z4264,Z488,Z488⟩,⟨(R (R Z1252 u72 72) u120 120),Z5452,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2325 u77 77),(R (R Z6957 u6 6) u70 70),(R Z2325 u77 77),(R Z2325 u77 77)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z4544,(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R u21 Z1467 21),(R (R Z5659 u56 56) u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2451,Z7112,Z2451,Z2451⟩,Z3297⟩,⟨⟨Z898,(R Z5018 u36 36),Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5849 u56 56) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R Z7665 u104 104),Z2646,Z2646⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z5180,Z1108,Z1108⟩,⟨Z2135,(R (R Z6897 u6 6) u70 70),Z2135,Z2135⟩,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z522 27),Z4348,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1353,(R (R Z5495 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2367,(R (R (R Z6998 u6 6) u70 70) u98 98),Z2367,Z2367⟩,(R u30 Z3178 30)⟩,⟨⟨Z757,Z4610,Z757,Z757⟩,⟨(R u30 Z1512 30),Z5719,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u121 Z2516 121),Z7232,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3326⟩,⟨⟨Z925,Z5067,Z925,Z925⟩,⟨Z1814,(R (R Z6034 u6 6) u70 70),Z1814,Z1814⟩,⟨Z2687,(R Z7810 u104 104),Z2687,Z2687⟩,Z3651⟩⟩,⟨⟨⟨(R u8 Z306 8),Z4140,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u21 Z1164 21),Z5256,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2220 u108 108),(R (R Z6916 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u44 Z581 44),Z4412,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u91 Z1385 91),Z5574,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R (R Z7022 u6 6) u70 70),Z2401,Z2401⟩,Z3234⟩,⟨⟨(R u8 Z785 8),(R (R Z4680 u56 56) u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1571 27),(R Z5763 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2568,(R Z7424 u98 98),Z2568,Z2568⟩,Z3443⟩,⟨⟨(R u91 Z971 91),Z5096,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),(R (R (R Z6061 u6 6) u70 70) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2729 101),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z5106,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),(R (R Z6068 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2753⟩,⟨⟨(R Z347 u72 72),(R Z4150 u36 36),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1184,(R (R Z5294 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u44 Z2227 44),(R (R (R Z6923 u6 6) u70 70) u77 77),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z602 68),Z4440,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1391 91),Z5587,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,(R (R Z7027 u6 6) u70 70),Z2414,Z2414⟩,Z3246⟩,⟨⟨(R u8 Z794 8),(R (R Z4714 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),(R (R (R Z5775 u36 36) u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2582,Z7430,Z2582,Z2582⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1027 68),Z5131,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1974 37),(R (R Z6096 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2801 u120 120)⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨(R u8 Z1215 8),(R (R Z5408 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2285 37),(R (R Z6943 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3089⟩,⟨⟨Z672,(R (R Z4500 u56 56) u120 120),Z672,Z672⟩,⟨(R u91 Z1425 91),Z5636,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2440 44),Z7068,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3274⟩,⟨⟨(R Z827 u72 72),(R (R Z4962 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1650,(R (R Z5819 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2623,(R Z7542 u104 104),Z2623,Z2623⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5161 u56 56) u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R Z6618 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2856 u120 120)⟩,⟨⟨Z498,Z4286,Z498,Z498⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5467 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,(R (R Z6976 u6 6) u70 70),Z2345,Z2345⟩,(R u121 Z3142 121)⟩,⟨⟨Z726,(R Z4562 u36 36),Z726,Z726⟩,⟨(R u30 Z1501 30),(R (R Z5676 u56 56) u120 120),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2464,(R Z7133 u98 98),Z2464,Z2464⟩,Z3309⟩,⟨⟨Z909,(R (R Z5032 u56 56) u120 120),Z909,Z909⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5859 u56 56) u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,Z7685,Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4092,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z5188 u56 56) u120 120),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6902 u6 6) u70 70),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z546 91),Z4362,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1358 u94 94),(R (R Z5504 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2376,(R (R Z7004 u6 6) u70 70),Z2376,Z2376⟩,Z3196⟩,⟨⟨Z770,Z4638,Z770,Z770⟩,⟨(R u30 Z1517 30),Z5736,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2541,(R Z7317 u77 77),Z2541,Z2541⟩,Z3385⟩,⟨⟨Z930,Z5079,Z930,Z930⟩,⟨(R u37 Z1879 37),(R (R (R Z6040 u6 6) u70 70) u77 77),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2695 u120 120),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1004,Z5112,Z1004,Z1004⟩,⟨(R u101 Z1904 101),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨Z352,Z4158,Z352,Z352⟩,⟨(R Z1196 u85 85),Z5334,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2235 44),(R (R (R Z6928 u6 6) u70 70) u77 77),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2999⟩,⟨⟨(R Z614 u108 108),(R (R Z4456 u56 56) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1396 27),Z5596,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R (R Z7031 u6 6) u70 70),Z2427,Z2427⟩,Z3257⟩,⟨⟨Z804,(R (R Z4720 u56 56) u120 120),Z804,Z804⟩,⟨(R u91 Z1596 91),(R (R (R Z5785 u36 36) u56 56) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2591 u98 98),(R Z7450 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1031 68),Z5136,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1998 101),(R (R Z6100 u6 6) u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2805 u120 120)⟩,⟨⟨Z480,(R Z4216 u36 36),Z480,Z480⟩,⟨Z1229,Z5431,Z1229,Z1229⟩,⟨(R u37 Z2294 37),(R (R (R Z6949 u6 6) u70 70) u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z678,Z4512,Z678,Z678⟩,⟨(R u91 Z1429 91),(R (R Z5647 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,Z7077,Z2444,Z2444⟩,Z3283⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4991,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1654 u94 94),Z5829,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,(R Z7649 u98 98),Z2632,Z2632⟩,Z3525⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u21 Z1096 21),Z5172,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2119 44),(R (R Z6887 u6 6) u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2931 121)⟩,⟨⟨Z506,Z4308,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5481,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R (R Z6980 u6 6) u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z733,(R Z4580 u36 36),Z733,Z733⟩,⟨(R u30 Z1505 30),Z5693,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7162,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R Z3314 u120 120)⟩,⟨⟨Z914,(R (R Z5052 u56 56) u120 120),Z914,Z914⟩,⟨(R Z1786 u36 36),(R (R Z5870 u56 56) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7771 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3637⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4112,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5192,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u44 Z2172 44),(R (R Z6908 u6 6) u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z555 91),Z4380,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5525,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,(R (R Z7008 u6 6) u70 70),Z2380,Z2380⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z774 u77 77),(R (R Z4660 u56 56) u120 120),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1521 30),(R (R Z5743 u56 56) u120 120),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2553,(R Z7339 u77 77),Z2553,Z2553⟩,Z3403⟩,⟨⟨Z934,Z5086,Z934,Z934⟩,⟨(R u37 Z1885 37),(R (R Z6044 u6 6) u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2700,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1015 u4 4),(R Z5117 u36 36),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1960 37),(R (R Z6084 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2784⟩,⟨⟨(R u8 Z373 8),(R (R Z4174 u56 56) u120 120),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1200 u85 85),Z5361,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6932 u6 6) u70 70),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z631,Z4470,Z631,Z631⟩,⟨(R u27 Z1400 27),Z5602,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R Z7035 u6 6) u70 70),Z2432,Z2432⟩,Z3262⟩,⟨⟨Z810,Z4728,Z810,Z810⟩,⟨(R u30 Z1620 30),(R (R Z5798 u56 56) u120 120),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2595,(R Z7464 u104 104),Z2595,Z2595⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1035 68),(R Z5148 u36 36),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6276 u77 77),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R Z2827 u56 56)⟩,⟨⟨Z484,(R (R Z4240 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1249 u120 120),Z5441,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2310 101),(R (R Z6954 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u30 Z687 30),(R (R Z4538 u56 56) u120 120),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5654,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R u44 Z2448 44),(R Z7108 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3293⟩,⟨⟨Z883,Z5010,Z883,Z883⟩,⟨(R Z1658 u94 94),(R (R Z5843 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2642,(R Z7661 u104 104),Z2642,Z2642⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1102 21),Z5177,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2131 44),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2935 121)⟩,⟨⟨Z510,Z4328,Z510,Z510⟩,⟨(R u30 Z1325 30),(R (R Z5490 u56 56) u120 120),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2358,(R (R (R Z6995 u6 6) u70 70) u98 98),Z2358,Z2358⟩,Z3169⟩,⟨⟨Z744,Z4596,Z744,Z744⟩,⟨(R u30 Z1509 30),Z5700,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7180 u77 77) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3321⟩,⟨⟨Z921,Z5064,Z921,Z921⟩,⟨Z1799,(R (R Z6030 u6 6) u70 70),Z1799,Z1799⟩,⟨Z2681,Z7790,Z2681,Z2681⟩,Z3645⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z4130,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨Z1158,Z5221,Z1158,Z1158⟩,⟨Z2214,(R (R Z6913 u6 6) u70 70),Z2214,Z2214⟩,(R u57 Z2953 57)⟩,⟨⟨Z565,Z4396,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5557,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2389,Z2389⟩,Z3211⟩,⟨⟨(R u8 Z779 8),Z4670,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1553,(R Z5756 u36 36),Z1553,Z1553⟩,⟨Z2560,(R (R Z7376 u77 77) u104 104),Z2560,Z2560⟩,Z3417⟩,⟨⟨(R u91 Z964 91),Z5091,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R (R Z6054 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1021 68),Z5125,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1970 37),(R (R Z6088 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2797⟩,⟨⟨Z429,Z4182,Z429,Z429⟩,⟨(R u8 Z1207 8),Z5387,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2276,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2276,Z2276⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z642 u5 5),Z4484,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1421 91),(R (R (R Z5613 u36 36) u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2436 44),(R Z7053 u77 77),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3267⟩,⟨⟨Z819,Z4914,Z819,Z819⟩,⟨Z1640,(R (R Z5812 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2606,Z7481,Z2606,Z2606⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3839,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1055 21),(R Z5155 u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u121 Z2096 121),(R Z6550 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2850⟩,⟨⟨Z491,Z4268,Z491,Z491⟩,⟨(R (R Z1253 u72 72) u120 120),Z5457,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2329,(R (R Z6958 u6 6) u70 70),Z2329,Z2329⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z4546,(R (R (R Z721 u70 70) u77 77) u94 94),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z5661,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R u44 Z2452 44),Z7113,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3300⟩,⟨⟨Z901,Z5021,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5851,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z7674,Z2647,Z2647⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1110 30),Z5181,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2150,(R (R Z6898 u6 6) u70 70),Z2150,Z2150⟩,(R u121 Z2939 121)⟩,⟨⟨(R u27 Z524 27),(R (R Z4354 u56 56) u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1354 u94 94),Z5496,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2368,(R (R (R Z6999 u6 6) u70 70) u98 98),Z2368,Z2368⟩,Z3186⟩,⟨⟨Z758,Z4612,Z758,Z758⟩,⟨(R u30 Z1513 30),(R (R Z5721 u56 56) u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u121 Z2523 121),(R Z7266 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3339⟩,⟨⟨Z926,(R (R Z5069 u56 56) u120 120),Z926,Z926⟩,⟨Z1815,(R (R Z6036 u6 6) u70 70),Z1815,Z1815⟩,⟨Z2688,(R Z7811 u104 104),Z2688,Z2688⟩,Z3661⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4142,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨(R Z2221 u108 108),(R (R (R Z6917 u6 6) u70 70) u77 77),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u44 Z584 44),Z4416,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1387 91),(R (R Z5577 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2403,(R (R Z7023 u6 6) u70 70),Z2403,Z2403⟩,Z3239⟩,⟨⟨(R u8 Z786 8),Z4684,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1572 27),(R (R (R Z5764 u36 36) u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2571,Z7425,Z2571,Z2571⟩,Z3445⟩,⟨⟨(R u91 Z973 91),(R (R Z5098 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),(R (R (R Z6062 u6 6) u70 70) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2732 101),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z985,Z5108,Z985,Z985⟩,⟨(R u101 Z1901 101),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2758⟩,⟨⟨(R Z348 u72 72),(R Z4152 u36 36),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1193,(R (R Z5308 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u44 Z2229 44),(R (R (R (R Z6924 u6 6) u70 70) u77 77) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z603,Z4444,Z603,Z603⟩,⟨(R u91 Z1392 91),Z5589,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,(R (R Z7028 u6 6) u70 70),Z2415,Z2415⟩,Z3247⟩,⟨⟨Z796,(R (R Z4716 u56 56) u120 120),Z796,Z796⟩,⟨(R u91 Z1590 91),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,Z7431,Z2585,Z2585⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,Z5132,Z1028,Z1028⟩,⟨(R u101 Z1995 101),(R (R Z6097 u6 6) u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2802 u120 120)⟩,⟨⟨Z471,Z4208,Z471,Z471⟩,⟨(R u8 Z1218 8),(R (R Z5412 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2287 37),(R (R Z6944 u6 6) u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3096⟩,⟨⟨(R u30 Z674 30),Z4502,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1426 91),Z5637,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2441 44),Z7070,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3276⟩,⟨⟨(R Z828 u72 72),(R (R Z4975 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1651,Z5820,Z1651,Z1651⟩,⟨Z2626,(R Z7643 u98 98),Z2626,Z2626⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5162,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2112,(R (R Z6884 u6 6) u70 70),Z2112,Z2112⟩,(R Z2857 u120 120)⟩,⟨⟨Z499,Z4292,Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R (R Z6977 u6 6) u70 70),Z2348,Z2348⟩,(R u121 Z3143 121)⟩,⟨⟨Z728,(R (R (R Z4574 u36 36) u56 56) u120 120),Z728,Z728⟩,⟨(R u30 Z1502 30),(R (R Z5689 u56 56) u120 120),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2465,Z7140,Z2465,Z2465⟩,(R Z3311 u120 120)⟩,⟨⟨Z910,Z5033,Z910,Z910⟩,⟨(R (R Z1735 u36 36) u38 38),Z5860,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7742 u98 98) u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4094,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R (R Z1144 u70 70) u85 85),(R (R Z5189 u56 56) u120 120),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z2168 u98 98),(R (R Z6903 u6 6) u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z548 91),Z4368,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1364 27),(R (R Z5505 u56 56) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2377,(R (R Z7005 u6 6) u70 70),Z2377,Z2377⟩,Z3198⟩,⟨⟨(R Z771 u77 77),Z4640,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1518 30),(R (R Z5739 u56 56) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2542,(R (R Z7333 u77 77) u98 98),Z2542,Z2542⟩,Z3388⟩,⟨⟨Z931,Z5081,Z931,Z931⟩,⟨(R u37 Z1880 37),(R (R Z6041 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2696 u120 120),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1012 u4 4),Z5113,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1939 101),(R (R Z6078 u6 6) u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨(R u8 Z361 8),Z4160,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R Z1197 u85 85),(R (R Z5336 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2236 44),(R (R (R Z6929 u6 6) u70 70) u77 77),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨(R u27 Z1397 27),Z5599,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R (R Z7032 u6 6) u70 70),Z2429,Z2429⟩,Z3258⟩,⟨⟨Z806,Z4722,Z806,Z806⟩,⟨(R u91 Z1597 91),Z5789,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2592 u98 98),(R Z7453 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1032 68),Z5141,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1999 101),(R Z6138 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2806⟩,⟨⟨Z481,Z4220,Z481,Z481⟩,⟨Z1232,Z5432,Z1232,Z1232⟩,⟨(R u37 Z2296 37),(R (R Z6950 u6 6) u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u30 Z681 30),Z4520,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1430 91),(R (R Z5648 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,Z7078,Z2445,Z2445⟩,(R Z3285 u56 56)⟩,⟨⟨(R u65 Z859 65),(R (R Z4998 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1655 u94 94),(R (R Z5832 u56 56) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2633,(R Z7650 u98 98),Z2633,Z2633⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R (R Z5174 u56 56) u120 120),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u44 Z2128 44),(R (R Z6889 u6 6) u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2932 121)⟩,⟨⟨Z507,Z4320,Z507,Z507⟩,⟨Z1307,(R (R Z5484 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R Z6981 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3155⟩,⟨⟨Z737,(R Z4584 u36 36),Z737,Z737⟩,⟨(R u30 Z1506 30),(R (R Z5694 u56 56) u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7165,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R Z3315 u120 120)⟩,⟨⟨Z916,Z5058,Z916,Z916⟩,⟨(R Z1787 u36 36),(R (R Z5871 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2675,(R Z7774 u104 104),Z2675,Z2675⟩,Z3639⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4116,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1148,(R (R Z5204 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z2175 44),(R (R (R Z6909 u6 6) u70 70) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z557 91),(R Z4384 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R (R Z5528 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2381,Z2381⟩,(R Z3208 u94 94)⟩,⟨⟨Z775,Z4662,Z775,Z775⟩,⟨(R u30 Z1522 30),(R (R Z5747 u56 56) u120 120),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2554,(R (R (R Z7354 u77 77) u98 98) u104 104),Z2554,Z2554⟩,Z3412⟩,⟨⟨Z935,Z5088,Z935,Z935⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6046 u6 6) u70 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u37 Z2703 37),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,Z5118,Z1016,Z1016⟩,⟨(R u37 Z1961 37),(R (R Z6085 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2786⟩,⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),(R (R Z4176 u56 56) u120 120),(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨Z1201,(R (R Z5369 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6934 u6 6) u70 70),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z637,Z4472,Z637,Z637⟩,⟨(R u27 Z1401 27),(R (R Z5604 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R (R Z7036 u6 6) u70 70),Z2433,Z2433⟩,Z3263⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨(R u30 Z1621 30),Z5799,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2600,(R Z7467 u104 104),Z2600,Z2600⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨Z1037,(R Z5150 u36 36),Z1037,Z1037⟩,⟨(R u57 Z2067 57),(R Z6454 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2829 u56 56)⟩,⟨⟨Z485,Z4248,Z485,Z485⟩,⟨(R (R Z1250 u72 72) u120 120),Z5443,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2313 101),(R (R Z6955 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u30 Z690 30),(R (R Z4540 u56 56) u120 120),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5655,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2449,Z7109,Z2449,Z2449⟩,Z3294⟩,⟨⟨Z894,(R Z5013 u36 36),Z894,Z894⟩,⟨Z1659,(R (R Z5847 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2644,(R Z7662 u104 104),Z2644,Z2644⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3888,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5178,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u44 Z2132 44),(R (R Z6895 u6 6) u70 70),(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z511,Z4336,Z511,Z511⟩,⟨Z1331,Z5492,Z1331,Z1331⟩,⟨Z2362,(R (R (R Z6996 u6 6) u70 70) u98 98),Z2362,Z2362⟩,(R u30 Z3173 30)⟩,⟨⟨Z747,Z4600,Z747,Z747⟩,⟨(R u30 Z1510 30),(R (R Z5702 u56 56) u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u57 Z2490 57),(R Z7228 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3323⟩,⟨⟨Z922,Z5065,Z922,Z922⟩,⟨Z1801,(R (R Z6031 u6 6) u70 70),Z1801,Z1801⟩,⟨Z2682,(R Z7803 u104 104),Z2682,Z2682⟩,Z3647⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4132,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1162 21),(R (R Z5231 u56 56) u120 120),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2217 u108 108),(R (R Z6914 u6 6) u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u44 Z572 44),(R (R Z4406 u56 56) u120 120),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1383 91),(R (R Z5568 u56 56) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2392,Z2392⟩,Z3219⟩,⟨⟨Z783,Z4672,Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2561,(R Z7401 u98 98),Z2561,Z2561⟩,Z3434⟩,⟨⟨(R u91 Z967 91),(R Z5092 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),(R (R Z6055 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u37 (R u21 Z2719 21) 37),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z5127,Z1022,Z1022⟩,⟨(R u37 Z1971 37),(R (R Z6090 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2798⟩,⟨⟨(R u65 Z434 65),Z4188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1209 8),(R (R Z5393 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z2278 37),(R (R Z6940 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3052⟩,⟨⟨(R Z643 u5 5),Z4486,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1422 91),(R (R Z5621 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2437,(R Z7056 u77 77),Z2437,Z2437⟩,Z3268⟩,⟨⟨Z822,(R (R Z4917 u56 56) u120 120),Z822,Z822⟩,⟨Z1641,(R (R Z5813 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2613,Z7482,Z2613,Z2613⟩,Z3512⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u21 Z1060 21),Z5157,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u121 Z2100 121),(R Z6560 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2853 u120 120)⟩,⟨⟨Z495,Z4272,Z495,Z495⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5460 u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2339,(R (R (R Z6972 u6 6) u70 70) u98 98),Z2339,Z2339⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z4548,(R (R (R Z722 u70 70) u77 77) u94 94),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5665 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u44 Z2453 44),Z7114,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3302⟩,⟨⟨Z904,Z5022,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5853 u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,Z7676,Z2649,Z2649⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4068,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u30 Z1113 30),Z5182,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2162,(R (R Z6899 u6 6) u70 70),Z2162,Z2162⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z528 27),(R (R Z4356 u56 56) u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1355 u94 94),Z5497,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2369,(R (R (R Z7000 u6 6) u70 70) u98 98),Z2369,Z2369⟩,Z3187⟩,⟨⟨Z759,Z4614,Z759,Z759⟩,⟨(R u30 Z1514 30),Z5723,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u121 Z2525 121),(R Z7295 u77 77),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3341⟩,⟨⟨Z927,Z5070,Z927,Z927⟩,⟨Z1817,(R (R (R Z6037 u6 6) u70 70) u77 77),Z1817,Z1817⟩,⟨Z2689,(R Z7813 u104 104),Z2689,Z2689⟩,Z3663⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4144,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1181,(R Z5272 u36 36),Z1181,Z1181⟩,⟨Z2222,(R (R (R Z6918 u6 6) u70 70) u77 77),Z2222,Z2222⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z586 u4 4),Z4422,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1388 91),(R (R Z5581 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2404,(R (R Z7024 u6 6) u70 70),Z2404,Z2404⟩,Z3240⟩,⟨⟨Z787,(R (R Z4696 u56 56) u120 120),Z787,Z787⟩,⟨(R u91 Z1580 91),(R Z5765 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,(R Z7426 u104 104),Z2574,Z2574⟩,Z3446⟩,⟨⟨(R u91 Z977 91),Z5100,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),(R (R (R Z6063 u6 6) u70 70) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2734 101),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5110,Z989,Z989⟩,⟨(R u101 Z1902 101),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2771⟩,⟨⟨(R Z349 u72 72),Z4154,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1194,Z5312,Z1194,Z1194⟩,⟨(R u44 Z2230 44),(R (R (R Z6926 u6 6) u70 70) u77 77),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z605 68),Z4448,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1393 91),Z5591,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z7029 u6 6) u70 70),Z2418,Z2418⟩,Z3251⟩,⟨⟨(R u8 Z797 8),(R (R Z4718 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1591 91),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2588 u98 98),Z7432,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1029 68),(R (R Z5134 u56 56) u120 120),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1996 101),(R (R Z6098 u6 6) u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2803 u120 120)⟩,⟨⟨Z475,Z4210,Z475,Z475⟩,⟨(R Z1223 u56 56),(R (R Z5414 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2290 37),(R (R Z6945 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z675,Z4504,Z675,Z675⟩,⟨(R u91 Z1427 91),(R (R Z5639 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2442 44),(R Z7074 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3277⟩,⟨⟨(R Z829 u72 72),Z4980,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1652,(R (R Z5824 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2627,(R (R Z7644 u98 98) u104 104),Z2627,Z2627⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5165,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2117,(R (R (R Z6885 u6 6) u70 70) u77 77),Z2117,Z2117⟩,(R u57 Z2929 57)⟩,⟨⟨Z501,(R (R Z4300 u56 56) u120 120),Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5470 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z6978 u6 6) u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z731,(R (R (R Z4576 u36 36) u56 56) u120 120),Z731,Z731⟩,⟨(R u30 Z1503 30),Z5690,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2471,(R Z7148 u104 104),Z2471,Z2471⟩,(R Z3312 u120 120)⟩,⟨⟨Z911,Z5039,Z911,Z911⟩,⟨(R Z1737 u38 38),(R (R Z5863 u56 56) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7745 u98 98) u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4096,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u94 94),Z5190,(R (R (R Z1145 u70 70) u85 85) u94 94),(R (R (R Z1145 u70 70) u85 85) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6905 u6 6) u70 70),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2946⟩,⟨⟨(R u91 Z550 91),Z4374,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),Z5514,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2378,(R (R Z7006 u6 6) u70 70),Z2378,Z2378⟩,Z3201⟩,⟨⟨(R Z772 u77 77),Z4644,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1519 30),Z5740,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2547,(R (R Z7335 u77 77) u104 104),Z2547,Z2547⟩,Z3390⟩,⟨⟨Z932,Z5082,Z932,Z932⟩,⟨(R u37 Z1882 37),(R (R Z6042 u6 6) u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2698 u120 120),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1013 u4 4),Z5115,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1958,(R (R Z6080 u6 6) u70 70),Z1958,Z1958⟩,(R Z2778 u38 38)⟩,⟨⟨(R u8 Z362 8),Z4162,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1198 u85 85),Z5357,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2239 44),(R (R (R Z6930 u6 6) u70 70) u77 77),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z622,Z4464,Z622,Z622⟩,⟨(R u27 Z1398 27),Z5600,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R Z7033 u6 6) u70 70),Z2430,Z2430⟩,Z3259⟩,⟨⟨Z807,Z4724,Z807,Z807⟩,⟨(R u91 Z1598 91),(R (R Z5792 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2593 u98 98),(R Z7462 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1033,(R (R Z5144 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u101 Z2000 101),Z6210,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2817⟩,⟨⟨Z482,Z4226,Z482,Z482⟩,⟨Z1238,Z5436,Z1238,Z1238⟩,⟨(R u101 Z2304 101),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u30 Z683 30),Z4526,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1446,(R (R Z5649 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u44 Z2446 44),Z7079,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u65 Z866 65),Z4999,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1656 u94 94),(R (R Z5834 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2639,(R Z7652 u104 104),Z2639,Z2639⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1099 21),Z5175,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2129 44),(R (R (R Z6891 u6 6) u70 70) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z508,Z4322,Z508,Z508⟩,⟨(R u30 Z1318 30),Z5487,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2355 u38 38),(R (R (R Z6992 u6 6) u70 70) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3158⟩,⟨⟨Z738,Z4592,Z738,Z738⟩,⟨(R u30 Z1507 30),Z5695,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2485 u104 104),Z7168,(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3316 u120 120)⟩,⟨⟨Z918,Z5061,Z918,Z918⟩,⟨(R Z1788 u36 36),(R (R Z5878 u6 6) u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2676,(R Z7775 u104 104),Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z191 68),Z4126,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u21 Z1151 21),Z5214,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2207,(R (R Z6911 u6 6) u70 70),Z2207,Z2207⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z558 91),Z4388,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R (R Z5538 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2382,Z2382⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z776 u77 77),Z4664,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1524 30),(R (R Z5748 u56 56) u120 120),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2557,(R (R Z7356 u77 77) u98 98),Z2557,Z2557⟩,Z3413⟩,⟨⟨(R u27 Z941 27),Z5089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1889 101),(R (R Z6048 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1018 68),Z5120,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1962 37),(R (R Z6086 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2788⟩,⟨⟨(R u8 (R (R Z379 u4 4) u6 6) 8),Z4178,(R u8 (R (R Z379 u4 4) u6 6) 8),(R u8 (R (R Z379 u4 4) u6 6) 8)⟩,⟨Z1202,(R (R (R Z5378 u36 36) u56 56) u120 120),Z1202,Z1202⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z6936 u6 6) u70 70) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z639 u5 5),(R Z4474 u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1402 27),Z5606,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R Z7037 u77 77),Z2434,Z2434⟩,Z3264⟩,⟨⟨Z815,Z4909,Z815,Z815⟩,⟨(R u30 Z1622 30),(R (R Z5803 u56 56) u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2601,Z7474,Z2601,Z2601⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1044 21),(R Z5151 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2080 57),(R Z6462 u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R Z2830 u56 56)⟩,⟨⟨Z486,Z4256,Z486,Z486⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5450 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z2316 101),(R (R Z6956 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z710,Z4542,Z710,Z710⟩,⟨(R u21 Z1461 21),Z5656,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2450,(R Z7110 u104 104),Z2450,Z2450⟩,Z3296⟩,⟨⟨Z896,(R Z5014 u36 36),Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5848 u56 56) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2645,(R Z7663 u104 104),Z2645,Z2645⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3891,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1106 30),(R (R Z5179 u56 56) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u44 Z2133 44),(R (R Z6896 u6 6) u70 70),(R u44 Z2133 44),(R u44 Z2133 44)⟩,(R u121 Z2937 121)⟩,⟨⟨Z512,Z4344,Z512,Z512⟩,⟨Z1347,Z5493,Z1347,Z1347⟩,⟨Z2365,(R (R (R Z6997 u6 6) u70 70) u98 98),Z2365,Z2365⟩,(R u30 Z3174 30)⟩,⟨⟨Z755,(R (R Z4608 u56 56) u120 120),Z755,Z755⟩,⟨(R u30 Z1511 30),(R (R Z5703 u56 56) u120 120),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u57 Z2493 57),(R Z7230 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3325⟩,⟨⟨Z924,Z5066,Z924,Z924⟩,⟨Z1813,(R (R Z6032 u6 6) u70 70),Z1813,Z1813⟩,⟨Z2683,(R Z7807 u104 104),Z2683,Z2683⟩,Z3649⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,⟨(R u21 Z1163 21),(R (R Z5243 u56 56) u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2219 u108 108),(R (R Z6915 u6 6) u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u44 Z578 44),(R (R Z4408 u56 56) u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1384 91),Z5570,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2394,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2394,Z2394⟩,Z3233⟩,⟨⟨Z784,(R (R Z4678 u56 56) u120 120),Z784,Z784⟩,⟨(R u27 Z1564 27),(R Z5761 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,Z7408,Z2563,Z2563⟩,Z3441⟩,⟨⟨(R u91 Z970 91),Z5095,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1893 101),(R (R Z6056 u6 6) u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u37 (R u21 Z2720 21) 37),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1025 68),(R Z5128 u36 36),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1972 37),(R (R Z6092 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2799⟩,⟨⟨(R u65 Z441 65),Z4198,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1212,(R (R Z5399 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u37 Z2281 37),(R (R Z6941 u6 6) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z644 u5 5),Z4488,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1423 91),Z5624,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,(R (R Z7060 u77 77) u104 104),Z2438,Z2438⟩,Z3270⟩,⟨⟨(R Z824 u72 72),(R (R Z4948 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1642,Z5814,Z1642,Z1642⟩,⟨Z2616,Z7488,Z2616,Z2616⟩,Z3515⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5158,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R Z6570 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2854 u120 120)⟩,⟨⟨Z496,Z4278,Z496,Z496⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5462,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,(R (R Z6973 u6 6) u70 70),Z2341,Z2341⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4550,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5669 u36 36),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R u44 Z2454 44),Z7115,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3303⟩,⟨⟨Z906,Z5026,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5857 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,Z7680,Z2651,Z2651⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4078,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1134,(R (R Z5183 u56 56) u120 120),Z1134,Z1134⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6900 u6 6) u70 70),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z541 91),Z4358,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u94 94),(R (R Z5499 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2371,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2371,Z2371⟩,Z3192⟩,⟨⟨Z760,Z4624,Z760,Z760⟩,⟨(R u30 Z1515 30),Z5730,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2529 121),(R (R Z7297 u77 77) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨Z928,Z5072,Z928,Z928⟩,⟨(R u68 Z1854 68),(R (R (R Z6038 u6 6) u70 70) u77 77),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2693,(R Z7817 u104 104),Z2693,Z2693⟩,Z3665⟩⟩,⟨⟨⟨Z345,Z4146,Z345,Z345⟩,⟨Z1182,(R (R (R Z5273 u36 36) u56 56) u120 120),Z1182,Z1182⟩,⟨(R u44 Z2224 44),(R (R (R Z6920 u6 6) u70 70) u77 77),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z593 68),Z4424,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1389 91),(R (R Z5582 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R (R Z7025 u6 6) u70 70),Z2406,Z2406⟩,Z3241⟩,⟨⟨(R u8 Z788 8),(R (R Z4710 u56 56) u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1584 91),(R (R (R Z5770 u36 36) u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,Z7428,Z2578,Z2578⟩,Z3447⟩,⟨⟨(R u91 Z979 91),Z5103,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1897 101),(R (R (R Z6064 u6 6) u70 70) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u101 Z2738 101),Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32015 ok32015)
