import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 10335338522) (lf 57349)) (node (lf 7084274890716363292816) (lf 1008913530995081268) (lf 1071978764487606342) (lf 7084274890716363292816)) (node (lf 17114341567) (lf 1135039058768003112) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382426148) (lf 1112496871911751728) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7379454317793767399558) (lf 3473723) (lf 8781442900588476366880) (lf 7379454317793767399558)) (node (lf 11342766217) (lf 1135043458626453624) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 1117002671233892410) (lf 1925325) (lf 1925325)) (node (lf 1126030764565946594) (lf 5682227753418909384712) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5838659603) (lf 3260781) (lf 90168543985700) (lf 5838659603)) (node (lf 132503030849681) (lf 9297996766251510611992) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419007622332438) (lf 999897532694511624) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007219) (lf 8781532959386884407304) (lf 2007219) (lf 2007219))) (node (node (lf 14832345243) (lf 109964250251288) (lf 882802289357127728) (lf 14832345243)) (node (lf 4362543129) (lf 1080987066340999196) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 135800424022048) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889607261) (lf 122055186694156) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 1597575) (lf 3162395) (lf 84667093450778) (lf 1597575)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 8781650099156684619868) (lf 29140078370853)) (node (lf 70922862567457) (lf 8265006130714777223212) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081079493) (lf 120952453562419) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 918828891648401540) (lf 3211591) (lf 1062937480237989920) (lf 918828891648401540)) (node (lf 33538393350157) (lf 1026916382216585262) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 8265105220901695832128) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 7231817306008113594376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261038684137005064) (lf 3408249) (lf 11811733552) (lf 1261038684137005064)) (node (lf 8855301943827363070096) (lf 8486213928416270598172) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101239497) (lf 792710508217499660) (lf 15101239497) (lf 15101239497)) (node (lf 8389566517) (lf 990866693402886152) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777399830) (lf 1116999920441557020) (lf 8707863098672456384560) (lf 10551960982613777399830)) (node (lf 67624193466427) (lf 8264916051025648255006) (lf 67624193466427) (lf 67624193466427)) (node (lf 53332690001951) (lf 90163980427300) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104597410012) (lf 882782497476739084) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1155205) (lf 3195173) (lf 990876586591518746) (lf 1155205)) (node (lf 6641602578041397330052) (lf 138551888470140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 7084387489496965791790) (lf 1728707) (lf 1728707)) (node (lf 16175128777) (lf 1112519962998456388) (lf 16175128777) (lf 16175128777))) (node (node (lf 11879587985) (lf 3490133) (lf 96768029491236) (lf 11879587985)) (node (lf 1062946280693858444) (lf 1135012668878323776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 9150621006130030886998) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090855) (lf 6493992579054663139336) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269787) (lf 3211649) (lf 13153992772) (lf 1269787)) (node (lf 134702591025317) (lf 1080958479038251036) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 1062947927746248716) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 8191048000041778364428) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104918) (lf 954870334661230632) (lf 999920069864292412) (lf 8191210140627843104918)) (node (lf 33539064438813) (lf 9150449838557864919070) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371950412022486253726) (lf 135800692932644) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1148553160883421374) (lf 1071933684510752780) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1368199) (lf 3326257) (lf 96767761055776) (lf 1368199)) (node (lf 8486285992611741450374) (lf 131956428505099) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 8265006135112823734324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664420122792) (lf 129754385449040) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 12147990675) (lf 3375457) (lf 882795691481989156) (lf 12147990675)) (node (lf 26941189365801) (lf 8264898033328603856920) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 1112466082901360648) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 130851011411976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537319477275) (lf 116561319952468) (lf 1048656) (lf 33537319477275)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 135800021368858) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 6493992581253686394892) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910173) (lf 1026927928967725100) (lf 990899678751719492) (lf 106113677910173)) (node (lf 95509714816837451367415836) (lf 9150368779262130241576) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101304993) (lf 14764703795) (lf 15101304993) (lf 15101304993)) (node (lf 14167680482238152835136) (lf 7231844337501482516506) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 548869) (lf 3195149) (lf 129752707727386) (lf 548869)) (node (lf 8265006124671624741008) (lf 1135014320561684532) (lf 130850474541126) (lf 8265006124671624741008)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 990888681219186736) (lf 15906676963) (lf 15906676963))) (node (node (lf 1155085) (lf 3277117) (lf 1062937480237908000) (lf 1155085)) (node (lf 101716168319113) (lf 774711504548495400) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 8486529196882861523002) (lf 1794243) (lf 1794243)) (node (lf 68726792478765) (lf 630578718649188360) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671546515) (lf 3211631) (lf 1071946878650286116) (lf 10671546515)) (node (lf 106114751766673) (lf 9150593950447406153752) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038103) (lf 135798813884424) (lf 14967038103) (lf 14967038103)) (node (lf 2056403) (lf 999873890375745544) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 1135014318682636312) (lf 96762392526896) (lf 121506840682637)) (node (lf 8120639513) (lf 9150611967044938924060) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 990879885126164512) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492541) (lf 7231916387398939181068) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 873787397950718084) (lf 3490077) (lf 882790194058133530) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 131954483134528) (lf 1071986462277091436) (lf 88253503491431971867082756)) (node (lf 106115691323553) (lf 131954818514988) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 107764152582212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11745353873) (lf 3162443) (lf 999887084515360800) (lf 11745353873)) (node (lf 59927477723173) (lf 837768496401563700) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167084) (lf 8781343808202534502408) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88520954929289) (lf 3506553) (lf 129754184122416) (lf 88520954929289)) (node (lf 417827) (lf 6641584557038233780252) (lf 417827) (lf 417827)) (node (lf 14295834777) (lf 882803942651101196) (lf 14295834777) (lf 14295834777)) (node (lf 16980582645) (lf 8781713103371979554824) (lf 16980582645) (lf 16980582645))) (node (node (lf 122606352326811) (lf 878307491057238046) (lf 1062946277673500720) (lf 122606352326811)) (node (lf 11585104751532957909018) (lf 8264952079822667284510) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 98417297113124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726655) (lf 8707745985290935238668) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1613957) (lf 3408169) (lf 84670985928730) (lf 1613957)) (node (lf 8412526040113556504708) (lf 131955624009812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459212463387459588) (lf 1080987067548958766) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15503794345) (lf 16576544838) (lf 15503794345) (lf 15503794345))) (node (node (lf 97317584773257) (lf 3424599) (lf 11006509092) (lf 97317584773257)) (node (lf 11142328850567662002214) (lf 131956428898400) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8043744303020015894674) (lf 1117024664016584800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058031) (lf 8117306057544056471560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85232590957989897477251082) (lf 107212585435160) (lf 130855037943876) (lf 85232590957989897477251082)) (node (lf 466995) (lf 900818891990007836) (lf 466995) (lf 466995)) (node (lf 6241869851) (lf 1071955127001006092) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 6051252709085342334988) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 1035935127954047016) (lf 990899676335620164) (lf 53328528793629)) (node (lf 35738221977629) (lf 1080987066475216926) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051105) (lf 491571) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841345) (lf 8781641047976964751372) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188972292462395396) (lf 3473717) (lf 10738073632) (lf 1188972292462395396)) (node (lf 26940786663433) (lf 1144037463741677664) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 1135017069340753972) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664285675688) (lf 135805658841168) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14295670941) (lf 3375461) (lf 1071946878650122276) (lf 14295670941)) (node (lf 11215908654132681343016) (lf 6862972505321892069400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 9127223304) (lf 16443482325) (lf 16443482325)) (node (lf 974965) (lf 792708306576998408) (lf 974965) (lf 974965))) (node (node (lf 51131384569883) (lf 125357412974692) (lf 14764998748) (lf 51131384569883)) (node (lf 1564823) (lf 9150449837458353291292) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 990890334647713818) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 738667310071709708) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910161) (lf 1144021519279570988) (lf 8781713136357328388164) (lf 106113677910161)) (node (lf 4362592303) (lf 9150395800859894513704) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 14899634270) (lf 15369789603) (lf 15369789603)) (node (lf 3227907) (lf 720660611364814874) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 7231916395095520575514) (lf 286739)) (node (lf 10699552943005363372067) (lf 1008913531397734458) (lf 120954869743696) (lf 10699552943005363372067)) (node (lf 1581121) (lf 9150395803058917769260) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 1112511165563125808) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9887652997285959254020) (lf 3547567) (lf 8117450185926272122912) (lf 9887652997285959254020)) (node (lf 12416589993) (lf 783720902826508332) (lf 12416589993) (lf 12416589993)) (node (lf 14832738501) (lf 1144046259230720058) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441399517228) (lf 8117197971152999383048) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429642887) (lf 3359091) (lf 990882086565675044) (lf 14429642887)) (node (lf 132504104607913) (lf 9150620972045170425880) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711868629) (lf 738667308125552652) (lf 16711868629) (lf 16711868629)) (node (lf 9224480056518695862450) (lf 990866690986868744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022454295) (lf 878304192388087836) (lf 1071953475719970864) (lf 18144022454295)) (node (lf 12953526441) (lf 1135039057962696732) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 1071944679626792992) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852565098911132447113276) (lf 8191147079233580695564) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 8707745992987516633114) (lf 4630585349)) (node (lf 88255274414894044227608580) (lf 116561655914580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115624272032) (lf 1080987067414741036) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012121219110) (lf 990899682174271556) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 113261375783046) (lf 3211601) (lf 8191345248612301635616) (lf 113261375783046)) (node (lf 130304007577765) (lf 864793392700719162) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 1144046259633373248) (lf 1958095) (lf 1958095)) (node (lf 9298240007367613317292) (lf 720650711196762120) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1319065) (lf 3219847) (lf 573500) (lf 1319065)) (node (lf 1466531) (lf 8412471988117571960860) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 98415686582284) (lf 16711950489) (lf 16711950489)) (node (lf 16980549845) (lf 6051225687487578062860) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966595743) (lf 1135014319085289502) (lf 1071964470836232252) (lf 14966595743)) (node (lf 137451504287898) (lf 9297969747952281223198) (lf 137451504287898) (lf 137451504287898)) (node (lf 140202833862815) (lf 135800692539428) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 990868890010042380) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3522857) (lf 90170691190816) (lf 2617319431)) (node (lf 6912548903) (lf 1008923977362178134) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 7084387492795500675124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 129749620408371) (lf 16711983305) (lf 16711983305))) (node (node (lf 5570256915) (lf 3178845) (lf 130852890460196) (lf 5570256915)) (node (lf 131403519221927) (lf 139654084034686) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879364) (lf 9298276032309361573990) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452463) (lf 96766150443016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120407194837147) (lf 107213659177000) (lf 14898937926) (lf 120407194837147)) (node (lf 417815) (lf 8486313007608072929308) (lf 417815) (lf 417815)) (node (lf 6107586587) (lf 10335182874) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 7231844329804901122060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293661) (lf 1144021519011135528) (lf 107760730030148) (lf 53330676293661)) (node (lf 33538661785629) (lf 9150611968144450551838) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 13154803780) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 999876091680899084) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 84122371432581) (lf 3408183) (lf 130852622024736) (lf 84122371432581)) (node (lf 31339370061833) (lf 1144039662764933220) (lf 31339370061833) (lf 31339370061833)) (node (lf 876623) (lf 1144046258828066868) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 16576938064) (lf 8255283307) (lf 8255283307))) (node (node (lf 954862087250788484) (lf 3359079) (lf 8191237164420267802660) (lf 954862087250788484)) (node (lf 1369129474381414440) (lf 8412526029114077249560) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2007253) (lf 135798813327368) (lf 2007253) (lf 2007253)) (node (lf 1007667) (lf 74771488800776) (lf 1007667) (lf 1007667))) (node (node (lf 51131384569869) (lf 136349106503691) (lf 130857722298476) (lf 51131384569869)) (node (lf 2023575) (lf 131954818383900) (lf 2023575) (lf 2023575)) (node (lf 51133398294557) (lf 84670985691162) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114816747) (lf 8781388846397831544844) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863938201) (lf 1008913530592428078) (lf 129749620490310) (lf 123705863938201)) (node (lf 4228341791) (lf 8265006128515753967656) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 15838666860) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 738675005982015514) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 8191147086930162090010) (lf 1335429)) (node (lf 1351717) (lf 1144021520219095098) (lf 1071986461069115472) (lf 1351717)) (node (lf 35738222010417) (lf 1080966176693501996) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 96765613596720) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552868493) (lf 3260741) (lf 882793496485330976) (lf 112711552868493)) (node (lf 1417261) (lf 131952939237420) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 131954818678848) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 630578723212591112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31338296188937) (lf 3506547) (lf 1062939680603734052) (lf 31338296188937)) (node (lf 8855301943827497320616) (lf 6641539521041959993372) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255833) (lf 9395658764) (lf 15101255833) (lf 15101255833)) (node (lf 8121131093) (lf 74775381278728) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030448159) (lf 1008913529384468508) (lf 1071953475720052784) (lf 52231030448159)) (node (lf 16711622825) (lf 8486258965512056012830) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 12013830180) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105000128748) (lf 76970512056332) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 9463472261) (lf 3277089) (lf 999883785980395546) (lf 9463472261)) (node (lf 95119098552453) (lf 126457260564582) (lf 95119098552453) (lf 95119098552453)) (node (lf 1597507) (lf 1117024660526923820) (lf 1597507) (lf 1597507)) (node (lf 16175128805) (lf 1062957271447273523) (lf 16175128805) (lf 16175128805))) (node (node (lf 10805715085) (lf 3342673) (lf 8707863089876363362336) (lf 10805715085)) (node (lf 129754184655012) (lf 109964048859200) (lf 129754184655012) (lf 129754184655012)) (node (lf 184724396580942) (lf 138554572865660) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 8707583853505326350344) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349897) (lf 3539325) (lf 15838576700) (lf 101715631349897)) (node (lf 93091568025198314593337380) (lf 900814493943431196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253227672) (lf 999876089398845452) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443416757) (lf 7231817308207136849932) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579355) (lf 878300894658461736) (lf 129749620408380) (lf 14966579355)) (node (lf 68723839311931) (lf 9150422816960100646942) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265145767599913156766) (lf 1062939679261089828) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 76974404452364) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1122439) (lf 3211569) (lf 8117306070738196004896) (lf 1122439)) (node (lf 11745419427) (lf 1135024766928781398) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 8486340042399976734772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081577) (lf 8590909510) (lf 16712081577) (lf 16712081577))) (node (node (lf 1728659) (lf 3342685) (lf 8117360116132747804708) (lf 1728659)) (node (lf 16040452263) (lf 8486204919017992585240) (lf 16040452263) (lf 16040452263)) (node (lf 1531287651155091524) (lf 135799081689100) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 9372026984762365821102) (lf 9127460872) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983818403986) (lf 107214867136570) (lf 14764703824) (lf 981886983818403986)) (node (lf 1564857) (lf 1080966175619760156) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 84670381785114) (lf 16846135515) (lf 16846135515)) (node (lf 16712114361) (lf 8707583855704349605900) (lf 16712114361) (lf 16712114361))) (node (node (lf 10625756967207516225564) (lf 878307491996762156) (lf 107760730112068) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 8264916056523206393896) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12987084341976450596896) (lf 655411) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14167680482238421467232) (lf 6051252716781923729434) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 6198790635083801870468) (lf 3522871) (lf 792721500716531744) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 1144040762276560998) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063621130) (lf 1080969476167958586) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15906726115) (lf 1071977669606621276) (lf 15906726115) (lf 15906726115))) (node (node (lf 1677910035) (lf 3539303) (lf 990882084149575716) (lf 1677910035)) (node (lf 106114751783081) (lf 8264979098121896673304) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 98415418146824) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 882780298453483528) (lf 2023669) (lf 2023669))) (node (node (lf 10805813403) (lf 878294296514854936) (lf 96761721356336) (lf 10805813403)) (node (lf 3825639465) (lf 1080981568782778396) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 16577200160) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 107761535320076) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677861009) (lf 1135014320159031342) (lf 1062970465587003462) (lf 106113677861009)) (node (lf 8523341855) (lf 8486529186987256873000) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918533) (lf 1048627) (lf 64328745918533) (lf 64328745918533)) (node (lf 3424519) (lf 8781388854094412939290) (lf 3424519) (lf 3424519)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 10335420442) (lf 90117)) (node (lf 8264866511433774596240) (lf 1026927929504596020) (lf 122054381387846) (lf 8264866511433774596240)) (node (lf 12819325103) (lf 1144046258022760488) (lf 12819325103) (lf 12819325103)) (node (lf 13134568224772871192612) (lf 98418102419504) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 882793492458733600) (lf 7379454317793767399556)) (node (lf 101716705222821) (lf 1144050657881211000) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695939) (lf 1135017069743407162) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 6051162634893771505672) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3309933) (lf 990882084149657636) (lf 5838725143)) (node (lf 106114751766697) (lf 8265006119719660945432) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248573974) (lf 1062947927477813256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 882780302345797640) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 1008913529116033048) (lf 8117450194722365145136) (lf 121506572230797)) (node (lf 8120705081) (lf 9150593952646429409308) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441811996) (lf 87966299349024) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732019261) (lf 129751768203276) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1335443) (lf 3195163) (lf 990876586591354906) (lf 1335443)) (node (lf 55528357437477) (lf 1026927930309902400) (lf 999920072146010204) (lf 55528357437477)) (node (lf 70922862534689) (lf 1080969475228434476) (lf 70922862534689) (lf 70922862534689)) (node (lf 134706081079461) (lf 122052099407923) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 918828892453732493) (lf 3227975) (lf 1071944679626948640) (lf 918828892453732493)) (node (lf 59927477755949) (lf 1035923581471342638) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 9371909865326282195008) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 693629114103578632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780631) (lf 3424633) (lf 11811815472) (lf 10805780631)) (node (lf 1466419) (lf 9150296715071022415900) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 1112485874379390988) (lf 16711950549) (lf 16711950549)) (node (lf 7852564565) (lf 8707863076682223829000) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615255) (lf 1135014318951071772) (lf 8781650074967428808752) (lf 88521357615255)) (node (lf 67624059232283) (lf 9371720695450234617886) (lf 67624059232283) (lf 67624059232283)) (node (lf 69825498701855) (lf 98417297031204) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089087) (lf 882782498147827724) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 999883785980477466) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 139651400097918) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 8412553062806469427246) (lf 1859779) (lf 1859779)) (node (lf 16175128745) (lf 107764153057348) (lf 16175128745) (lf 16175128745))) (node (node (lf 88520417976457) (lf 3539285) (lf 11006345252) (lf 88520417976457)) (node (lf 1433647) (lf 1144019868133081152) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1144046261109768278) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735787) (lf 738665109706276872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 32437673631771) (lf 3277185) (lf 120959433146436) (lf 32437673631771)) (node (lf 16443187381) (lf 9150359765465805717532) (lf 16443187381) (lf 16443187381)) (node (lf 6376104027) (lf 1062926485860220940) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 8707556834106585333772) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 963877533915988008) (lf 1062970465587003452) (lf 1318945)) (node (lf 68723570860077) (lf 9371810767442782191646) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 11811577904) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 76974404534284) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3375413) (lf 10737909792) (lf 1122313)) (node (lf 1384489) (lf 131956429316192) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1080969475765305396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080990369708572840) (lf 129750358917200) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 12147990681) (lf 3440993) (lf 90164651589668) (lf 12147990681)) (node (lf 35737416622125) (lf 8486258962213521129496) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 738665109102297096) (lf 14832804051) (lf 14832804051)) (node (lf 16175194289) (lf 9127854088) (lf 16175194289) (lf 16175194289))) (node (node (lf 51129505521691) (lf 117660831580246) (lf 122060555403356) (lf 51129505521691)) (node (lf 1466535) (lf 8265006121918684200988) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 84667764465690) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 738667308729532428) (lf 8389615707) (lf 8389615707))) (node (node (lf 123705863954589) (lf 131954482970668) (lf 8707863109667572662340) (lf 123705863954589)) (node (lf 95509714830349899516968988) (lf 6862999535715749363752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709958095008) (lf 14765416540) (lf 123709958095008) (lf 123709958095008)) (node (lf 14167680481138641207360) (lf 720660608143589402) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 90119) (lf 3244301) (lf 130852219371546) (lf 90119)) (node (lf 8265006124671490523280) (lf 1144021519816441908) (lf 999920069864292432) (lf 8265006124671490523280)) (node (lf 17114325167) (lf 900818893063749676) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 990888683031461936) (lf 15369789637) (lf 15369789637))) (node (node (lf 1206980094170578948) (lf 3309885) (lf 1071944679626866720) (lf 1206980094170578948)) (node (lf 12416524453) (lf 783718703803252776) (lf 12416524453) (lf 12416524453)) (node (lf 1925315) (lf 9150611983537613340730) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 7231754255613330292744) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3285391) (lf 90168544067620) (lf 14429642899)) (node (lf 132504104607917) (lf 8486529178191163850776) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951382) (lf 806229005090111500) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 1062924286098456584) (lf 2056371) (lf 2056371))) (node (node (lf 14832345229) (lf 878294296783290396) (lf 990888681219342384) (lf 14832345229)) (node (lf 12953526453) (lf 9150620974244193681436) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218701) (lf 999887084515123232) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889361469) (lf 792710504929165324) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1089541) (lf 3359007) (lf 882790194729222170) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 1116999922857476160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288670369) (lf 8265105209906579554348) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 135802839941188) (lf 1892455) (lf 1892455))) (node (node (lf 13892837521) (lf 3195211) (lf 1062937480238071840) (lf 13892837521)) (node (lf 59926403915789) (lf 864790094165835828) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 8855504637150434525356) (lf 6051252706886319079432) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893321) (lf 3539321) (lf 130853695766576) (lf 10268893321)) (node (lf 417811) (lf 7084306414808068325404) (lf 417811) (lf 417811)) (node (lf 16711852185) (lf 1112496869495832588) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 1062924287440945160) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805829783) (lf 1008913529518686238) (lf 107756837699644) (lf 10805829783)) (node (lf 104466155454618) (lf 8412526032412612132894) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664121374) (lf 90165322604580) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023595583) (lf 8781532961585907662860) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 8191345245313766752282) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 1117009268907638868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1459221259480481796) (lf 8486529190285791756334) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081637) (lf 120958292295750) (lf 16712081637) (lf 16712081637))) (node (node (lf 792721505079361672) (lf 3473751) (lf 120957285662756) (lf 792721505079361672)) (node (lf 11142328850567662002214) (lf 1135030261064368224) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1744981) (lf 1135039062526099552) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 8707601867903835865096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85232590957988797898440714) (lf 107212853870620) (lf 13154385988) (lf 85232590957988797898440714)) (node (lf 466967) (lf 7896017197248293535772) (lf 466967) (lf 466967)) (node (lf 6376087635) (lf 98415686975500) (lf 6376087635) (lf 6376087635)) (node (lf 2023655) (lf 87970325725196) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 131954482937896) (lf 999906875724578884) (lf 35736342749209)) (node (lf 68723839311925) (lf 9150593953745941037086) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 1466428) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808609) (lf 990868892426141708) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188972293469052934) (lf 3506485) (lf 120957017227296) (lf 1188972293469052934)) (node (lf 31339370061861) (lf 131956697751652) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646729) (lf 1080987067951611956) (lf 1646729) (lf 1646729)) (node (lf 1925227) (lf 8590590003) (lf 1925227) (lf 1925227))) (node (node (lf 810733705035399300) (lf 3391845) (lf 882795691616272420) (lf 810733705035399300)) (node (lf 1369121227842879528) (lf 8264925054926368129048) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1810645) (lf 12013600776) (lf 1810645) (lf 1810645)) (node (lf 958563) (lf 8707655911099364409352) (lf 958563) (lf 958563))) (node (node (lf 33537319477261) (lf 126456924602470) (lf 129757271130206) (lf 33537319477261)) (node (lf 2023615) (lf 9298023790048298139676) (lf 2023615) (lf 2023615)) (node (lf 53332555817045) (lf 999883785980239898) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8117306059743079727116) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954577) (lf 878304193596047406) (lf 1071964472044535876) (lf 123705863954577)) (node (lf 4362592287) (lf 8486340035802906968104) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 16577708126) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 90170288537626) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522835) (lf 792718201510559770) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 131954483085370) (lf 1062971565098647632) (lf 11208532131)) (node (lf 35738356260913) (lf 9297969755648862617644) (lf 35738356260913) (lf 35738356260913)) (node (lf 125909316706469) (lf 1062946276330856496) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 86321394720901) (lf 3178821) (lf 8191237162221244547104) (lf 86321394720901)) (node (lf 11879653513) (lf 810742500590780460) (lf 11879653513) (lf 11879653513)) (node (lf 15906480325) (lf 954873085050912832) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 8190984947447971807240) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7895918115861830975622) (lf 3391859) (lf 8707863092075386617892) (lf 7895918115861830975622)) (node (lf 132503030800529) (lf 9298194924635115274264) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150809) (lf 806234502648332300) (lf 14430150809) (lf 14430150809)) (node (lf 2007157) (lf 999873890375827464) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121435) (lf 878307490923020316) (lf 96765613752368) (lf 34636831121435)) (node (lf 12953526425) (lf 1144046257217454108) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 1071944680231256096) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067180253) (lf 8707655913298387664908) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 8781532969282489057306) (lf 2483134469)) (node (lf 95119098552483) (lf 117661167542358) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115624206496) (lf 9150593961442522431532) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911075) (lf 1112510067393658948) (lf 16040911075) (lf 16040911075))) (node (node (lf 113261375897744) (lf 3244369) (lf 8707854082677108604960) (lf 113261375897744)) (node (lf 130304007577741) (lf 1008908580776837178) (lf 130304007577741) (lf 130304007577741)) (node (lf 184724396580942) (lf 9372062987713613070400) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 720650711867850760) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 3375485) (lf 655420) (lf 12416393353)) (node (lf 1466515) (lf 8486258964412544385052) (lf 1466515) (lf 1466515)) (node (lf 16711753881) (lf 76973800554508) (lf 16711753881) (lf 16711753881)) (node (lf 16980549813) (lf 84671790792716) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365609119) (lf 1144021518340046878) (lf 107760730013756) (lf 122608365609119)) (node (lf 35738222026805) (lf 7084387480700872769566) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 1112510065246175268) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 999876089399001100) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 738678303845810208) (lf 4764803079)) (node (lf 6912598055) (lf 1026938375871692886) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 900822192135553076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 129754385449030) (lf 16711983273) (lf 16711983273))) (node (node (lf 10109185075051814371347) (lf 3195229) (lf 7231916400593078714404) (lf 10109185075051814371347)) (node (lf 12819243183) (lf 6198808653873847435288) (lf 12819243183) (lf 12819243183)) (node (lf 1531274456545771588) (lf 1135043461646352504) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 9372026984762366017742) (lf 9127297032) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 837756402579759250) (lf 107213927612460) (lf 15838576710) (lf 837756402579759250)) (node (lf 516119) (lf 1080962877084827676) (lf 516119) (lf 516119)) (node (lf 8255135771) (lf 12013748250) (lf 8255135771) (lf 8255135771)) (node (lf 1693419988264583224) (lf 720652910891106316) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53330676293657) (lf 878297596391964716) (lf 990899676335702084) (lf 53330676293657)) (node (lf 68723570810925) (lf 9150620975343705309214) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 16577495108) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 8781713105571002810380) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001391241) (lf 3424567) (lf 10738466848) (lf 92919001391241)) (node (lf 10920724719606218145828) (lf 131956831969382) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647179) (lf 8265006138411358617658) (lf 647179) (lf 647179)) (node (lf 7449960547) (lf 999920075568562268) (lf 7449960547) (lf 7449960547))) (node (node (lf 954862087519223940) (lf 3408231) (lf 8707745998485074772004) (lf 954862087519223940)) (node (lf 106114751783085) (lf 8486313005409049673752) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007206597) (lf 882803942382665736) (lf 134705007206597) (lf 134705007206597)) (node (lf 811091) (lf 990866690986704904) (lf 811091) (lf 811091))) (node (node (lf 10478020867438799962124) (lf 136352529252472) (lf 15838740588) (lf 10478020867438799962124)) (node (lf 9076653869361316282518) (lf 1135017067730141212) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 10737836064) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 738667313292935180) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677893777) (lf 1035935128356700206) (lf 130849266335814) (lf 106113677893777)) (node (lf 8523341883) (lf 8486511172588747358248) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 16577822828) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 738675006653104154) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 8707655920994969059354) (lf 1597573)) (node (lf 24741763391523) (lf 109964250579008) (lf 129750962896976) (lf 24741763391523)) (node (lf 70922862567481) (lf 9150422824656682041388) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547845) (lf 107756703416371) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3293509) (lf 87966299504672) (lf 112711552966797)) (node (lf 33538393350181) (lf 1116987275252531244) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480269) (lf 1117002671636545600) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 6051225685288554807304) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1261025489527685128) (lf 3539315) (lf 1071946879858491428) (lf 1261025489527685128)) (node (lf 8855234388183685070992) (lf 6862900449926877265948) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711868617) (lf 12013633548) (lf 16711868617) (lf 16711868617)) (node (lf 8121131061) (lf 8191345235418162102280) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915351) (lf 1026927927893983260) (lf 8191345257408394657840) (lf 52228882915351)) (node (lf 9150449853405299277976) (lf 1080956280149180446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976408625308) (lf 792723697793630244) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105000128732) (lf 990868890009960460) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1122437) (lf 3293473) (lf 1062934181703106586) (lf 1122437)) (node (lf 125906229469349) (lf 16107765771) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 1135039059036438572) (lf 565315) (lf 565315)) (node (lf 16711999717) (lf 1062957276212330564) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456909) (lf 3375445) (lf 999887086797176864) (lf 11879456909)) (node (lf 1062946280693858444) (lf 1008911879311720512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 22549364817) (lf 139654084493438) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538450182222) (lf 8781370829800298774536) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805780617) (lf 3359103) (lf 15972810812) (lf 10805780617)) (node (lf 11363716799950966136882) (lf 7822194192156302082076) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1117010369560772760) (lf 999897532962947084) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9298276040562678857908) (lf 693631313126834188) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365592731) (lf 878304193193394216) (lf 130849266253884) (lf 122608365592731)) (node (lf 33539064504365) (lf 9297996769550045495326) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194654) (lf 1062939679999754276) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1148555360443678942) (lf 990868890010124300) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 8191093047033168429088) (lf 10134560903)) (node (lf 15503515811) (lf 1144031966183538774) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854511682) (lf 1080966177230372916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16174882985) (lf 16576938054) (lf 16174882985) (lf 16174882985))) (node (node (lf 10403111059) (lf 3162463) (lf 8191147092427720228900) (lf 10403111059)) (node (lf 16040583343) (lf 9150287705672744402968) (lf 16040583343) (lf 16040583343)) (node (lf 14832804051) (lf 2023475) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762097385646) (lf 120955406614536) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983952621714) (lf 107215269789760) (lf 14898937936) (lf 981886983952621714)) (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 882803943590625306) (lf 14832853147) (lf 14832853147)) (node (lf 2039993) (lf 8781370831999322030092) (lf 2039993) (lf 2039993))) (node (node (lf 10625756967207516225560) (lf 109964250415148) (lf 8191345268403510935620) (lf 10625756967207516225560)) (node (lf 95509714830349899919687724) (lf 6641611585233067819048) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15101321437) (lf 1466448) (lf 15101321437) (lf 15101321437)) (node (lf 14167680482238421467200) (lf 87971265249306) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 7379382255801213173892) (lf 3359035) (lf 8117360113933724549152) (lf 7379382255801213173892)) (node (lf 11342766245) (lf 136355549569144) (lf 11342766245) (lf 11342766245)) (node (lf 1695949) (lf 9150449853951027707962) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 1062971569863491678) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3178861) (lf 999889283538534436) (lf 2080579607)) (node (lf 132503030849705) (lf 8412553050711841521688) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641470535) (lf 74774777298952) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 8117450172732132589576) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397517) (lf 878296495538143256) (lf 1062946276330930224) (lf 88521223397517)) (node (lf 3825639449) (lf 9371909845535072895004) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 792721498770374688) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 9395814412) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863905425) (lf 878304193998700596) (lf 1071977664975962182) (lf 123705863905425)) (node (lf 12953575611) (lf 9298185926231953539112) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 1466496) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178761) (lf 96767358402586) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 120956614574106) (lf 155653)) (node (lf 8265006124671624773784) (lf 131954483036212) (lf 1071986461069115462) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 8264925065921484406828) (lf 12819325087) (lf 12819325087)) (node (lf 13134604253569890156580) (lf 96762392371248) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 106507) (lf 3178813) (lf 87965628334112) (lf 106507)) (node (lf 97318121808009) (lf 1144052856904466556) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794255) (lf 8486511182484352008250) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 76974940848136) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671562903) (lf 3342701) (lf 999889283538616356) (lf 10671562903)) (node (lf 97318390276241) (lf 8412724187497681911832) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967038163) (lf 1071931485487259656) (lf 14967038163) (lf 14967038163)) (node (lf 2023651) (lf 74772159971336) (lf 2023651) (lf 2023651))) (node (node (lf 10805813389) (lf 131954482806808) (lf 8707746005082144538672) (lf 10805813389)) (node (lf 3825541145) (lf 8486529180390187106332) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 98417028759584) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727731888189) (lf 130851279847436) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1597587) (lf 3293467) (lf 1062934181703024666) (lf 1597587)) (node (lf 55528894308389) (lf 1035935129564659776) (lf 8781713149551467921500) (lf 55528894308389)) (node (lf 70922862469153) (lf 9298023798844391161900) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497435301) (lf 122057803939900) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828892453707908) (lf 3293511) (lf 87969520730144) (lf 918828892453707908)) (node (lf 59926672416781) (lf 131953073455150) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 139104127393965) (lf 693629114774667272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893321) (lf 3449251) (lf 120958090969136) (lf 10268893321)) (node (lf 434227) (lf 9297870667660967264284) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 98415686418444) (lf 15101239449) (lf 15101239449)) (node (lf 7852564533) (lf 8781650052977196253192) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805829787) (lf 1144021518205829148) (lf 999895882890199088) (lf 10805829787)) (node (lf 11585104751533025091634) (lf 6862999530218191224862) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 52232909938719) (lf 882803944261713956) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023824959) (lf 8117450174931155845132) (lf 70927023824959) (lf 70927023824959)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 1062934181703188506) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1008922877850550356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 12013142086) (lf 16711999689) (lf 16711999689))) (node (node (lf 97316510998665) (lf 3359063) (lf 107763145932836) (lf 97316510998665)) (node (lf 61027123601455) (lf 123158725263456) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134419) (lf 1080990369439334496) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 7231862342004387381256) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85231410240267290920763402) (lf 3309953) (lf 122058944790596) (lf 85231410240267290920763402)) (node (lf 16443154597) (lf 8486285986010308657180) (lf 16443154597) (lf 16443154597)) (node (lf 6241869907) (lf 1112518859728715788) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 8781343810401557757964) (lf 974935) (lf 974935))) (node (node (lf 18144022470681) (lf 1008913530189774888) (lf 1062971565098647612) (lf 18144022470681)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 12013928496) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 8191345237617185357836) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3391797) (lf 107762877497376) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 1117015865977405536) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646789) (lf 9150449850652492824628) (lf 1646789) (lf 1646789)) (node (lf 1117019166727536808) (lf 130849266335795) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14295474329) (lf 3490145) (lf 990882084149493796) (lf 14295474329)) (node (lf 35737416622121) (lf 9150341748868272947224) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 806234502379896840) (lf 14295916741) (lf 14295916741)) (node (lf 16175177905) (lf 792708305234821128) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537051025421) (lf 123154966773771) (lf 129757136912476) (lf 33537051025421)) (node (lf 1466519) (lf 8412580074508629049372) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 98416626106394) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 7231862344203410636812) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910169) (lf 1116999921515298860) (lf 8781650085962545086532) (lf 106113677910169)) (node (lf 1564735) (lf 8486313014205142695976) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 14764925020) (lf 6913040483) (lf 6913040483)) (node (lf 3162371) (lf 8117288053041151606810) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 10335813658) (lf 155655)) (node (lf 1335331) (lf 878307492936286266) (lf 1062970465587003472) (lf 1335331)) (node (lf 17114325151) (lf 8264952087519248678956) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 1112510066051481648) (lf 15369789605) (lf 15369789605))) (node (node (lf 1206988890263601156) (lf 3350935) (lf 882793492593016864) (lf 1206988890263601156)) (node (lf 11342749833) (lf 837761899331797032) (lf 11342749833) (lf 11342749833)) (node (lf 1925339) (lf 9150620990736868098106) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 630578719320277000) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671546503) (lf 3309935) (lf 8191345250811324891172) (lf 10671546503)) (node (lf 132503030833297) (lf 9150611964845915668504) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101255893) (lf 1112473779751305228) (lf 15101255893) (lf 15101255893)) (node (lf 1859795) (lf 1071931485487415304) (lf 1859795) (lf 1859795))) (node (node (lf 990879889489084556) (lf 878296495806578716) (lf 999895880608301104) (lf 990879889489084556)) (node (lf 12416622761) (lf 9298194926834138529820) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 1062937480237834272) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 792710505600253964) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3408159) (lf 8117450182627737239578) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194036617376) (lf 9371909854331165917228) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 107764152664132) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95668115996806) (lf 3244363) (lf 1071944679627030560) (lf 95668115996806)) (node (lf 59927477723149) (lf 109963243552820) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040845519) (lf 1117024661869101120) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368015970476) (lf 87970057289736) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805780617) (lf 3187075) (lf 11812208688) (lf 10805780617)) (node (lf 1482931) (lf 7895963154052764991516) (lf 1482931) (lf 1482931)) (node (lf 16711950537) (lf 98415686500364) (lf 16711950537) (lf 16711950537)) (node (lf 16712114357) (lf 1071931486695702536) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326807) (lf 131954482855966) (lf 990899676335603772) (lf 122606352326807)) (node (lf 137451705688242) (lf 8486313008707584557086) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862871) (lf 98417297195044) (lf 140202833862871) (lf 140202833862871)) (node (lf 69827243663455) (lf 882782501369053196) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1105927) (lf 3457321) (lf 8707854079378573721626) (lf 1105927)) (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 9150620984139798331438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112393) (lf 135804450734150) (lf 16175112393) (lf 16175112393))) (node (node (lf 1204243) (lf 3490135) (lf 122056797306916) (lf 1204243)) (node (lf 1360147564766552102) (lf 136355549151352) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 51132995625029) (lf 1144046261780856928) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735727) (lf 8781388844198808289288) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421711769747) (lf 107212988088350) (lf 655430) (lf 87421711769747)) (node (lf 516147) (lf 8264952078723155656732) (lf 516147) (lf 516147)) (node (lf 8255168603) (lf 135799082319884) (lf 8255168603) (lf 8255168603)) (node (lf 2023639) (lf 6493974566855176880140) (lf 2023639) (lf 2023639))) (node (node (lf 35736342732825) (lf 1116999921246863400) (lf 1062957271447289924) (lf 35736342732825)) (node (lf 35738221912093) (lf 9298167906335885885470) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332689952801) (lf 974908) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808577) (lf 8707863078881247084556) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1188972293469052932) (lf 3522869) (lf 122056528871456) (lf 1188972293469052932)) (node (lf 26940786647049) (lf 1117018065000661092) (lf 26940786647049) (lf 26940786647049)) (node (lf 647235) (lf 9150620987438333214772) (lf 647235) (lf 647235)) (node (lf 7449976939) (lf 12013535312) (lf 7449976939) (lf 7449976939))) (node (node (lf 954848893111255172) (lf 3457381) (lf 882795692287361060) (lf 954848893111255172)) (node (lf 1369129474381430828) (lf 7896017195049270280216) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16443416773) (lf 9127780360) (lf 16443416773) (lf 16443416773)) (node (lf 958547) (lf 8781442887394336833544) (lf 958547) (lf 958547))) (node (node (lf 51129505521677) (lf 16107307019) (lf 130856782774366) (lf 51129505521677)) (node (lf 1368215) (lf 9371810766343270563868) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 999897533902471194) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 8191093036038052151308) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454623) (lf 878307492130979886) (lf 120952453726278) (lf 123708011454623)) (node (lf 8523358271) (lf 9150422822457658785832) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 15838576691) (lf 15772442787) (lf 15772442787)) (node (lf 3326211) (lf 6493992588950267789338) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 792718202181648410) (lf 1106053)) (node (lf 15235063971) (lf 1116999922454822970) (lf 1071978764487606352) (lf 15235063971)) (node (lf 70922862583869) (lf 7084387488397454164012) (lf 70922862583869) (lf 70922862583869)) (node (lf 16443613413) (lf 1062946277069520944) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 3195205) (lf 8707745996286051516448) (lf 95117487743109)) (node (lf 12416524425) (lf 837764098355052588) (lf 12416524425) (lf 12416524425)) (node (lf 13758931085) (lf 963880284305670208) (lf 13758931085) (lf 13758931085)) (node (lf 1639378441399468076) (lf 8707493781512778776584) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1253401) (lf 3424627) (lf 8781650068370359042084) (lf 1253401)) (node (lf 132504104607889) (lf 1144046256949018648) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101255881) (lf 738667312688955404) (lf 15101255881) (lf 15101255881)) (node (lf 8389599349) (lf 1062924286098538504) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165851) (lf 109964250284060) (lf 990888681219424304) (lf 52229017165851)) (node (lf 16711688377) (lf 6641584558137745408030) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 87969520574496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527069) (lf 8781442889593360089100) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3211553) (lf 84667764621338) (lf 4630618117)) (node (lf 99517413499043) (lf 123158725681248) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194036617376) (lf 9298167914032467279916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911015) (lf 999906881429028932) (lf 16040911015) (lf 16040911015))) (node (node (lf 113261375897734) (lf 3260753) (lf 8781641058972081029152) (lf 113261375897734)) (node (lf 130303739076749) (lf 1026922979286351930) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580942) (lf 131956429357152) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 720650712538939400) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1253513) (lf 3391869) (lf 14764703804) (lf 1253513)) (node (lf 1482805) (lf 9150341751067296202780) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 990890333708189708) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16443547861) (lf 6493947545257412608012) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579287) (lf 878296496611885096) (lf 120952453644348) (lf 10671579287)) (node (lf 35738222026797) (lf 8412553054010376405022) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 999897534573559844) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 1062926485121712140) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4765048839) (lf 3440943) (lf 7231862355198526914592) (lf 4765048839)) (node (lf 11745435815) (lf 131955758227542) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 8264979113515059462196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369576617) (lf 129750358917190) (lf 15369576617) (lf 15369576617))) (node (node (lf 1237139) (lf 3277149) (lf 792723699068698660) (lf 1237139)) (node (lf 131404458762415) (lf 6862891440528599253016) (lf 131404458762415) (lf 131404458762415)) (node (lf 1531287651155091538) (lf 1144050660901109880) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9372026984762366017710) (lf 107761266884616) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981871590655615122) (lf 107214061830190) (lf 15972810822) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 9150395794262824747036) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 792718200235491354) (lf 14967087323) (lf 14967087323)) (node (lf 1693423836756623416) (lf 720652911562194956) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10625612834976808796184) (lf 878300894926897196) (lf 1062957271447371844) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 9298194927933650157598) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313249) (lf 1466438) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 1062926486464200716) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110511187435657) (lf 3473719) (lf 7231916398394055458848) (lf 110511187435657)) (node (lf 10920724715757726105608) (lf 1117019164512288870) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 8412580091001303466042) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 1062970470351863900) (lf 8255299691) (lf 8255299691))) (node (node (lf 954862087519273092) (lf 3457383) (lf 8781532974780047196196) (lf 954862087519273092)) (node (lf 97318524526737) (lf 9150395792063801491480) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832804037) (lf 98415418064904) (lf 14832804037) (lf 14832804037)) (node (lf 811059) (lf 1062924286098374664) (lf 811059) (lf 811059))) (node (node (lf 10478164998020239958042) (lf 138551552508028) (lf 15972958318) (lf 10478164998020239958042)) (node (lf 1515577) (lf 8265096193911231774748) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 12013797408) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 96766418878476) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863938193) (lf 131954482987054) (lf 8590590022) (lf 123705863938193)) (node (lf 4228243487) (lf 1080987067146305576) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 15972810803) (lf 59930162520101) (lf 59930162520101)) (node (lf 3358983) (lf 8191093043734633545754) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8781442897289941483546) (lf 1204359)) (node (lf 55528088969251) (lf 954870336271843392) (lf 130850474541136) (lf 55528088969251)) (node (lf 35738221944865) (lf 9297996777246626889772) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547813) (lf 107764152565820) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907479523460) (lf 3342661) (lf 990879885126320160) (lf 774704907479523460)) (node (lf 26941055082509) (lf 1135001673762045996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 1144024269400817728) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823917) (lf 84671522357256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261038684137005078) (lf 3252619) (lf 11811651632) (lf 1261038684137005078)) (node (lf 8855301943827497320592) (lf 8264852999531353325596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430052505) (lf 16577036300) (lf 14430052505) (lf 14430052505)) (node (lf 8389566565) (lf 8707854069482969071624) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572614550798358) (lf 131951864545291) (lf 8707854091473201627184) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 9150341752166807830558) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 792723702357032996) (lf 1826911) (lf 1826911)) (node (lf 139105000063196) (lf 1062926485121630220) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 11074084997) (lf 3326241) (lf 1071941381092065306) (lf 11074084997)) (node (lf 99517413499013) (lf 16107765955) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 1144046258291195948) (lf 581699) (lf 581699)) (node (lf 15504023721) (lf 1062957272185798724) (lf 15504023721) (lf 15504023721))) (node (node (lf 10805715081) (lf 3391829) (lf 1062937481580478496) (lf 10805715081)) (node (lf 129754184654988) (lf 131954281414720) (lf 129754184654988) (lf 129754184654988)) (node (lf 5839167571) (lf 1080987070099095636) (lf 5839167571) (lf 5839167571)) (node (lf 13503516619794991923246) (lf 720650715760164872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416458905) (lf 3383707) (lf 1048636) (lf 12416458905)) (node (lf 11363716797751741530148) (lf 8264916049926136627228) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867253129368) (lf 1112511163147206668) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023543) (lf 693631313797922828) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 878307491728326696) (lf 8590508092) (lf 14966579351)) (node (lf 33539064504349) (lf 8265006123018195828766) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161129118) (lf 1071946878650048548) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1148555360443678910) (lf 999876089399083020) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208302727) (lf 3260721) (lf 8781388857392947822624) (lf 11208302727)) (node (lf 11745419399) (lf 1026943873429831776) (lf 11745419399) (lf 11745419399)) (node (lf 12027664488512300269574) (lf 9150422829054728552500) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16711753897) (lf 120952453726259) (lf 16711753897) (lf 16711753897))) (node (node (lf 14161207443) (lf 3277151) (lf 8707655926492527198244) (lf 14161207443)) (node (lf 1071961176731410598) (lf 6641584554839210524696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916741) (lf 16576462899) (lf 14295916741) (lf 14295916741)) (node (lf 9372022478413690945710) (lf 122054918258696) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1286173) (lf 13422952459) (lf 15838576720) (lf 1286173)) (node (lf 1515671) (lf 900825489059872796) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 1112496870435356698) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 720652914783420428) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516209176) (lf 963877534184423468) (lf 8707854102468317904964) (lf 10625756967207516209176)) (node (lf 95509714830349899919687708) (lf 6862972514117985091624) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123710025212065) (lf 974928) (lf 123710025212065) (lf 123710025212065)) (node (lf 116061638510497148659564608) (lf 6493974574551758274586) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 7379454313395251101828) (lf 3391803) (lf 8191147090228696973344) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 138554572824700) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 9371810782835944980538) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 122057804218462) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838675991) (lf 3195245) (lf 1062939679261245476) (lf 5838675991)) (node (lf 106114751783057) (lf 8486340027006813945880) (lf 106114751783057) (lf 106114751783057)) (node (lf 52232641372183) (lf 990890333439754248) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 8191237149027105013768) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 878304192119652376) (lf 1071953475719888944) (lf 121506840682651)) (node (lf 8120639541) (lf 8412724189696705167388) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 87964957171744) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 9395896332) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454617) (lf 878307492533633076) (lf 120954869743686) (lf 123708011454617)) (node (lf 12953575599) (lf 9150620980841263448104) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 2023552) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211529) (lf 10335256602) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 122056126218266) (lf 286725)) (node (lf 8265006124671624773776) (lf 1116999922052169780) (lf 129750962896966) (lf 8265006124671624773776)) (node (lf 17114325179) (lf 6862999537914772619308) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382180388) (lf 98418102501424) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 221195) (lf 3195197) (lf 990879885126238240) (lf 221195)) (node (lf 11879653541) (lf 109961767157790) (lf 11879653541) (lf 11879653541)) (node (lf 1925327) (lf 1080987068354265146) (lf 1925327) (lf 1925327)) (node (lf 59930565189677) (lf 6493884492663606050824) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893319) (lf 3162479) (lf 1062939679261327396) (lf 10268893319)) (node (lf 132503030833321) (lf 1080987066072563736) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134423) (lf 1071931486091722760) (lf 14430134423) (lf 14430134423)) (node (lf 2056419) (lf 990866690986786824) (lf 2056419) (lf 2056419))) (node (node (lf 14832378013) (lf 1116999920173121560) (lf 8781532981377116962864) (lf 14832378013)) (node (lf 8120639529) (lf 1080989265364287516) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 87968916832288) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 9396289548) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1597603) (lf 3391773) (lf 1071941381091983386) (lf 1597603)) (node (lf 55528894341157) (lf 131954280759307) (lf 1062970466929311836) (lf 55528894341157)) (node (lf 96716463925156082222497824) (lf 9371810775139363586092) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134705543946405) (lf 130853897093180) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671497351) (lf 3342663) (lf 990879885126402080) (lf 10671497351)) (node (lf 33538124849165) (lf 1116988374764159022) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 1080987068756918336) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167116) (lf 8117261021547782684680) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1253527) (lf 3473785) (lf 122057602613296) (lf 1253527)) (node (lf 483379) (lf 6420223628153316507676) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 135799081762828) (lf 16711852233) (lf 16711852233)) (node (lf 7852433461) (lf 999873892657643528) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282395) (lf 878294296917508126) (lf 8781713125362212110384) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 7084360459103108497438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418591) (lf 1112496871106445348) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 8191237151226128269324) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1351813) (lf 3375401) (lf 1071941381092147226) (lf 1351813)) (node (lf 8412526037914533249156) (lf 1026937276360065108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221260487139394) (lf 8265006131814288850990) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16711999657) (lf 7986610246) (lf 16711999657) (lf 16711999657))) (node (node (lf 97317584773261) (lf 3408215) (lf 11006427172) (lf 97317584773261)) (node (lf 1360121175547961382) (lf 16107765904) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058063) (lf 738665111048454152) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85232590831888008332066826) (lf 13087408139) (lf 129755526299716) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 7084360458003596869660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255152219) (lf 1071933684510515212) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 693631317019148300) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 1026927928699289640) (lf 107757508804676) (lf 35736342749213)) (node (lf 35738221977645) (lf 8486511167091189219358) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 16577331248) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841377) (lf 8707854071681992327180) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1188963496369373188) (lf 3424565) (lf 10737991712) (lf 1188963496369373188)) (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 9371810779537410097204) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664419893416) (lf 130849870561360) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 14295670937) (lf 3514795) (lf 1062939679261163556) (lf 14295670937)) (node (lf 35737416605737) (lf 8264916047727113371672) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 738665113665699848) (lf 14832804037) (lf 14832804037)) (node (lf 132507124990128) (lf 7231916385199915925512) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 51129237069837) (lf 123158389719136) (lf 130856648556636) (lf 51129237069837)) (node (lf 1564839) (lf 1080969474154692636) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 990876586591281178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114248139091603012690067514) (lf 738667309400621068) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 123705863954585) (lf 1135014320024813612) (lf 999906878006476868) (lf 123705863954585)) (node (lf 4362592315) (lf 1080962877890134056) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 14898937907) (lf 7181475939) (lf 7181475939)) (node (lf 3195139) (lf 8707583863400931000346) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3293453) (lf 792718200839471130) (lf 286727)) (node (lf 2617548835) (lf 109964250529850) (lf 1071977664975962192) (lf 2617548835)) (node (lf 9371810785588751483038) (lf 1080962878158569516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497681093) (lf 999895880608145456) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1206988891270258698) (lf 3440961) (lf 882793493264105504) (lf 1206988891270258698)) (node (lf 101716705222793) (lf 109962438246440) (lf 101716705222793) (lf 101716705222793)) (node (lf 1053962173398220994) (lf 9298194943326812946490) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639370194860933164) (lf 630578719991365640) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429708439) (lf 3482023) (lf 8707854084876131860516) (lf 14429708439)) (node (lf 106114751733905) (lf 9298185917435860516888) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150857) (lf 1112477078286237708) (lf 14430150857) (lf 14430150857)) (node (lf 1859763) (lf 74775381196808) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 878300893853155356) (lf 1062946276331012144) (lf 1302559)) (node (lf 12416622745) (lf 1117024659453181980) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 1062937480976498720) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658419804) (lf 8117360102938608271372) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 8191237158922709663770) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1144021520621748288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624272048) (lf 8412724198492798189612) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 990899676335603763) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 113260302041222) (lf 3178833) (lf 87969520812064) (lf 113260302041222)) (node (lf 97318390243469) (lf 1008905282241953844) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 1135039060378615872) (lf 1827023) (lf 1827023)) (node (lf 9298226494919463764140) (lf 6493974564656153624584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416458905) (lf 3195259) (lf 13153894460) (lf 12416458905)) (node (lf 1532083) (lf 8264898035527627112476) (lf 1532083) (lf 1532083)) (node (lf 15101141145) (lf 135799081844748) (lf 15101141145) (lf 15101141145)) (node (lf 16980549861) (lf 5903651734897633214476) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819112095) (lf 1116999920575774750) (lf 1062957271447273532) (lf 12819112095)) (node (lf 1126004372998078618) (lf 9150395795362336374814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 90167940087844) (lf 123710025162911) (lf 123710025162911)) (node (lf 69827243532351) (lf 76971183226892) (lf 69827243532351) (lf 69827243532351)))) (node (node (node (lf 1543577607) (lf 3506473) (lf 8781650062872800903194) (lf 1543577607)) (node (lf 3154452519) (lf 1144030866671910996) (lf 3154452519) (lf 3154452519)) (node (lf 125908377247941) (lf 9298194936729743179822) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 122057803939910) (lf 16175112361) (lf 16175112361))) (node (node (lf 1812127763) (lf 3539287) (lf 129753378816036) (lf 1812127763)) (node (lf 11879702695) (lf 138554572406908) (lf 11879702695) (lf 11879702695)) (node (lf 64327672045637) (lf 9150621013826612281444) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773485287) (lf 738665114269679624) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102815008792731) (lf 92368640737291) (lf 14764703814) (lf 102815008792731)) (node (lf 417831) (lf 8412526031313100505116) (lf 417831) (lf 417831)) (node (lf 6376087579) (lf 720660606197432346) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 720652910220017676) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 1135014319756378152) (lf 1071964470836248644) (lf 53328528777241)) (node (lf 68723839311901) (lf 8486529181489698734110) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329633) (lf 2023484) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023611969) (lf 8781650055176219508748) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 129753110380576) (lf 84122371432583)) (node (lf 31338833158153) (lf 1135032463510175844) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 1117024661063794740) (lf 745551) (lf 745551)) (node (lf 7315742819) (lf 8590909520) (lf 7315742819) (lf 7315742819))) (node (node (lf 954862087519273106) (lf 3539301) (lf 8117450188125295378468) (lf 954862087519273106)) (node (lf 1369129474381430824) (lf 8264952076524132401176) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745093) (lf 16577003528) (lf 1745093) (lf 1745093)) (node (lf 958515) (lf 882780298319200264) (lf 958515) (lf 958515))) (node (node (lf 51131384602653) (lf 16107724944) (lf 14899216478) (lf 51131384602653)) (node (lf 2023591) (lf 1008916278163537948) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 1062947928685772826) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 8707601870102859120652) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677893785) (lf 109964250431534) (lf 122052099571782) (lf 106113677893785)) (node (lf 4228341807) (lf 900825489865179176) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 15839158380) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 7231862351899992031258) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 8117360110635189665818) (lf 1204357)) (node (lf 1017911383462019235) (lf 1135014320964337722) (lf 122054381387856) (lf 1017911383462019235)) (node (lf 70922862583841) (lf 8264979109117012951084) (lf 70922862583841) (lf 70922862583841)) (node (lf 15906676933) (lf 1071953475719815216) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293082253) (lf 3227973) (lf 8781532972581023940640) (lf 95118293082253)) (node (lf 6789194545579406164104) (lf 864785696119324716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906611405) (lf 1008916280579457088) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 8781280757807751200776) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 18143619768329) (lf 3473779) (lf 999889285820432420) (lf 18143619768329)) (node (lf 7084346957107568115856) (lf 6198817663272125448220) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711950551) (lf 1112479277309526028) (lf 16711950551) (lf 16711950551)) (node (lf 8121131109) (lf 1071931485487497224) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165847) (lf 963877533110681628) (lf 999895880608383024) (lf 52229017165847)) (node (lf 12416524441) (lf 6862945487022662680606) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811278492) (lf 11006271524) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1139548161054703836) (lf 882782497342455820) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3244321) (lf 990876586591436826) (lf 4630814725)) (node (lf 99517413531813) (lf 125357748936804) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115221553312) (lf 9371954890327439704108) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108016365720846502) (lf 1112511166905303108) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 3293521) (lf 990879887542419488) (lf 9731940489)) (node (lf 96768634421388) (lf 131953878761530) (lf 96768634421388) (lf 96768634421388)) (node (lf 22549241934) (lf 1135030264822464608) (lf 22549241934) (lf 22549241934)) (node (lf 69826438324271) (lf 8117288043145546956808) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1515673) (lf 3416479) (lf 14898937916) (lf 1515673)) (node (lf 33538930286629) (lf 9297915703657241051164) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008923978503880856) (lf 1112510063635562508) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547829) (lf 693631312455745548) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095707) (lf 878297596123529256) (lf 122052099489852) (lf 12819095707)) (node (lf 35738222026781) (lf 8486340030305348829214) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194702) (lf 1112511164757819428) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824383) (lf 1071933684510670860) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9666409167489918369799) (lf 3457327) (lf 738678305187987488) (lf 9666409167489918369799)) (node (lf 15503532199) (lf 1117010368419266646) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 8412553066105004310580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081609) (lf 12013535302) (lf 16712081609) (lf 16712081609))) (node (node (lf 1269907) (lf 3293533) (lf 792723699739787300) (lf 1269907)) (node (lf 16040468655) (lf 8412417942723020161048) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304900) (lf 1144052859924365436) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8855513644349823500462) (lf 9127378952) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 107214464483380) (lf 1048646) (lf 981886983952629915)) (node (lf 1515699) (lf 900822190524940316) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 84666422288410) (lf 14832853203) (lf 14832853203)) (node (lf 2040053) (lf 8117288045344570212364) (lf 2040053) (lf 2040053))) (node (node (lf 10625756950164884652056) (lf 878304193461829676) (lf 1071964470836330564) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 9298275992726942973982) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010214945) (lf 2023494) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620958785) (lf 1071933685718958092) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261177481) (lf 3506487) (lf 792721500045443104) (lf 110512261177481)) (node (lf 10920724719606218145800) (lf 1135033563021803622) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745483) (lf 8486367067296275890234) (lf 745483) (lf 745483)) (node (lf 16040960235) (lf 1112518865097424988) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 3506535) (lf 90165322760228) (lf 1237015)) (node (lf 132503030849709) (lf 7896044216647034552344) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443482325) (lf 135798813409288) (lf 16443482325) (lf 16443482325)) (node (lf 111830139851395718072385586) (lf 1071931485487333384) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020239958028) (lf 139651064135806) (lf 882802288551755824) (lf 10478164998020239958028)) (node (lf 4362543157) (lf 8265105201110486532124) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 10738393120) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 9395732492) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454621) (lf 1116999921649516590) (lf 999920069864292422) (lf 123708011454621)) (node (lf 8523341871) (lf 9150593959243499175976) (lf 8523341871) (lf 8523341871)) (node (lf 55531981545509) (lf 15973376110) (lf 55531981545509) (lf 55531981545509)) (node (lf 3383707) (lf 8707601877799440515098) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 882790193923850266) (lf 1335431)) (node (lf 55528357404707) (lf 963877535526600768) (lf 8707863122861712195676) (lf 55528357404707)) (node (lf 70922862567473) (lf 900825490133614636) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369543845) (lf 135802839924796) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095555379332) (lf 3162439) (lf 999887084515278880) (lf 918820095555379332)) (node (lf 59926672416805) (lf 109962840899630) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 693629113432489992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1261038683667218440) (lf 3375481) (lf 107763951239216) (lf 1261038683667218440)) (node (lf 8855301943827497287824) (lf 8412426952121298173980) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711868569) (lf 792710503654096908) (lf 16711868569) (lf 16711868569)) (node (lf 8389566549) (lf 8781641045777941495816) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613844549654) (lf 131954482839580) (lf 8781641067768174051376) (lf 10551960982613844549654)) (node (lf 34638710399003) (lf 7895981169550786134046) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701911) (lf 1112485875990003748) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 1071933684510588940) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221568645) (lf 3359011) (lf 84670985846810) (lf 13221568645)) (node (lf 125906229502117) (lf 136352865214584) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 8486313017503677579310) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 1112518863486812228) (lf 16712081639) (lf 16712081639))) (node (node (lf 11879456905) (lf 3473749) (lf 1071944680835235872) (lf 11879456905)) (node (lf 129753983254668) (lf 1116998270368809024) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107603027) (lf 1080987070233313366) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538449985582) (lf 90169080578056) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12416393353) (lf 3441023) (lf 13153910852) (lf 12416393353)) (node (lf 12416622757) (lf 8412490002516081475612) (lf 12416622757) (lf 12416622757)) (node (lf 1117015867118911640) (lf 1062926485121556492) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 991351) (lf 8117261023746805940236) (lf 991351) (lf 991351))) (node (node (lf 14966841503) (lf 109964250382376) (lf 129749620490300) (lf 14966841503)) (node (lf 68723570860085) (lf 1080969474288910366) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918370892693662) (lf 1071946879254511652) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1148555360443547838) (lf 1062926485121794060) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1237127) (lf 3309873) (lf 738678308409212960) (lf 1237127)) (node (lf 15503581351) (lf 1035951072684589152) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106338197510) (lf 900825490670485556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664420122824) (lf 129749620490291) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14161240211) (lf 3318163) (lf 8781442902787499622436) (lf 14161240211)) (node (lf 1450033) (lf 6862945483724127797272) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 806221308240166920) (lf 1745107) (lf 1745107)) (node (lf 16175194349) (lf 129751499767816) (lf 16175194349) (lf 16175194349))) (node (node (lf 18143888236557) (lf 13423370384) (lf 15972810832) (lf 18143888236557)) (node (lf 2023609) (lf 7822284264148849655836) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 98416626024474) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 90169349013516) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357631633) (lf 1008913530458210348) (lf 8781641078763290329156) (lf 88521357631633)) (node (lf 95509714830349899919622172) (lf 8264925063722461151272) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321377) (lf 2023504) (lf 15101321377) (lf 15101321377)) (node (lf 14167680482238421270592) (lf 720660606801412122) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 7379454317793297612932) (lf 3440955) (lf 8707655924293503942688) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 139654084452478) (lf 11879653543) (lf 11879653543)) (node (lf 1794253) (lf 131954818629690) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 135805524770924) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563219) (lf 3244397) (lf 1071946878650204196) (lf 2080563219)) (node (lf 132504104607919) (lf 9150422813661565763608) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672278) (lf 1112510063367127048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007251) (lf 8707745983091911983112) (lf 2007251) (lf 2007251))) (node (node (lf 10537361549) (lf 878307490654584856) (lf 882802288686039088) (lf 10537361549)) (node (lf 4362543145) (lf 8486511165991677591580) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 98417028677664) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607277) (lf 120955675049996) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454609) (lf 109964250480692) (lf 1062971565098647622) (lf 123708011454609)) (node (lf 12953575583) (lf 1117024660258488360) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426180) (lf 96761050193968) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227913) (lf 107762474844186) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p37464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1640b580af017a42829cdc4a323fe170c9c985db23f14e660b5808ea72746e425191ff272605740b4903b272f035c9cac56102a94e4e237857f11aa242c9c8c8b5097549de239846f02e249da9c6c47123fe4e348db538f893202e40c4809ea71b0a8c348538b8b7a329c9c4c6c30dcd4e1e40488fd08e21a447858fb5270b00b4046538389760bc49b288b6a6ff11c49bd53678e9a1d242e051cf8e9a1d242db51cd8dc61b5a3acc7590e2138ae9b384a108e611c471585d123a2481c24a8fb926ea46f2715d3670942128c25284710b8611fc23d937f239a472c8e791d12392175c24c908d1f4206c42de85b90f72142471580af016a030405e82c322fe3be4152802d011a203c46f890310be1a443ea82ec9c5738a4715805900c23be41b9813d270645fc060842b04114e0e01682a5011a203c46f89030d221e248d55381805a01a29bfc4910942453a07fc149029603fc93ed27d033d4df601f807ea65323ec481892d11be20844079328a6f74dac046537989de03b29bac78d26e94dde27780d7009203b29bac2ad02e24dce348924f011d4dc6348936fa6aa235a9b6c333066200a29b5d24f0d214da63be8690a6cf125c24984a1239212842e891d0a6cb237c42f5363836216e29b0c8b911b212d4237857ca64700d4991535f852a04cc03f535d80921244993535b835606bc1b9535984a248b29abc5d309754d5646f89028b7f012c22b45bb8b7e12142dd5353890e12342dc46c38d961b0c24752c18e92101c96047bf8e921efa1d5c76f0f310d1e19783470756011c11a80d700514d4601f846708ad4cfe197933ea69f17742cb534d8c6a09829a5c89511614d2601a9347811a4d1625a93439022223445c53418bc2165a99fc40507554cf61ca933b880210ba99cc91d0ffd4cde49888fca66b196429e53338a3217021d3c32702860e9a998c327074d24ee49e893aa65f07dc219532d83e610ca995d32101194ca60458005028d22564988894a64f139c2295325a4a2201a991c08b08924c86408888d11394c7e27580ec90f724f443d47558e7e1d5298ec1fd08654c6e39980f2903b24a43f8c7f1103a0472432c1fd01d91fbe3f7886506754c6630487108a03040c25e8500a62f4b5c19d5315a58e0cea989c13b00f54c4619292d8a5fb0c9c1f8814325f94b6638d92d8a5fb1cfc1c480fb25f94c3e26d8710a61b0ffc21a52d98e7e0df496c530b826203aa984c7090f354c1e20586d6a60b0eec86152df8e5e4b7a981c39108020c4421752f189d6164a462c73f0e3249243a992f111894c062008430a5ff0cb4399838f068d4bf60ce927d86aa49f441752fb880221b61c984308fe71fcc436433b864a0cea97cc7490ed21eea97bc4d525eb248445ec93711794bce18682baa57b094c95e52f1927a247a977c73f25dd490e07e811c84ef0e1c39f8276909b243c426486f865e490a3fbc35510de1fdc977c91f0ea54bb61c5842ea5d71a7c3ce52e98e621e6a973c88f1247249449152e5878e4b6a971d2b312514b2619792c884ef09dc3a992e1909a243c49352df8d361e6296ed05120de0aac7a552db870e1cfc192871b04424b663a9833925af4b0c49052d589d603ca969c80925a324c441a52cf8e661e6a966c73325694b2e20084349033249440c52c987f60eaa465c8cb11eb243c47a52c7a58a0472488c7f712221bda962c817258724dc43252c18eea1efa95fc7f710de0d52425c925109523c649e88f0a57b047492ac35524aa205295dc70b06e5206e426890f10354ae631a8372a56f1d2420587bf0f821c2c1688372a56b1da43cd52b38fe22072922c32f24894ac619787490eea1c42957d0c70556454a956c7690f314aae1968346a55304d403f52a7a18244a41558f74a54b0ab488e52a38eca0e9619383a4a54323c449e8814a53f088c139529d91e224f4423529b927a231294cc7690f79082e2f08131030e082a3d0c21304c1069e2ad81548347069c0d18159065e0eb438183728f3b1e8437d879ca52f0cbc3b783b0886f0cbc1d54433886e0d642194cd3995a334c3e48cd4a52b13d42c9529383124a46022809ea51f10043df528d830a4a2e020809ea5130ad424d804301414a1e47f9285923a225a941c367085d140e3a28502a5031264020818b013d48fe022923e85970b2c1aa927f90aa49f64928872a4f7011424a80a090af0abc0504257921e215a084c3330212095a93cc033053a02341758809126221623f5c08d10161fac44b844aa4ef023c2bf9275901a49ce48588d4a4e310ec2fd844aa4df10ec2fd8037089549b63978710a4d719dc2475269825a03aa933c89b108b237c42252658aba1c42931c561091d4936019924d011b02140465261806e497e136805300d149761c98434a4b713fc37b88c724b324dc489489f925a227a92bc35510c6495649e886ea4a710343b49246825304a41b95251925a2082927c90311be203a926c22d1016210e48e884291cb239c472524b87ce0c9c1da83a4a49312f427f52478e9216c43df42578e96095c1b95245880e490e3ba83aea48312c405a523f892a115291ec7490da248ee12f8636a47317943005237860a48d604b82c0a4670ddc1928227078e0ce2918c29104fe0dca660c7430e8a3302917c3e707d23112916c5e50c6148ae119823900512bd61bb838115e9) (ReplayFast.packedGroup 6 0x24b4498891d1216208442c8941112e2224367818f03723f8c2508d870932127c23682f105da0b0c93f93cf02ba3ad42c984cb09ea24fc84746cf8aaa12642de87a30fb61d3c2aa85bd05e20bb413182c3016a008424786c30d9e32bc330872f275934ce69984a7094211c47de921724260a943c4936b27b534ce25484a105be127c2aa8e55083a34cc41cce5f1cc63efc1508839101e237c42f82ed05864ea40c781b927c24112699c41d0952128423882a32652063c0dc93b30f121a4447d88fd1202240c49689311216237c41088591112203c41c82f105da34cc79e816124ff093c254847308de0f7c1f1832706f20fbc0a380cf24fd4ece7e18e6f1cd64f8482453298546107416f84a90942127c23893a90b7a0b0c9d987890d2223f44989328a76710cc9d9921c9cab11c485590af1eaa0a8c3c486911206237c40793e302ba059472a8fe2a7c711cc04753e182c21074239846f054220e440788071012237c496893110be208441a82ed05e2051c0a481d5049e0fbc067838524ff0d5493f82cca7bf2efc61181c927bb025c5b353db894e12847de883921510e7e1cf9130a7b34ed445853d791fa24c445853c985860bb2036c491279101ae15e8c20800301b4000806a90b70bc43ffc7ff123a216a9e4c43f279216429eac4e70b214f2627984e127914f4e410892d1125232649288c8a7a3095416e43ad865e0eb29e7c059016e02c29a7c555269d4f3602c8039016e01f29e5c8b9107b223441e53c9891e4f1e33f867d0e210e7e1cf91570f12454a9e2c41d03b14f0e00a93c1803e4efe15e8244a77b10fc01f846708a94eee123833f06e54ee69db91f3095647ba9dbc4a5094648029d9c6cd057a308a9d6c555255a16f29d1c11501d94e663dc85bca71b1dbc1d65277891e46f62218710910f24c4443509f8b8e15fa81dc33f01e10e7e1cf914c9cab06e49cd4e51921622226c0c88d102124fe018844890ab0454033483988e64e621cfcd8109460e7c0d89150873f4e8c1cf91b9210a11c434888fd126222c498f91bc873f4e8c251849f08e60e7c84f938d083a23f4481893111be216440782ed058620e47848059016202dc9cc8fb290730e7c251909f271a240448588d5275a47dc20e93a311fa24c442c82f1111220d472791ff1b02063c16f849f273e09b47d990fb0932010c41c815d02c240e40db80d70ab605641d686fb0eee0eac2478433145920e60ea83e3022a0cd40c584eb01e90e7e6c0818f274611c40dc885520ce0e7c0b0903b207e1a442eb88fd12621ece45884ba873f1074238839f207640fc34885d712020764374c90b10710e7e20e8471073e1a4447e8931106a07642eb9156873f107425184a508e611bc9038e551ca2175c0ec8835107624c446f8823110e217c4a28149028e0f8c17682f10fbe0e7c1d180cf049e09c413687b3127e1ba242ad3a31b02063c0dc9067083a49dc9d9816110a94ece24f847120763a8c3488059016e23f4058893105864ca642c82ec90ab11c49d9841d094a11cc23788fb11fa240449689311216208441a8859111205240a381d505da0bc41f1839f019e093c1bc82cd023e206442a5277883a36040c793a308e611c49dc93b724ee1a449948f3b26ea40da93bcfb523f2174c93b53b982d6058479d53b788e611c49db8f3b26e640ea9dbc47308e211bc99486911f6a3c2c047880f100e202401d88df125a24c44458821106a0f8c0a381d5066a033408a84eb01e14ca6239846f26523dea9dac93111a54ece348915290cf1ba4492885505991ba6439886706aa1ba419e53b1802a007c9ce53ad88de4eb249fc925127d4ebe05c938f002a02ba9d6c5d31d1936069d18d8122ad4eae2aa85bca75302cc9d3c0b5274b016406553a3a2620a8c8a953938bba4e4a9d0c5d109754e4e24c81890aaa16f42c985970f6a1cc43cc538780b202dc0574e8d82de15fa6c0ce8d08e24e1c34888fd12622164251849f1b0202e405780b3002a0b0c9c782ed0f3a107c8db91b50bbe17445654d8188e24e1c34888fd126222c46c09085263f175c25d509d887e1254022931e9b030b7c2198471270e1a4447e893111623a3442c849f083e0bc41768263058602d40108d810976175c2e8909c9b03250445884a3094a127c24c84bb0b86175c84f8d7f1b02428c2aa848f0b7a16e433f867d0f461b0c36785050fb632bc388874f0e5e198298fc61f08a93a3623893870d22240c46f880f11fa24c442c849f08e64c7c9c993951d1a3bc4047937502ca05747838ea32737035c0d3539580b202f40575393a73601649c980b4a63f11c49c386911202242c44488fd1262216425184a505be127c031939b273e3edc7cc8fb3083e0bc4176826304da0b0c7b380b5003a005400f806100be4e740ae931f1f6205a49ca8f3aa63f05742ef8d2f1a5a15542de87b906e604f498f539f805a4dfa9cdc2df019602cc9c9c2c305da107c2129084a70f127c8dc841f270e4e6c05c80af002a4e3c8fc85d127254e6e8dc841f093e4e1c9cd84a323fe0b7c21990a10bae4e4c55d8a21184247e404c855527154e1e8dc82df093e3ed49c3893110b20bb417882c304c602d400e8015003e0164785802d04da023487e880f11be222c9ce815d02e205948fc81a720754e761f18335057a09029c3cfb5093e11cc4049387011e)) (q (ReplayFast.packedGroup 6 0x1a3a9edc49903124f2601c809ea76700d49d953c3805a4eca402c88d10094ece9d984b6a527124494953b989f2045429b53b39162202404553b18556430a041c13b05260206040801501054eb63978798a73b11bc9c5c78d0afd4e260299380a4b30d5437b925910e1092e14583728487092c00c8242a6e7018416c80b08987130c2b35329807603c2993c1b506e54bc62ab8710a5a34ee425384a9242946ce235807a9fc70a541b9493f9fc605ac49f4fe39eaa05947f1487986aa224443c48239262208a843d08702d205bc7f15087a14e0584820504b804603c2469d2d111a53f96330851b0cc53e6e39487989e9f10fc2488469007e4c9a699c561037234ca797cea51e9e3cdc0b18f9a9d4b3a940af816d20453a9684381671fbd3a3e1528f769cdf1ff4404c9311011399e220848e9ccb46b43c391b29b0f288451787cb1455235646a890b113134ce0aa8b6b803a02ba4e9c9d31f8a05a47a049d382ca05c48254913834a4e6a482c7730f7d240e3c686909203102c16e48fd80b200ec03c4889a71a165a1d7c32f080a0eba430c86102d605840b78f3e90c321840b881691e5d21867ab81651fc9217e4da89d905ca274a410c09712b52046237878b0d9f17542bf4473865e0eba236c33501e10e7e20e82ec80db0e7c250806d2265106630f824681ff0614098820280db1b3c1cf84a7094203fc236839f0942106403686cf093e02e405982c3275e11c41768859126223f48ae8e550d2111b61cf84a1083e4582036c6cf073e129c250806d01ff06c48ad406d873e1b3c48184a70942127c9ca806d02ba11b407f8e8f02ca4e6c752446d88da482c0b88fbc88db05742368fbb02d24e5c79e446d82ba05940b8938a81ff03fc0ae846d1f7a05949cd904288db204424f85dd0aaa4d9c9cc847308d920460ae8fbf02ca4e6c82244738832127c23887890d224e7c4828473111a2182239cd3108320b7c17682f10586098c13680b51ed2005400f806100be0dcc15e833f048111b60ae8fc302ca34ca07fc49f272a107c78c83cf083e10647e1939f243501b624f86cf272a0e7c250841900da3a3c78a849f272a11cc2388f190f124dca036c39f0d9e03fc03684a108320b7c24f847308da48347df808f101e237c42f888b05da0bc4161826304da02d48838015003e4e743c5921a88db0e7c36780ff00da128420c82df093e11c49c4888880db128420c84a700da3ef4909939f0f12485a036c4a11206106416f849f08e611b42ee855526ce20847308fbf005a023c407881111be223442f888b113a0bb417882c304c609b405a9107002a007c9ce877d00da475422585f1277d2086250841905be127c238882111134e7c34888fd120224c4485885911120bb417882c304c609b405a93b11ed1208602984a108320b7c24f847308da1df43c48fc31cda00b4047806d101e20248ec88df1262217c3fe87eb00d20bb493085f104c60b0c88593c3016903fe24f86cf272a0e7c2508903083211cc23880ff10423a3c78893751e2920861cf86cf1206128420c849f272a03fc20f882122ba0e7c250939f1f85208625088210f1a486a410c4a1242103fe20f84a101fe3c6220cc2a322b903fe20f84a70942485c02984130832107c0e184a70942127c239846f08da17742aa936724363f0c7378e6b1cda4e7c016808f0efa0ee44088807101201b4446892d1262476444e88210ffa112403484cb04d2165407f817d2091240e25484a7094211cc23892191f8248540d89375241e240c0ae816516d5240e23884a1095248641518fc1093e129c90a81b1272a3c5c016808d101e237c481868f0be2202449887fd100e24b4410885f273e11cc9ba920f05be244c17682f10586098c13680b527864422489c4a70952128490a85dd00a6399473381c308e611bc20884190772104c48980ff04d2019408a81870409244e823817d16d5225e2ed92f090cf286c24746cf873e128436791329073244c37b46cf873e129c250915b073e225c41c86cf073e219c6c3527f808205fc67dc0d701e5219e99484a10372219c0b0816f2081219e99481b9031e0a8c25084711caa1a4447d88fd120224b4498890b104220d442c8889083a0f8c1ef84a90942127c17682f103aa0b0c9e7886719f649fc752486786f20fbc1278325022e09b4433532989424ca40ae816102de4e2e9cb9040a6530a8c250847108de4ca49c4c4a11ca94ca63488901121623548ac857f0baa4582856c01f0489361e1cf84a120d120e6367839f094e128423984711072482c7de9375242520e61cf84a10d9e361c20e84a905be127c41c839f09421b3c6c382a3083a0b7c15e84330f3a309472ac7890f1a4842418c8e71061361e23984712156429c9ba8f548d9f0e7c25384a122b6176c3674d33a73641225b5d39b208d24fe0b08f3c8d9f0e7c25384a122b61b3c44bc4a122b91b3e2aa8d3309320b7c21984a1093e11c423682a30d9e10746c3869111fa23fc498891d10b2225c85681b916d605740b085932502132c27a80b7205624fc7524b6b883a126416f849f1caa1b9c0c58b6b1326164c24787310cfe1e6272ace55157942b616f93c90b7a02cc05a802127164e249ef4e55a7ba308a6c3c4a10f124582367c2a30aaa34cc16f84330952128424f8471215e42b43c4841f0d2223ec47e88ff1202) (q (ReplayFast.packedGroup 6 0x21de4608876a9a312f42f284d50c02533e47688bea99b094494e8912a99712f427f84d5117a231aa64c4932849531e396875b2555531624994c389de114aa60c01f048d52fe36c86390db952f609b812706e552ee08c8879119d24d609a8934a55300ec95454b9830224d2a5ac0d7007613aca5a54b7807652d609a80eca9671b9435554b1888651c2a57c505099152b6273845289ef1e5427b8598a95719dc93154a98ab64b4406b94a78b320564a52c40511cd528ea49808aa943171c2bd549f89360ad402180a4a93b126c06382b30145526e14e808ca83b00f4a0e549981d61ce40765497836212bc9ca5495817a12c49b9935b27293a3e2588e8ea9274c8422554918cf6523e33c8710a91b03ac07687392555522e3be857a81eb03d41145489a5e21c4433d848ea8fb12c436f86770c3251f2a43c43f0926123aa42c26300d14de60249378a9070364264548180460912a3fc29d04da5196a32938881eb0cd4077c0f5002e03baa3ec60d28e151ee9c28e6f270151e614c808ca8ef158c3885475818224dc16b9373035e06ac9ad923108560c7aa39c5e504a218c439188f311be1802a38c4970d4e399e3ca879325e2399c388546f834a4fd2a36c047048a008c076546b8c56117aa34c40311cd517ea2f808aa87b19dc158943ca8cf0a7493094659cde4e12a31c895267250aea159384a8c3207c477545f9016517699c8066a8b712c49c35459817a01642349312a8af185c232923ea8ab1df435354538a72191429b54518096189422c544f8162077c05a47c3880e1dd43e153198c2a4c62a26c601289723b4439544988f6121c355544791ea204aa22c2c305d5510e0248617287d5106057805f06e550fe2328454a87b1b84355543b8cee1b7c3555439895e16f2a1bd4230cf619e4a1ac4dd09da1c42a19c549029550c62a1857c825304e4094542f913a50b66c0808aa85700d49c48223089550a630c8244a84f1b9430c86aaa84b00fc2779412a847124c37286170d55508602080f2a83f010c157809ca83b0a3403c541b8ef20ebaa0cc263063d505e3c38694a82b1c343145263895a498aa09c46708a55016a02844aa72712b49c9541188f6027a948c4952521183610a860ca81320e447953f582f24b429f5c5df0b714f0e16983aca76f15240a45399809211629c6c6350dad4d7e34884750afd4d660bc89348c4f184c3138710a64718cc95852fd808e5022968c0d702a94926016808aa45b124402493f49d1f030416b80b09a6748c418f4945854a4e124a1c2d70165048e091812f06e51836306893d8c6617ba49bc0c105ae12c4059493581ae03b2498c28d00fd0a3e3ba8407075909f613e828f06e522261978888925f021499147eb806a1faa496c4a12785249625084b6923b0a8c747491b838a4bf248cc43b27d520460b78810922f00ec9af4915895a4e62280c7450a01244e3a19358921f1d0c91646318e8618c2224c43b0891113621d844c888f10ec223444b8876112a1d4c327075113fe3a284fe92171d1492447518e7e1d423a9c73f0ea51ec63a087b088c710f42314145810e05120a5c08702950526043814888b710f422d4461887a118222fc43d08bd051e043814686730c9419c433d864a0cf222ec43d08b9022e042808a811f02140474091810a0242483c1791225239e197938c911b22349684891895e34ca446c4a1276d034e44880d290a32244428481f9122207a43ac92510e91fe649287f88fcf24943f347ed911a1fb23b3c9310ecd21c64988870802724c4009484192622102466c8e71199230647388c09053239c41448ed921e23b241cc937107123ae49b893491bf24dc475487d926e21f2413c937104d084649e821080af24f402b482b927a20aa46dc8df1289222e46f888a915b242c4a147e9923a1fa2451c91d114520fe496883e8fcb24b43f248ab925a241a454c92d11b51d9e49787668def246c37b487792321bda43ac9150ded21ce48b86f688f322b423c4871915611e241fc8a908f10d5643b8354902721d41aa47f990e60d523fac87106a9084641f821081a7204c06940578fea015a3f3c7f900ad004e3f380128fdb1fb400947e98fd2004a3f2c7e50025503e0bd809f08fe0552a06c03f08a94d4621f9350a5331d2494c45bf887e16fa947c749251d1eee3a487ba95eb0e0c57a43b1865e0ec23e1c7490f851ef63a487bc899311042644453887e114a3e0c7490f8148ee3a5923a8c6f1d2c31b52338e4a48ca2f7c4430bdd114621f845088b310fc22c4457887e115a22ac43f08a9085e19882168a171d342855403887e500a9b9c4b126e54d7621f935c99831cfc660523f887e48faa05c4cb0b25237648588dca8130dcc0979407867e03aaa02c8950ff9500e025849109e6189c22c52958bc24a52978c55925e14a562489294a80303042f0820b026213ac215820326b6018416780b127ff11ec2428592a7fb0b3c3d053fb818206940d38207003a036c214842b015a4fe61678372921b237c48653f78c16186c38853f5887e139c22c53f38f4e1afa9b1c4af0aaa17749b153f189624fbe16b86d6810703242358082a7db011c12253eb806a0aac2fd87eaa7d310a416a831ea7cf18ac33153e589ce14da9e1c08527854f6e06193daa7c719b435f53e18be21a5294ed29d04e54f7e22593dda50e) (ReplayFast.packedGroup 6 0xa9c8674c07980e309460983b31839301e6038c15077e3022603c3b90796301a96cc325077a4b62a02c031280a5752aebc18709ea012407955d58062019aae9c03501195086196833328415746018802f1b49573e40488b1096d4f4e9e98146a94700d4a51410b821600a2470c93b11c1320e1ea83bd190557369a584b6ab970a94ae4c29f05463d8aa81c71b2a054cae01a932b0891571e3a587490da5571602380ea8fd710ec3f5553385da01b49b29532ab872c9458c83bf1635549e02380ef01da0cb4a9355c18cda129441f55bf854a1a42aded2750af956ee2a4857eab73150c2518870ab6f202c40492851162112425a84cb0b37170c2cac59508fe166a1d7c76f075d56d601a9554ab6701ec03e825529e153ee01c94faa6d74dac04855b182fa069aad7c44911aa15f2099c1b5026556b624d928aab57014c22e55a9a6961122ad3c1672b4b00d40455411807250449e755a3896202c2a7dc49b29f5568625893cea58b0cf4962811e8d63192c12246a98d521204358559f8ac2055a12cc02926da09641b9476b8ed61db4247559d802a007c124559b85b606bc0595599887e12442475597893206242c955958ed21e5aac9c71b0ea511ce1fd8472ab2307dc218558f8e3e0e041e5833aab1b102c3669298ab171b143e043af829e0ebaac4c471116612daac2c7690f7d427e2a1909ea4e3202c404928524e2561422555878aaa12b4247557f80660aac04655718dc212c436b5549aa7224929efd1332a924f7c769555f855e0292aa0c16d2a6e54faa9dc5d1096552ce264948ea9071df42c853df887600c4a59948308e2127c25084a522f246ec16b80bb0162215c00a90e301420a6415991b90bf64f7aa41d131290654ecaa0911d2abe4a14459953f2386010415980bb0141557e018844b0be237246e691352ae244e42e9953f276a0acc37288af11661ac4020889f26721df405285452abd54eea41953b2b0e55fc88e5587a50a22cca9f9134aaff02ec018927110ae430aa9dd11d2a7600c442b957f24e2550c82955838b26166c2a0877d2ac320fc47d869090af010c42b5483ab065584a41911caac32254ab854838062112c22485f109965584a415353a6a616dc20687bca907014c6e78dcb22720acc37286b10d561e542469491227a175c25a88af113e117427c9482aac300c493890c300860abcab05583ab064472ac2c0530ffa2284033806908be0e14a6655838062418ca9d8189283e527486191392b0349c4abfd2852ae722cc49254b3a96655cc2509130a96319dca58848eaae755cc7bb557da812244a2a2c0530a861512abdc84d10d155ceaad9573226953fea7f92d0aae700c4ab955798bca0464abbc2732acf559c300557580a600c421d87fd114222c4033845d096a045c2e681cf011624bc40594cb250a1c8c225557389d655c4404808b02ba057ca548ffcaae322c425a956f8bae44f2a59d11d210a52caab6c0c103620822a59d56d296551d63719474a9673ddc0428031087644d4ab78809112a022c046844b08920a642f8857110e219ac34394b3227155be45884b50ba244f2950c11d2542244aa30d4610c0155b66e78dcb20c650060c39400a7f705f49fd55358aaa54d2ab5c48d0d5555a60be855b0b25559e46f8848aacb12342c95563808255860c580a4aabf05742bf555d82fe4b42aadd5572ab34d0ca9f5557805a55560b6808aaaa754f425a41a982f206a496855518e8e1982a47c6b10d561daca47554f8c2e48b23f4c7e91015553630b943aaa9712bc0d880aeaa93119489755478c3e1162aa2c83f115d550e063928caa83418ca9d928caa7f174c25a553d900a22e2a9dd11d018e418aa9cc8a3116554de9a1808aaa6b12bc2dc5533916e12daa98c02d0d1e493c046552fa68602328dbc54910e1421625084a3094a42148dd9179236e54b60d88936a87306c4a1c552b847e03baa94c6770db14e5e0dc93968157121405592d0aa131cdca84552781aa0dcaa92c44b113622744228805045a548e0078068aa2700c4a8955218176507aa8fc3ad0eee123a8d9c135236554763be86aeaa37045407854c588ca5312a8cc4ef01e1499e933822caa2f4fe4a8ac1bd015d544e93085fb280954462af855d0c1d543e02084952985543601b85fb0899542e01884492a1a019a2a2c5470a8a00c422e806701fa542aa86c4cb2745542e224844b08ba117c26785e524b5225e2aa818b112d542611f92aaa9871194a61550788ca4d729c3d38708124f3aa52c159294a0552a82c28d048d50c622488d52861160e3c385d50b05540e1be8750aa03165c2c987310ed61c42203c775080e1ef2a7fc40502b153f625781b9270d53ee062862185660282307c60f0c421c424a1c0bb128517ae022849509ce1194229425b84b617ac10b427d8bf653ca099c059017e4fe413e8132a9f3176c2c854f79b020242a7ac373026704cc47e54f38cda1a3a7f1c2811fc553c609f812b06e549de3c9949124ed53be255883ea7f302bc9fc80b0a9db0b6416d8372a9d706f40df8372a7f310249fc54318b9250c2a74c18129cf035c0ac54e5891e05643bb83aca9c7202492454e19b020232a6fc45308aa182ca1a54dd86e61d6c33454db832a153c0a3503b826e40eaa6cc2db2751535e02f806106e54c9e0db9326a9ab15442a994d389aa)))) (q (q (ReplayFast.packedGroup 6 0x5740e88285084242e47ac95a5101222c420a428582ba0a14ad2880d10121ba445881dd217210565a790aa850b05747ac8fcd1e86077441a883710464ce4a6d800d017e575474a41d188662cac64b8075019501ae08a819b031648b484a8fa908420744219806b230907460ae819b212a10840ee88351012023c0458299054e00b48798eff050a090a0e4c115033605740e481d103ba20d43748809116a569425d8336879b025c15e433783163efa0e8c15d03163d64ad28809116212ec855406b854201aa0e4c59d02ba106c210841f082a3f9c83f818b1eb2569440488b110164ce44039251022a42ac05f81c91d72575400695e5096907266c68d8f017e3ae4aea804f00a249f20cdc15d245a062c8d78f9d2b4a202445884bb2265031603895e30e661e54398856901de045406285930aaa156c0cd9089238a40942e78195167e057c7ce81c903b61ba445a8b4f226507262c5908883371ccc39886fb066e066c0e481d118c257b42398c0d078231520e8c421083e0f3483f8c6b061a30320e4c6fb0e260f241de83d10392327c639941b2582325c5de8cab0a3a4bdc65041c9abda11cc60b419b8e661ca437d819b03922cec63281d1083e0f34637907f061a304259dd5ed08e630441e08c5c83930f241de83d1039257b42398c1a839331eca0d92c1178232cc0e485a32171066e399872f0df61f5c3e58b3b064a0ef41e8837d167a10cc0cd8c7d283632745e1851d0392328c2d090b883371cfcac292c125f20f94205840d18f231d46208bb30d661b140e48c7721723f9c129890f0336511a59ecb3d16864b0463c830d18292d0e658830d184d2cf64368473062a10046484b3b967610cc4368315080231c259dcc672b0a4b042068c51174e050c0e48fe6866f1ccc3948b3f066e2d543eb8b47165a2d4a19bc7310e5e1ca419b8b3b0fae108420f83c7171e41fc1868b4296771ca437d871316762da4af6847316860eec5ad4b3b86fa0cf459cd2c316790cde19b8b890fae2d945c38b2d862a10ca19bc3370e2608941138b3b0fae2ce428e8b2c96732d74af68b3896772d0c59a95ed060a2da4595c42116552cb63eb87cb0ea6248445e8b2d169a2d7caf68b3a969b12f426a4b2d965a2d845bd930316f12cfe39987310e521c4c5c18b75169a0df45b7851d16ee12f459f4b3d9242564a062c72f0e621e5439995e300e2124406291af212a475464a84210bae2d345b184332bda0c3c1218b3d165e088487940c58e5e1cc43ca87332bc601c439480ef093211fc23d81150df61c4c09a80cb05be45ec8df80c5208a20d441b88092672569474a8fbf2baa175c0288b7d28ba0002822c421022a07740ea85cf0bae063c909953525a216f428e92fb2089031675c8f592b4a0314405545d97062d341be8225281b09ccabd833ca37f50347ac81651fce4b4406b91bea81b10840b0816b1f7e3d0c2eb92d1272e063c7e681db09461ba497ac8b5096945ee84491331f3a45ec0af95f3204a005c96891bf82b206dc1d651b9901251e28bdc5d710ce5692822c42116ba05840b58f429657107c83f40718e621ccc0388b2a969f128c25a4b2b8b1a03ba433c8090f651b0613487f68b17109405d917a80e316142c5858d2bc61ccc3ca87310e5e1ca43be87130ad207ec03888670d822cac8d784210a5e2d3c64a9044969f10cc1878b4ea08b2d1c5b48b5f06fa564c97a84d8992b05ac0b08fa924fe40c2595c52f1655307e2f292589817057cad24b2b8e521cbc3ca87332bc616342c585850efa1cc403881fb10ce1b0408a85c30ad2176c28c8c0b084244cc77a91c51656128c13184b52a7a0002605c115181646fc78a92130062307c64a945d106d32560ed81dd032a05ac822927f1f7d307e02991f0981704546058ef5238a128c25a88b32672575402991b8981704543898c0b097622dc45c88db107a1f7c0ed81dd183e10cc64a8c9325ef169c62fc1032995307e18a830d18be0f4460f4c0b8e26302a67dc30f0865302e6058433061e19a2605cc951936317c64984bd06fa2cfe97b9592965710942108ef522f619a4018830d0976090c45888b321ce225499c844b000208941118c0a8d8307ec84a86c12155219e29784508d8307ec3608eb88d8f4ce445984ba8d8307ec08a95f71166031699c8073abaa014c850407183f601cc03a8071167e422485595f7116220244438b2b018a3d640b28cfb1fcd03163349089018a41fc21986e7083e199436086c710cd2caea069095211256945958f59083e031483f55f78b8612e425185db21712cfe0388b3f227205ac0b095f719f63d0aafbc07100e6031405280f30046091c15c55f382be33ec8124b3f80ea5034038807303f604542e18b3f235e57cc0ee8425017e45eaaf9c8351012569405b8f9c967f10840ee88351012221c595cb3f165610cc5a7c3150cd12cfeafb8b4f16ca57b459f82212be557deaf895f32bda2d72afac75311be2482af9c0a504863dbcad290f2abe3088c11283e2a9830054a6055ef894a12daaf6c309086557ae02380f12bd3008c12355e788660e6aaf2c46f028d578e3ca9172abc30a9c04855df89221142051c4990312028aaeec5b1081a1f02aedc73f071203ec3fc55d98c4e012c22c4c09855a302296acf33055a4022612c32d06664b5260ec2a1254a44a2609cf831813) (ReplayFast.packedGroup 6 0x12ac9f95603864e0c9423d84870d5a32cc4738cab18b52aa609288fc82671b9409980bf092e0c9c1498aa9063619ec16983ad156d57f601a95b3124904ce3728de12bfa04cc2438aa98d5a02fc1938325052632cc18d832105a632ac4738aa8ac0348d445755ff88964d2c5a755fd88f604cc6f055fb806a022c407888b064e0c94153955307c217c466dc77d0d5104ce99280bf00b202bc05884090646354466d8132abf35564ada50b9806e42e25b0c2ad16c14b161bd92c4a9bf1194a6f55f7894254faa9dc4a52a754dd604293749e2b1c7478a55f38e2e1d4a59dc02d1675564615292a4a7630ab49d8557187165642a13c2d72ae132ce158942681a70cac0694211865208425bbc03b16ed327e1be8cb298cb02e463243ed87da327a5b1c71b16c5504605b9410a9870124a61559386fa564aacdc4b12b3552be2ae94ae928712c44a148978932225a9eed3dd0895579625781bf081602d2ab1c4992ac5031602280c48c1b19f4306549b806a526aaf1d5b3096d56f61538d96ab674d2c2255553806a0a9caa9808cab470604a5a557582be05946be556b884a0bb2a4dd49b053a554e407884529dd16a62a185a8aa8b22a42d551b3807646caa9ac7bf0db151e61509478a64b059cad39325286524d601d8934aa3b00ec0969358a8670cac19394328fd30cac19480350fd25692983d3070da553e62ee8592a9df0ca41928033045d20de58188372b49529e21d892ea73706049cd5479864e0c940b5841d07b1517602995d4a8a31284575427d853e09f2a1fc55529f150b6a78807ea83754fc9a18c46a627016405e9312a82706bc7f1540f82aa12140574e6f9cde0002856c4a3215950362a1857ea817123c8dec44123794f0e24c818b01ae156ca53955ca71705fc06b950aa6ff15fc335951ca5f70ad435752f781762e9a97ac46521394b9e0bf9396a5c32ce4492527d805e499e1368b82845b0194007822ca46b10f42a184a7107d47c62b280b3278641128e6c5f108a14716024943e835315840d451bf8afa128c93992f4a35f185c228517b8926514285cd267089542b62e684b4a12b035c0ad46db8a8653ba36ac6db090e1b52825c49b0149411606b8152a04b14242dc4f2f8e4a0cea430c8611e5d3d6638b8751870e1d4278ac3d3044e0ce2728d12d054244f2715c2a72279363e12782729b1b1c8419d4cb38e360ce2655c38b19531ccc9554ca58b1a1e72651c7652661328620587c0993f1f243afc75f0f61327620186d8992b22dc25c4c918b3217c4265844c98fb0ffc2184c7b81220f8463bce51101931d69eb869098e724ec4234c71a5ce109a637c44b250a11e2633c967005131960d2817b281e027c00e847b015d318620495b2872f0e5c1b94c55a76a15fa628c41f0f161f7a623c16d011d31062e185bc985f0bac1bf82ec984f46bc1508fa898370a6c1cf4c1580f6196c03c4c138066526a608c26d053a0bc2067c0cf01f6051a028c04f00a130160bf928a97e30a6c5a146dd89161b725c1c053170624925ecc4af03624eba5e1c11503b92f069ec857e977b16642908596976755142594ba785ae568a5c7c01521592e262548aea970f06bc9184b83aa7a01a25bec9252a7a4e225bdc49903064f225bcc16f27892dde06a812501e1188e31186110e212dd605a81eb01612d3e2e28b4e96df12dc71584ba96d31284aba4b6588fe55aa5b1c37d06792d863c6866d26d52d7e19383f110f12d7625882d723992d6e25284b896ab19b433a944c968f186424d82b528752d0e20e82f0967f00e424a9412967b05bc2e4854327152cee0b5809096734f5c3474b2b80621122584d3cf270e56ca581c03508912bbe2f286712812243a575c05308bd2b9e3be868c91ab0a94046483782ba502a376c2a526fd162e22488d50af51366091820889a7186435444738afe50b446c441b81be132220ad32501150d2eade808e866f136437684d283a30dec08e41218206242a08dc1210696046a062c49508a501ce25095ce80d71cc4399806b030e04c40774071aaa6019a035d5e30f2a0314035807103163d642eb833680e31cbc3ca95e300d601c40e885d700e50746916909480e748b48ea40718f2a578c062806b02ba00d4ad2880b267201c408a80730bae04d478a81d123e101ce08a813500e63ae20e8c05300cd014602892be80e30314394872f0e621e5439995e300e201ac3be815d03a256944059339100e227c407888b006a022429f94a30a7213e420a90ab08d63ae485084a12b55105621085d7082a11ac8f891071e2a014caf88068882b11ccaf5830500ee032a0e8d0890bae44ca0cdc4a908b901ae06287950e5e01ac0cd41c9894212d2035c7290e5e1e5439995e300e2031403587130392074420a843318c232a41bd8b39067a08642c5923518411056394872f0f2a1cccaf18071018a01ac0e8871303920b7c20d95ed060a0bd46308ca9194a2fc4623837b0829106e394872f0e621e5439995e300e2031403581d10e26072420d818b08e6304a2c5cc61044e3292239c0472096092220dc2df184230346198c2f05fa0c3c1bd8c0517b210561278225050b09cc970875283a3108483741c996122bbc0e48b0316560f1c583830d15cd07261be932d2bda0bf418782df15ce2bac5708221049e5032035c181031601ac0e481150336)) (q (ReplayFast.packedGroup 6 0x383e0b581d89c0b156ca744dff8baa10840ec4df580b200f49b64de785a602cc1ff831c9b43005ca40428385060cfc1214d97809a52145c74d9582d605c48534d8b854e43226c4d0950319360e93a80909afb017ca8a4d7b8a92059c2bf4d71837235ae920801d02b5359e23f848d0d59358e03093f89aaf0b4c0594d55834a055a5c3c2b10dca186414383dd04860cb45c34d5182ba05ac75293972381353e04893210891337625284a11e1931ee2e285d11e4d2e1e0609449170e0b3c1698a8d064310ac1488320970f030405880b30636017c5c348fd825a23f2086c0c105ae5104acd867709621b8436c810d18ef1c2c3df4933806a23aea9784b6911316c42da8538905b017c0de850901aa049c08947e78b8a174485d478f892e5222378d0730b9641b2377c4a92b551a66ad990ac87c3128c1edc54f107d0f6637284d286a3129425091fa869b15242a190428293153c0ca8148864715fc23784b48343174c2eb9168828b174c0a2414b86660cbc0ac41458b9a175c91140578646376402b8299006a0234407888b0fce05146e4877d064e0c94a3c882d07b6107c4838d94828b015c14c8035011a0cac4039251101e222c3f384970ad20d44378834d0dde0c9c19286830342070c34c8dc907c20f6420f878f126620ac4448d51029605142a7819e911305f44754699834200d402b8299011a1f9c24b815d269e37240b288eb1ad6128cadb4323806a015c14c808d101e222c19383251b921a643be83e102ca37643f383230ab6354234ccdc31b92376402b82b1053200d4046880f108a1f9c24b8d97064653bc24685f10dca1a9a191c057053200d4046880f064a4cac26588091162222c3f38497064e22243be87930f2a1a641f0832302ba12d42e185929113015c14c8035011a2024458888926550c8e191849f0942123c66e91bc9113132c24b85910b8612ea3f3cc7718f6222472e91330fce1e2c735488980ae0a646f08889006a023440488b10352362263dcc77034335cc0d08dc898ef22246e18057053200d40468de108760214194832b100e1f94026880911620bd46c48dd885eb12bc0dc80af05ea02d2475c55b2681068601a81a0869f024463b83d8851305f40d28b6b034d01e6144807882671594a3b405780ae17c41a78132911335449928de0826704cc6e1434fa93618646cb40579bb204cc02b8dc3092e00d41a78dc9054202344078809111622c441686af0cee57bc6fa482d85420c9c192877d07c20f6c0b2841f1ae10d3e02b890700ae04cc01a834f1c0a44cc0d08d82869f04cc1958327006a20b41a788890542023440788071012222c92888b128f2353caba814b08de12da444c32b064e00d40428d572aea022c403925111d50d3e2ad8133105a125c01a80d703024e6c0ac9397036e0d3c150808d101e202444588b128f2362c25184b90b8622221a7c133006a35f471190ad116220241a7808c905b0cac1938035010a37fc6bd816b0116201c928882d1aaa23ae0a5846f276520b66bd80350116202445890ad1c1e0d260dc939a80af04cc02b83491c0a44cc72e87e7264a1df46b1956728dd0d2602b8133069220b499288eb1aae1f9c3c58d7091d700d4a3781790352035c23f848d0d5e1df43f38e230b8a2d3c458934b1012132c0988c1301da011c6d0482d83860d4419586f1069a1bbc19383250d0600d471082a1011a203c403888b24a231ec6b38165028a052c1f083d90a9e107c0cf878f11d620b263dc1a5006a10ec042832906563884150808d100e1f94026946f02f2121423f848d208a02d4a3486ae869300d46ff8e092b7a05c40d48c7b0115015e099834900ae38148998d832b6a31dca3c405782660d2499280571c3257ec407888b1bce355ca3c8d4e9bcf57ec4079365026638643be8ab501120d3c6f381b927520b0c1768dc9083a35caafdc035011a022cada83d71af938666ff878b1c314d2e224934b097556f66aa93251c11559e23f848d0d5d379e6b995b5101222c46c4cb4f1bcd31ee4048e0f105f22c45a747e7864e0c9401a87e680af0c9c19280350692015c6bd8d7d0fcf0a840b88c7a869f370c1508dc8869300d47108e091b120686150947918ee023202bd5b502da174c02b880d2ab649cc237857e80af4c941a88349069e0d3421d80852b6a05b42e9880d10121fa43749273116215fcafb85430fce015c41788150342047c0eb55538ede1ccc94b939b0f3555469a2808aa88312bc0d880b2a56b006c013824082671b940994df9895e02d255ac47b090e1aba54ac3fb11cd2a369ad94408deb1d34087837287bb1d2caa8413382660b7c1a4834f0dde1bd4193868307ba04cc1958327065200d421d80851b9256f40468a95100e1f940268a8d063a02c41fd9602951b0b4c4738d970d5217c4aa943dd8432186414386a906360b4c4738a95151a2ad4ab3929e821b0b5c25886772b8e2e9c36c831b016604342069230826703046b980c102660c8cafd8619050e2d943548243256a581424b8cb3090e58241ee8b8f01690f763be8327064a00d416988e72c16022c407888b1b9237e421083dcac170574aba816b02ae355ab04c0c101520c64b03c38b18f958166ec96051be94ad630c86a9050e090c39982d7096219dcae3947d256a1b62afdcdc902d657ec6cb5605894a33a4aad8de0a7e7) (q (ReplayFast.packedGroup 6 0x1df455f85412b821b9c219800b133a289c0e695d49b93539c360961d1b9224949ab914e9b93587435988b1115e22cc9da9337112a227c45493391b9137362e9873c9b9300c422585f316561c8c03696230ba6133439e8dc91b9a44c45c195ab15d651742a2827104d2243c08b88f311ee23e441c88cd10f213fc3d781990b55588e91c914eac3b33643598569247222e441e8897226252048a89611200148e62509238954f014c55354e78d82539c8b882191be237b49e79152a9cf1b04a73961cac43132caf5561dac3a47e69ab892523f158764588895165600c4225872311664ce4457889f0d660864b069152a9cf1b04a738cd8ac231734a74560d8942014c57580692a6709a4584551b82c20772a73c031116222542258b2b0e4622bc44f88b726ca1acc10c91392ac60a645a18269161251448a9539d85860a6417646c18d823ab29afc0872c391b063608edf2a023afa687c4250f4e1f7a43bc4bd10ee2d32360cedf0d82343c66e84b6a58b0a8c7acc78d1a5f19b43484d0f91624cdc76982a31a1e1a443c48ee29a1f19b477046c18d82336603684b68d833b7c36084a11dad2b0e0b7939c8d8322c499b93b50d823b6c2e98ed30e7b0a8c3c6816f26bd111e23a8895276a111c342857a8d831cf400288b726ca10ecab18ed3053210741cf8b430586098c275956305323b4c4588823266e1b049e186951d3a1df40b08abf29b6155476e473d917220f445b93651162225444382190876112422584cb0e463b4c151841d073e2d0c16182630d823b6c2e9878d16f205bc0ee83e301f64b12360c5f11da622c444380432786062c74e808702c21b0434283e3066a1cf412346c1917220f445893370d2221c43be85410d812afe24c818b0b311cf601180f28d8312c424c85990b22170c0ec818f0166490404b8b8e893f05fca7343f7829a032c24f835f06d61cf43a3874919c2343c6a28d2319b234bc018892509422e0c45888b7115e22cc138889526ca227c99c8b2b089656aca2e872301fa349c216841d073e2b0c55f83f70d812a9e2508031116222bc4598895113e4ce4595844b15d656ac034872304a212f4577449f9eea127c3d08f829547107454b4a8b9eb223d449347a1aa023d7a24fcf4b15163e0c3d0849e95430cfcaf547a185863e14af788b726ca0e7c7bb449f9f062a840188a8b029a032c55188b1112a112c2f888b32672127c3d080ac95472494af78fb6893f00c445888b3112a4ce422585f1093e1e8600a801f009a01a413193be893f00c44588895089617c459584cb11664ce4457889f087602c424f84af1f0a19b468d8f7b1f022e0c575945d07b6098c31581151e661e84af5833f264d2a860a68e84953f021c1f04a8b9e963e0c54582c32a652a2e0a680cb096202c49d4801d002a01340c786b31d0a546c54f8aa50c82195c326865b15462a9c5508a8b12261c5c138958991e24bbaa8dc0310d663dec49284a1170648e445888b311720b942e98895267220f40ec815d2a154f3e01895ef1162225422584490e4622cc99c88af113e22dc48684a528ba2bacad5862d0c5e180408c8117097a23a4477887916aa4a6c48882c50d7e1eb427f5239806224945c188b1115e09a444a889f0892112c57595ab0e46243c5a6922b918223da70cc723161348e448788f111d11c160eb80cd2a3505365848ddf161256246e38df32c1a1c141b7836b06e2053401c80b700b20b7410b9411279e02b424184af1c31053616e8039016e0164a0893cf015a11ec24184af014207040a6922b2b7958366bc95a1058658342508dd6ac1b12dc45b9365073e373aac4cd1d1613562489195892c42588c584961722be19b4b0890c8961312c4b0b846b007201642228b090e021c3c9b6960d1b59588eac48f7c926300f42358930ac4356249118fbeac3f12c4b02561d8a925702b0dc66d2c21586644d93550d29585e235828d279958561ed8ffaac2717eca785611806e17ec14f93dcac1f0cb41988246ac1b18a42fd8a36ac171284251918cac1319b489555bd88d64f32ac4d589016e11acade84b10dce2b1ab02c46b1611580e25284a1240957ee35a85aaab7b00e405b80591612257c9b65589ab123e0aadbd3c70db156267bd84a1096e22c444a926f2ac23d7aa99c91d1eee1074a9955758cda0f6aab3c6e70cc55586146952f80b2545623592a8873f0a8c1cf542d88d650b2092c12501aa044aa74c19529d1540693780370bf60a7c942958927b953c633693dc8807100c16e54ef9f023e14799854f2b8153a60b093c492070a8c4814b6b895e06e45b5815a9e2f1e243484ec79d8e09f478b54898a925222a6cd355282d526e3369560845b211499c822ca913058c2be41a7803a12640c181a7014e027aa40c4eb278551e606b804308fa11fc014955d04264c9aa3bc2db037e4902a24c4250b9e07629cbc0870a9254fc620d5c1115d092e13d824a921319b4458890916b6310435f537181b6056a620c7a318814c960c193218ab61662911c0b7238301648d9413f80b200f403f828d00b204fc16c90bb8c6a1e8209fc13f29e24c9ca6c4f0d967a1e349b84ea590fa1fd2735c0d702fe03b272ec1830ab6055a1edc08707b5388e2b090949c4354042474e19838205340144b0980b202dc01c8b0896732ce485648d382de172459e88d32789) (ReplayFast.packedGroup 6 0x16409d941c801b0ff416e400b829a002c00680f49003095c434400d801a448a2cdc44b250e1a4a006c00d20d1160633686da828f063c9cd400d9db216048ae9133001a1ff440093b50dd2051c8ad8b3d22b10e8e0b094db02920e8c06894d2828f00c444a84490996208c899841d0082062ca40915b200606540b08aef29b5003676c858122ba44cc20e82a3006200348ad814722b22cf40b7878d2862235c265888b07c60cd493f9002828f44cc0ca88d322b1003689982a3008200c4275818b2902456c801841d032a153c0b0800d022a03bc0768335019a051c4129251111620cc1f193c50efa166a006c19500ce075400688351046536a577c1d5019a4e8a2c0d0690b024b9c80148858876227c2a2883e8b033b648ae8581100521ce21d889f107e2bbc22f48039c2643222c0ced922ba403c401889311322274939880502c64944a19889f0a92021c2ce8031087644cc036878d107e45346ee85810cde19c4029845d00ce045c6f24803958616740189133089611242a48163010e01b421d878d0546526c20e85f30be213342678ddf1bb637646ee914d22be014c30688850ffa200c3fd887126ca227c338845f10e60bc447a8912910b014c26580311b72019c19a8345022e0f8c38888850eba227c6f2845ca01f225c8ac4fdd8cda12a441f4f0d8cda12a44384e13806249bc2fd829f04da227485c88052a45379626784cd24b536ee20087c09b73019c034811504c657aa561c4df1b711ece1b9824b07ef1d6c33040f59efa002e0a683f701ea1ecc00587f1894a12848c8400b81ea1fc40058de5096d060eae6926e801703d43f887b31da210ec0218ac31b7641f4840866d030641ec2e284b3116222bc45988952b720f6c99c800b27163f720c1c043096e10ec45888af266e22541ed8b2b1fba132c0c14dbb81ea1fc43d98ac300863b4421d84b7116222bc4598dbb276a225499c8b2b0996384c336900f01ae05fc93f950b28420cfc026800b00a657042a0955d02b206dc1d6870328f2029414c918b231a3c348bc500f8cda428c9af9019167a403a851d19b07b6405a709d19f23462cf48be4dbb8fe203d43d98ed1008610ec45888af266e225459584cb1c2619b485181838932060c2ad80a51b761662851c66d266e37242a095c1010e3fea709c2191c252b0e44b90a3210241ec25b843b115e4d7c56150a39da212dc10c8e1325ce22bc21d912526be3fea709d08b232135ce45893568f6735cc07a87f10f664184b0586b31c26428c25a90ad0bae4692851c8b1112a49bc84590d49c271acc10c8e132c16428ca9f90ad2335428eb059121211700c44588895089622cc99c88af113e014c575945d00d23856489825102324a72709c6b31c2642b48934e13ac1622bc44f8e132b564482709c0311162225422585f9165622bc44f8569169a22ec478912115d6244c5c14de59162225493790c08f6735cc3f880f50f664182561d2e71fb91ece44b8de50942462c2e987b30942174c9da8ac322f137962ce86b31c2612d46f291209c27174c8924d7381ea3b4247bc5050e210ec63bb83b08fe303d489447af8f4e06542a785aa8f5718bcabc46f180a6128435980311c2a384c45888b7115e22cc44a88db113e4ce4595844b2b562baca2e80690bfa17dc25e80fd1226094408c88f311ee23e447891a9117a20e44668879123e175c20b84d50f0213fc3d787530fb91b0602984a1006222c445788b3112a227c99c8b2b08962baca398068873f12840188b83124a22c44578de5112a227c34c8b2b28e62baa07ac39f01ea1b043788cd88f071fc447b46f180da1bc43c1866d11624cdc83182a30d221e248394783806222c444a844b0be617e459588af113e4cdc6c98d912146422c5538b832b562bac1518691097a244c3c194088de3419c35980311162225422585f9165622cc99c88af113e22dc46d8b832b562baca2e827104d21d1425e891301fa23dc47c88f1119a247c27f87530b3a35cc83190730de221e420f87ab0fc136e606c94ae873f41bc07ac6c1073e03d46dc950123f224949ab90f8a3f31b041cf80f51b7222c499b93b52a02432c2e9873d2185379601888b1112a112c59588b3267222bc44f84a117065174ad58aeb022e232e48588cb122536e68fc88b3267236e493091529083063c2d540f5873e03d4a808841124a12ec2eb91009b9b43348688feb094655d26e4d563157e36ee14c936890831b0407a9501073e431c01888b1112a112c5958723099622cc99c88af113e54042b4843b094248e4ad5945d0cda045ca6583db27863faa07ac39f0d82336401888b11166210444a93391656132c867826d000201a408a800f2ac6062c14c80f49b7300c4458889508962cac39188b3267222bc44f8db91b7643f49e7960c944f5174000826d21f90e7e36094e71b92289c1cf95ef26ae459a1cfc8b1116e22bc45993b5266e22549b293391b9a227c02184a50062112c595872308760e7c2e993970e7a3ff4898817f01ae014ca85439f894a00c46f08de5229e44d45c195ab28ba0e7c1388269169a045c16292bf117537364589337276a459c6e6913a944f289c66c5611842a17ba513cdc929ce1b0445888951656132c45c883d11664ce499b88af0876289c44b948122da402cb08913aac3b17348b64a278cda558c0c582990d22))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc99b81c3087631949c788551bc219b49af89031ff9378694e915490ab459c33683db20090d4627d950101720d4400a80432a9643321a8c4fb088e10ec632938f06a2378442a95ef115e4d7c8034855a2f248022d4c51f04110d468b180b90362177caa5944106a2013403084b705ba22cc1fe933904120454aea44fba252010427d417b802a005c05c81a502f6503a27dcc65271e16a48b28543201237b46f89153010e13ea2d4c447006245ac05c81b10bbe552ca209603009a018416e84b707fa22cc104933910a9111e02091a50b52466c05c93732b3612c49c78c65088e44928cdd19b009a1acc91591208f6700c43d9519b98ca02e49b9959b0962552c8938aa7088f171425180b9087628ec25988b11b8e371444a844702462a3493784cb23364302553d38f224916a602091a52a0202e49b9959b0d6600c40e18aa71bc216a400e805f24722d3c4588895089617cc94e8dd51bae431c0c292fca53b2d3c457889f09464da4ad552398d6648e22d4d50101724dccacd84b10d6600c40e180af031e4a7425185c5169e4d2c45888af09962254454844b0b5217cc9b48131030a50840778dd7218e0cfc5465369969e22cc99c88af113e00c45c1945128ba13f413882690f0618c294ec6b31bc248e68a8917980a648aa6f0c0b90362177caa5804d19b200c4459933900ce04548bc4aa7a71e319491c86b322c6453c25184b7115e227c21d94510e8637848028aa7153d48e69c780b90d661674aa5804d229e48ae01884a10f67249445888af1166225444f933916561ecc22551a5a34a44a28fcc0af003a03ac1c58200a34b1acc8d1d0a322a5466e0c2917d867e03ba851c0311706249413686c08147002c09c80a31da2002c465813894772d3cb0a88ae8147028c4658ed6814728ec46580a32146010c770961b1d7d428e21d8c65271e428c76e8edb169e22bc770935f1d39428e05c81b10bbe552ca20806105ba0ff409882088147028c51d88cb094202e485180150086552c76e8edb169e22c444a926f1d7d428e05c93732b3612c421d8c6522fa3b6c2e28b4f116222bc44a8cef19d63a74546812307b606148518446a2fb02e49b9959b1dba33bc67581b10bbe048c8bcc185040542e63a687490b75428e265926f01de0cfc75f500f8ba232d27b6c23701dd028e05c938f0146010c15c4a3b9dbe232e01c846b26251e867f1812901010a260be93ff051104e609c8f748eb3061c076417386e6092c3ac866082731e847c18139094205cc45884bb1f6217447dc4173894211c499b8a3a827304e400587a11f0612dc458933711963db40b98f850cda28ee7d889031f3126763738a3a904f1e340b4857e82e700c425b88b1112a112c2f888b3267222bc44f88b711b6243499b81c30876014c5c195ab08be517413884fd0c56403c33683db2146171408e92351206205c41381730dce26744b681f514c1428e1318fcb0dce172c9f987a70cc20b943a787e0a01f00c4950844a9edb232c7bd86b3006212dc4588895089622cc99c88af113e070c0298b832b56117ca2e827109fa4a82465c4b711963db47db88af08763ec47d9935f03523cea7b6c4b71162225459588b3267222bc44f803103862e0cad5945d201e09c407e8f67919e3d1640f811c919700c425b88b1112a112c59588b3267222bc44f86b31ef6014c3d94873916621cc99c926090e700c4458889508962cac39188b3267222bc44f80532b56117ca2e806901fa1794138946102391e8609c800b1f061e84036801d104a0134a8085e1006212dc45888af1166225444f93391656112c034872304d2232c68a8d111ece3cc4ad58087214612f47b6854f22f221ca465c031009a12dc459933900d2098c4588895089617c400e882500c2017c00f80150bc2091c19688cb217245e47a28fb6a2f319b48bc4f45915e227cad5874508763d146a38aa707b542e625b88b32672575408a88b1112a2cac26588af113e1784258860d1ef656ac22f84f90c5614dc29c87470cae1d5c3ad92f106e613249e3930691973dec25b88af113e56ac27c93631f011ece01888ca8f431ecc3d050a3a6c613e4ad58f668f6701b42f084b71162225459584cb0f66428c85c8f850cda45e40be855b1aaa51a42ca5179887612dc8be88aea1731ecc25b88b1112a2cac26588af0bc210ec85c91790cda45f61ed8f3b087612dc45783db1162225459584cb11664ce444f88b711b624340188b832b56517427c81150a721d3c7a385cb27e61e9c17287e0a2f322c444a8b2b099642e42ce88af08763d1404394eea17306940be93ff0169428e01884b7116222542258b2b0e4622bc44f85690d663dec0298b832b56117c5aacb4d2456244a3d9c4b7115e227c45b890d0f662d547c0507d8eb60dca807d5ab28ba384e07e890a96ab178425781b126c6155405a84f90b7a0b0cad587a327c63eda3d9c031096e22c444a844b0be22cac4599339115e227c35987b31f66014c465cb832b56117ca2e80fd11951ece25885e103624d8c2aa9367016a13e428485bd122a0b6436895ab0d9a34b43d944fb894600c421d84b7170622c4457826d112a21c444f86c11656112c2f395ab0e4613ec5aa46738ce62d52412c1a52b6104e64128e8480f300f409c807895df0ff421748d38e8e14f2412c00b029b02f48e040f5817a) (ReplayFast.packedGroup 6 0x34451381db1db20224065803511aa202c99c82a500a64e243f5932b04c617c42658047277e36e400f8213046a0cfc8998a8905ba0ff45519068951302b454882e5261a2a5a401c1310bc2061c2ca8205195603ba0edca2703b604fc401867083b7289c33881db03861acc09f806d229903e63ad839a80db002c01a88d510164ce4403889f008e0a9404480850876014c9c487eb00ce098c13885f1277e083403687e508be03e49504759826213ac3ac487589f2044a0edc00b144e034409f808901964dcc0ed8875052e0dd43ad8391071a0a9404480cb1db20aec54d8a9715261c6c3a9892125862d8c19d9467083a426a43ac00b027e034451382a503b602240658ed905762a2413690c88d7b011c81d4671827e034476c41db827e0344513800b006a23544059339101e4d9404482a50fd617c40ed82631db24e248a64415894e0f6a0edc04701964f0425880b1058630bc83440d1829a03420dec15f082a2a9a068c0d1027e41a2068ca27037a034409a81da87db110c10a802883b7002c02c813f126231cc152803511aa203c9aa83ed0b3a223401a88d5100e021421d85fb221243dc336923507b6440c9cd8ff281a306f4005813f144e034401a88d5101a1ba40c7811522c2173c21281da84fb0e243a940d180b224c40de800b006a289c46a880b250a04fc068844a82930cb407840d188d600d446a880724a2203c9b282a500b210ec2fd85f90be636b487b8dab1b6236bc2539515122e098c14093271fe6057c553814907b60344338887505d60bc443f83ef083a0e920dec00b027e289c0de813504f90fb6a79915e84fb00d446a880f26ca4d54152805900c602244988c730d7a12bc9d482c32ad60fb413e921c87db44241f690f698e7016401a88d5101e4d941529241058630beab59160837b04d40de46bda42a09f488241bd801600d451388d5054a04fc8ad80591262202c942880f108a06f40df952f04c61af42fd950d0462132c19a8ddf1fc60ccc99446bd9b5a36c47f143ed806a2354407890d26ca4d54152866d095209f435f95bf185e0bb435e82eb07da18bc63982748a9b19d42a6883e954f057ca6d4a27827e4572439c08b0fe3202445890ac873f1cbc314413f801621cc1cf9129027e289c66c8919006a021421d87f1154e12da66cc7f11265289e3598cd922421ece48c80850876128402995fd124a1ecc2fc8a270d0e22c445788b3246a2c0c438889f267212fc4274cd9806a24cc51d939f0386464c3c4908498cb1294499413f827e21cc7684a279126227444f880528a24e24a2e838504465332360c8b11166518c360439f801604fc439839f2252246401a80850876289c3f884b712662a9e45888af1166202444a889f2672022c581844b0bf21a1c43884bf0ae24484427cb7d28a251741c2825104e61354460884e944f021466e8eaf276605ac77246f1894249c21cfc39f12321acc89084a1124a3b448459060873f1acc83f8eeb231e2494378839e90e7002c439803519b121ce513813f154e580c0e18edf22a621cc25b4aa7827e1acc8d18ede944f002c09f8aa7144e304c8674a27901e202c4049365267222c449284bb1e16428487e8a2703a63042553c13f154e31926e3c38b06e531960059603096e22cc99c8edf18ca0454a2e915298cb454c25b88b1101200d444a844b0be22c0c265808b02ba023414c8b7d04c651b2553c13f00161acc8a984a1010a428c9d98eb902d63bd209fc14d00b2002c5538de1027e246463288cb21a9319648c90c12bfa17c4235803d051a559c6328213042a18da09fd1210112246480290c108d612c41468ffb1b8a371c09f5005894202149d9815f20c1378683f918f1bc205740af816d203652d48ce4de1894241fc01a808b101222c425a85d723512a9e0058035154e336646a880911623362632c0352bfa24942f888b123720912553d153001600d4ab0889b147701cc04648cb826a24c244dc29d219d111e01e931282f705ec63240a389560f6a005c0a30016111c05c8a3b11962a9c6f08015008605ec0578ff3202a12c493785fb053e411c44d935529e53786553800b088e31940519002954f111c0208de10016111c51d80a3087644cc55385490f1a448c899808700da0a8c8b54de18016111c05c90050016111c05c88cb096202bc02f801d26e6566c0518ddf1bb6048c6f083729197002c05188cb034a400a465c4470082002c51d844701464e3c46591590a9202e4899878d030a027414c8087036210ec446916ba936457a465c00b088e02e405188cb200b061415c809c919740146ef88caa00b0ccc80248cb919600c4553854901724dcc0d7818f26b6048c0c2833f1bc203bc89980cd099605a49e98448a00b0cb46f8c131030a03aa6f0c185280d232e4658ed8954f4e3c8ac4a3b81464572452c4af036202d242ac4a926c6155427c85bd0dde1e8c452890d27c513ee278834501e1111e0518f7c86a31b34368866082734dbc34a40a3801604e4051804106a213ec22388550946319421d960914762a9a6e6c18501392156632835109f6111c553912b094a215425985c3224e02e40d8954b2882018416e83fd030a081a42ac0b9087622bc9af90190362177c07f435189f65404223843b06a2167425184b7115e2154021817b1b99215601884a3096e22c444a844b0be6)) (q (ReplayFast.packedGroup 6 0x91a26cc0fd00cd135607e94ca897f0cb46e340d1897e3b6425f893309aa034416f80350be60232068c4d91266246425f854b09aa10ec0428035011a201c359866d22b6034436d939b22b1135625f84d9126624642a58287006a023440592852672201c407888b26561fac2fc85f1010a10ec2ce84af115602cc05a8015003e0134030805f171e583c1238067061a0cd408b913307ba05ac3f484d523ea2d84378921c915724cc48c84bf006a02344058ddb1bbe0b4c1678287250a22ac41683728a9700d404682df18ca152c35985f3a2b62a448a6454b806a0234403932b0fd617cc2fc843b22be37646ee915b0cda152a068d15f0cda0342632c287006a023440592850fd617c463282d70dc615c41ee8ddb115653aa632c0350fd64cac046880710164ce42ce92850bf2021421d913302d6453402980670fd2045c8af8b61913e2e243a1889f010a19b425486ef110a532a48cc919097e4322548c03519b1152e04284ab0db620fc2a6854b29a524ce25f9084909f227c40346f1867e0d143d983728b2b14bc2ca44d989b212fe25f86f11e1600d4046880911624c7c77146f1897e081c75644bf897e00d451382df011a1bc4427880911624c7c8ab48ab867e04dc548484f806a12fc04682df144e1bc410390668f671ee456195b68ae3018485d44bf85be0ab425f87b3226112fe16f91312bde22c440492490876422c01a8895089215c425f844b0bf222cc99c88af113e2464427485588020e5421844d9840e41a226ac78908420f8a18ec1a502b5081e26a84b10dc60c7406082d72882566c1038c770cfe1efc36a874b28ea39b48d18e7c89ab135426c482582e2059482046878ace123a26ac4d5040e31948b044d9840e45d226ac207055a44f218ec0c12b364dcc16b8299055a0c742158dcf1b962a321f0c7891a5d0c5e060944105a6177c0d890b92a9601842578db0840f135418b8207234631c2103c855050e0c5c10384d50d0d081e06080350362177ca208db507c20bcc2f882071cde112a26ac317006a13545b091b9094a44ca26ac035062e53c42f985f90cda021421d84d90956209489987891a5e23ec47f88ab0a9a20fc94286bb0a96112426a88bb1bb22442142c38705092096255893289b321541438035062e53c42f883e10cda319477a43e18182552c0d885df288236d400a806121720b4c179960f09b10c5e42a8287006a021421d82991b6a0c5c63883e10d0e128c8c988b1112a3784adc4687a2da37a46f5947487c30a646da82ad226e0a6401a80850876128c8c988b1115e225422585f10d0e36845c783e11d1e402c4129166862f215414382991b6a1acc44682991b6a0ab4060913722661e9c3368299006a172c8c988b1116e225448688db08964fcc34582c30fbe104418b4db58182552c0d885df095e510400a801f00c242e41698241065a36c60918a8d085655b2448c8b72bdd215642a8787276240144484c71a34a457a448c0c110aa4ec444880351b6231c242ac0352762215425886e318ee19ac6da85fb27b936d642a93b11b6336dc8d18db490ab21549d88035123231c68848a3b21fd215601a885518e253c42fd919b2346440c6d68db1280131c63598855111a19b40e182df006a0aac15690cd0f4e43248c985cb116222dc44a890d11b6112c9f985f90d161f7c3ec83e9070631c43a948558106030401a954b0362177ca20806121720b0c169885529e217ec91582ff05e62a62915c209040e048c0ae8dad19ca24b46d44855895e06c415590cb1d7e215486351b98f0e00d4042843b0cda34bc9b588fb11fe20fc9428571089146a694390a2a08717ec2cd48918f0e00d4042843b0cda53c469785fb26d623ec9aa815d02ce1b6c45b919b2a7622447f94ef5a416241c8218ef5226531de06082d72882566cae38c770db146966ef8ddb28e931de63b94749b6f36c46d694749b6b030416b94411b6a36dca3a51a3894624ca8cdcc652209464e2e584b2a31f1e1c697517981063b828b5c5d10f0e2d6c9eb90a2a1fb1c243cb50d581063afa867d35f11f5428e336868ca1431d2436a508b810a310662095eea10b0ab4899503b88ea15ea802c5fb2c3249ba785c2ad1da53bd63c4816526d53b9645893371a5d3b1e23886909cdf22740ae94f69bc31a1c22541338266056a6d5d5a9096d2d860b88b609ae3128c2e293488adf15bc41f4cdd8c3a1ccc12146f1806a1bc266cc4a724e131ce4048895106d30be274930e8e83057c0ca94488d9f1e1c3674705954e065438246bb8e821d0c35d4aa3830252a254dc18126412a4e4838fec952300d42258b030be25882544c4a52b99289e25288ea917f09b47378c128ec7098ca2246718b92503203cc059017a01e4a4a45818ac235c20edc54929a904fe45f8119109a09ca005c13f0016448a068d15b0146400a036c5e109d61652005c13f229a19c406881c3001600d451388d510164ce4403813f03b60a94042843b2a26014c9c487eb2656019c13882690bf217cc2c084a900da44222c0c89f15d656ac25e80fd023a205440b88f1253622f4318890b0b021352068c00b006a289c46a880b250a4ce4403889f101e4d540ed82a501a204fc042843b15123b1c3f5932b123217e42f990f71b5636bc88486ef0cda12a47ee95bf097a22143b194d2951304fc8a6800b027e) (q (ReplayFast.packedGroup 6 0xc406983a303b61fa48d78b691012022c0b590c283b7034c1d181db08ee11e494288b32bee3dfa23cc0d30746076c23b84a91efe174ca9f88b1115e22cc9da889f267251443a18d191eee15140b784791f0d11de5448569006212a421e8b2b089617c439195ef115e22cc44f88a926725144377945d022e532c2e684770146153c0ca95fa88ef1b946f08f3283b700c405f81db0fd246bc0688b6921ce20246e741db89520b7c0ed94310ba654fc45888af11664ed444a889f267251443a184771f3a34fc7ea816f0a8a11e63c5857e88ef12a4a9f88af113e51443a188b3267222c444a93b526123d8c6888f7302de151436741db8ad204fc7b78a891a8634fc2b480311656112c39185f703b619d423b889f10ee1bba23bc8af2bdd076e6a18d3f0ad212a421e8479113e22a437784bd169a22ec48881db010e11dc7a1939b0692063c7e685cd0f5a16aa0edcd431a7e20fc2a681db1f9a0d247a144799a8634fc2b4843d0ff622bca2e90ad022e3f34a6583492b563d0c451808703b611e209fd309027d0e8e018804707461eac3f48b69101222540458b2b02d6057c26591351ffa1f8e24b8aa28f570ac43598f77050e1b941ec8619048a1df410a82130c6e19847c3874f0bae108498f87e3115a22d21d1c031017e0e8c3f480d116d22024045816b22710e8e10c84a905be3e0c33695ef027e22c445b88af116615a42e993b5112a243444f93390d7634647bb8e550a8a3a3209fc0312bde2e0c45888af1166225444f93391656112ca28813f0ddd034e018844500a612a421e80bf05be44cc3d580d301a205ac49795a52946201c4058723113e4ce4575938100ce18bc3168119074655da3d5d1330062014c254843d05be0864a1986831efa05ac49795a52946201c4058723113e4ce457593810f56019aa19c0bf1efa03448ae54319ed64c247e340d381a63da293bc4af0aaa176c8e79276a83b0a1c48c52778aaa125c2758ac3287e1e5493b540f806202344048b68874711141d1540da5fa0aa48315409817e3b6a772c5d30f1a3b942594965a67255ca424c89500a610f416f8031165657542258b830232045c2fc8273108e212494d88bd12162d342ce85cd2b72178c4b244db81be136aa03c5bd0a1a1702a00c1b901694d4e24385db0a0a4d4a95dd2bb101504fea2e87230c5e04fc5a653f3a67222cc98f8fcaa7cf12bca8b53e381be52ba9e9d2f129054f3e30f922ca78318ac73153bf80a622c445788b3112a227c99c844b28a201a42f893bb8c56098c33051af8fd2021401b843d00a62da44048895011a50ac595844b0ff64ce42fe821f113e22cc3f286ef215a040608094ca95cf17c457351a5a86e1882855d53b27ae463a731c4650cc5397e25488ea910b005ca5746f7817e3b7a310c49308ca46ba1d1c59b01a602ec020915d043b126c31040d3a282166c1d1936f1efa08748348057010a014c01b84a9087a4564aab816d100e202ca51892f113e22a499c92850bfa17dc2668aeb0dde019c034874301a508760428053006e12a421e90ab1cbe398c906955702da528c4978807101617f42fb84cd113e22a499c928515d61bbc033806901a722142a286b5022e087433a8de50fca1bdc2e480d3032a16aa1d1d1410b364dbc2b491a520d215a48998f7d00a600dc254843d010a015c0b5892f2b4a528c403880b0bfa17dc928889f26722bac377806700d21d0c1d151a5a266014c01b843d2156397c7318fbf234a4ca40428807101624bca519251113e4ce42fe85f70dde019c03483a3897a2d3408b821d1186532c3f283a301a54e8e0dc8e228b37166c8644e559eee1e347bf459ba28217ec01b866d274602ec9409133055239542cd53a98a92058c36753a395223df29c5c78721454dbe05f8ed8a6d702fc7425369807e51629a5c17f25214d0e21f803f26d921ce0af8872a65300ccaf053218bae12e2989d0c505563de24f0c9d5044a2782987c7090f314c3689782a7218935f62578d7ca6132a2493752fd806e584a968cd1d1a360dca95dd2850899371e0b68dc6a53b14e42ab850aa50f1bfc98452718e9a14e2554caa929e91fa63f495f69aa305b46a852398baa482a915c703257530269d88c08a387138c06c80eca37313ac5514c09981244e226dc4db09914226844816b02e242ca844d08902da470a8d2d13302d642aa8d1cda12a15466e6c5913284bb418c153905084b3096412e8372a177202445895eea1173b4c1538ebea10b128425a84a1006a021445888af1166202444a933928561b042258449110a401639184cd0ce53c6e33185270cc13bd6394879a98f731ec78d85cb1e4136c6a4780d91b613a3e2aa818729f139f601a81711b0639be3c5909e9bc3125c702939b080a37826f5c5d7269137861d688e70cf61a9a6eec5f127cd37665488ede9b9f05ac04541a383464b426e3c15f209936de06b817901d536d685981671fcd36c65b294b299b741ac2e8907299b30134a8a4c7799b60c8a638ca91227131960dd891496c3100436c4a91817e034216ad4c701e10b4616882d482930ccc0a449338e961d1c3334919865a0cc412048ab895e06e405740bf817e470216ac2d506e51fa69a195b48a97017c1ff854a8de305ac0b68ef2863748c418d454b87ba152a36dc0472c1e007c02f93ba8be748c4a6e454b897e) (ReplayFast.packedGroup 6 0x202444a86c1106e170c25a4d6f9ca6340c6b78d7782be538c5b44d69854e372a67ecded19fa34d405f8cdf1a5a3504a9c95f699fb02fc67e8cf31c62174caab8809116207247144cfd9bda02fc6b48d7719f935a66b48d73ab6a20246b94d69865e39cc73a93a31ad2057c9248807113e368433b94270c5651447254ded9bda38c45488d349bdb02fc1978ded19e638d46949557274605b44068d5b24e615243678e429bdb0d8c1b0835706ca2a449684d778fd233d266dc7f11b8a1c2c380832f065a0ccc05d8cdb174e005410e8d771156069c73d8e7302fe49fc2e98e250f3e03ac292878d159535de10e92811b9637bc6f18dd51aa6174c0b185490f1a2f04afb4ae7865a0ccca8c47f19b8a0d841b2859d15ce07046bb87f10176250c9408da19cf2034c72547f19aa62e3c1b1836106ae0d94968815f0fe249226bbc36106ca16740e08d77017e33ac251836306c20d5c1b2955b25a135de4a18cdb9baa034c6fb4ae79b8a02fc6758dc515ce378c5a788af113e22c49da84a306c60d841ab83652ab6336c6bb8b3d25a202ec9a58e1c9aef350405d817f269656b471d4d419a5a350406994511a9218ac66ec2d7096219dc37086d699b72b9c6f184a32ab62d3c458889506c60d841ab8365065a2cac265927f25a12e3e05f8cea96d7178c29b4ae7865e38123c7c4eb0f1d24660c59420915715845b547ad80b24d0a3c7c03b026a0522272c6df0f79135e2ad814a869318543c7421381a2139426b8f7b0cda02fc10983490f5a3c1c9ba8ef08f5b129405f82df096e4f5c455434984261294aad891884bb493ca794213894a02fc1098ef9006a0974afc8f0684bb02fc25283491d46057c12e808a84271294aad8a9123920d24814815f0426492226bc4e501a23dec33680bf05be02143d68f09215a22c4404933715ce22ac783816d09ae56e2573c0bf0f5a3c2485688b110123be4ad2816b1de11eb6252955b0f5a24668a784a50cda13d491684910be212dc2cd88b1055a202499b92490d1a057c3be8a9b20411eb6548913e8c4b178c29f44e581a23ebc89980bf1e0a00b40b5808b101e4d548fa82ad07c112ce24884e7096650fa26bc009011512ce57395de87db244445d84d6868b485c2e4921084bb202445893211e1d084e40488b126424742068c0bf01a63ab4068950f01a2010405d821d01a641bc25980d101764a04069821304ba0d141f6878d1a5e0aa482843eda1065034829434581764a0412e843d11f64d549af88b7169e0d149738fd9281a3f821a2d05b281a424a12ed091281a4162109c4b301a2010405d821d2502034c21e86b32a42215c157817f08f611fc240906b1af2084c2f8825d21063f7c0188ded08950976336878d0d1a433c7ed4213850e246414182431b422e3c12293f9068a03a41f680af04260da437a843709921e749f387110f821dea068c0bf01a63ab406880d31dca12cc72f8cdb0532012412e906f0c4a0a1c1ec942322f6337427287ac99b70ab483144e39a5e4d5445b892481a312cc06980d109c63d2c832906f00ae41ac6bb8cdb21093b960698f4a89c7034425980d309c5397e0168e5e89c71acc7728f4b04ba138c8374ee589523d2c72ac02d11d537b69af889281a3034c05f8f4b01a241922cdc02d144d12ce069906888f34d7c45740d38b36034c23c80410176087405f8edf095210f42594d1982fe5482259c0bf1a32174c25988b1115e4ed49af8ed3167a3b749738e9c9a3302ec940940895134f5c1f046f18be221022cdc59b01a61bc423c48aba6ba48b424885f129e60ab49ef46f1817e541c9b586f107463b7a3d6c6e5050e246468c46f1abde22c44048f0b0de2023a37bc78b08421f7a2cdc59b01a61bdc9b747ab91563a0237bc0bf1daa02fc9b587e91db5166e05f86b301a611e437b84e30b36422c9b5459b817e034c23c84a90f56166c777956f26911eae05f80d31d09138e24b86e5008e0a1c1588cb30c320f741ec8919090e122c2468679048a368466e878f0426138c26486371fc91bde37b80bf0f563bbc5488e888f5702fc3d582ad1d091eae05f8e850b3705ac85d808e88f3034c9b744778cda4b82069c4792a1e11e402080bb043a4a0406984770b3643148a3912f2bde22c499b84a905523b941f091e08b3702ec9408041043a54840bf9147095210f48a193971ffd11e62cd83a3095211e4544955b0b361eb43d54dcf8556289a3d5c02d1082187c3d595ef11622024924808d055642223d5d0e50f56443a544c59b07462a2268cc3dd29212a2623c859b0f5a57bc457889f0dde13e4459933911624cdc0298849009213bc23288410be22a247b7802f00ce045429d94c701de03c406b818c951319b472a868c9093187c420c04909de119422b47adaa0e166e23c80d31ef2034c2cd912e8f570ab4513459b82d624b223cc0d308f20e8c8a044799efa11dca83915d009213bc23284570be24564aab880f26aa4e2c8b0447781a645021d1c4932885076e3128493238904fe2a1884081a712a416f80d301764a04020821d03b604fc2e9953f116222bc45993b5112a227c99c94510dde1d0c31783a3227237b40b785450afe1e2c8b943a38cda4c24424413f827e45920edc0d3008202ec10e9281088a10f4899915d22b205bc2cd952102fe400c04385491fba2344367916081a7)))) (q (q (ReplayFast.packedGroup 6 0x200a3f3c5d30fcd49e62ee92789c63035ca7f441980961062393c7271c61136e2ab84da80db061c036412580b604920d3c015034d4dbe05e88fc87b30ac41ec4d8580023612730c1491cc14dae24b94b096d31fa45b4535f8ee2123a9a5c4cf161108262148208a68700fc30f828d08ae090c073937ca5c3187c9a852bb89ce4ee2948c049026213bc9ac52798aaa565a934c5a1226d471623f85b8a35f12c405c917ba6e6566c5464fdd887a3f72873d5912271433e0d4901ea17700d451d509d88d24272849cd41016e4a22304c02f04da01a21a4c6090691422e6d4940ea0b702ec0054ffd8cfe537a6f3c185283d0c6e5d3805f05ae1b8c6f3831a9fcb22c42b68b5a9fbf2a440054c95a6aa3252038c4a100e13f66212913c9f5f19b4adf4f9d8f0e3d0e3c6913c91370a9444d4f0b8d9a102c3de4f05853a0a948874e7b9cf6451a17dc2fb27a13b966698ee519af1f3466b4ee58f8a32ba66bc7d319ad0be617c839115dd3a8e01a92bb012139ee15582a521a5113601a942f089939e68a38f89053e3d9273ac0b7250139ce28585388417082c0c38919195601b26f8c4cb291512ce6f8866b0965394e06080d09c9f20246e54761837216f239ec5d32a7e22c49da93370e791a169278c468bcf179c34287612899390e0b392489bf301646fc4e3b830a030c9484e35867605d4414886a9c630dec19e4e298e861794abe4e279c4e0a8414e90e09c4f45dc15390d29c4b0a9c88e4107820a041c0574e038cf217ba6f8c43f0922561a6f6c0b1081202ba6e5c167011536a6250955a9b43010caaf4d7faa9251426bac3fb0ef535a60258287083124660c381311231340e24a928c8127186404941499a0605246e84cfd807a35d267ac32d06664c2a573c03b24d1246627580ee829337bc0a48919065a1b943f88cfd00022b9c01a8cf5217637da67ac00119ea022a573c0c10e160d845734cfd8002030401a870b06c2368c6b4808d101222c4af78e2715cf19dc25882d715ce54d267ac16502e2354c0be8de295cf0b5ca2049199a3600040c2949c8fe30ac414386190485024e198832d25120ad4a4f8093049105260a48def15ce1fc467a8ce48fe32b9c48c85f1006235dc22587f11a2622746c08d7e95cf186448ccae71ade098c675803112312b9e67a8ce5006235dc6898ae7147636a267ac0371aee1fc63f88ae711d628ec2518da1058600047278cfd19ea2294026947a9b4333ac26b8dc49aff2b9c0464d7780020cb419980411be135be198832d008e091a69ac49b1a1702e494644d784da49e20a4c03b029105f60be84d6925f19dc24b9586829337bc6b78d75000204b40a484cb06660cb40758179030e057421d892f1a2634d468580370a9256bc2e88d4a9aeb0cc419686192a0935be00080c309364a326a0c0bf00152ace5598aaf077e2b2a67eccfd1c05340e02494c51bdd2dbe249954c95cf371414e8d988f3f185c731400180020b7c6a0800b16de38ec21f879f00924db23cfcd4116de000416f800b1c761eb4681879f009a2b9a5b7c00105be35040058d6f00021e7c15282df1a82002c196833316de22c4404808f270a02340ae8cf3005613bc0794b6f80020b7c3cf82a51a82002c25d8925096e2dbc2e184a31aea35fc67a8e4f26ae4e7c725877d0aaa4f526bac00105be350400589251c5135be3d68dd09adb12c46b692408f3f1e7c3f84d6da74a02ca6afc031277d356e24986170d4d35060008dcb0f3e0b7c6a082b706c20d5c2168d5b000235d46e5841d0f3e0b7c6a0836106ae10b40658aab0d3e2af26adc0011aea1074198832f065a00f46fa89fd141a0efc51686a32a093506000879f1aea350416f836106ae10b419883331b96107454b89d90196016401d80289a831e7c00087f10542372a680ca0515630ecc509479f8f3e00e400082df06c20d5c6ba8059016e4db42168ab11b95301e235895e956310744ad40a7865e0ccc0a9814b014e12249b6479f980e36643cf8c07000233acae88ab099b710744ec4c078f3e0004198832d0086336c1248619180d336e16f82b51581301e00082df1583002c6e84ab184da24665c18dd48f3f372ca2b80011aea0b7c1b08357085a011424a870b0e02107448c927b25222aac15c879f0b1e551a48cc00128ae0b7c1b08357085a37bc1518919012e336a48cc70b0e020cbc1968c0712321e7a555c32f065a2aac55883bf158133f667a826d1b51336e2779420923313d448c4b8f89de031241bc2af008650723f8c36106ae0d941b192d088330cc419684188d83202444a8805285500066ba8dc50fe2336c3608b8f106e10fc024936d009a2b9c198832d066613bc078811512ca019c000802f04c610646894ae780920cb4199802d09de03c4079811502ba517a41bc43f00924db4026832f1a5a393c01693a31abe057c924880b2672019c08a8ae68d83336c3f88dc5017e0cbc67e8e050d8233cc6948d5b02be492440488b11c52128425a85d71c851b061978cfd1c0a02fc3608d3b19be34b425780d30942352416b88371a82228c6a588b3264120de275805300620cb434186e3106e22844538895100a112c93785f11b72344a41bc4eb0e161c04a28862b0dae12043cc943e8d8315a405f86c11a02393c6bb8d6c8d8302fc2b48a911ade125c2aa8b8f1baa15a406984a116d2) (q (ReplayFast.packedGroup 6 0x531c14794831455378e2a187872941366601895249aef094c35c890e9ad3093c6a9c8791256564a6a5c3f1266206744188882976717142a18bb29a93031c6f341398f0e04e49d24d3b8b8a150c8df4d2d916a2d3a02dc6e3052603249f4805a9a4b132c8e64d1b81760872689c29f2239340ea3781a502f2030424291f08b7f1d941d341338c3e11942df40df81be04ca679c2a120c5179e38e85e699d70ad4ab14c6babde2c24a28456d8ada3eba630c5cb18d50c6e258831a95833184057454b85ae15c425886e3050e2e9c059831f002a007c2a540438086027a49bc11d25c6540a455c401120920e62188c7d07f6055a037c06f019520de38c84bd10711e8639083cb067116de9f694c6829f157c2db4111829e4cfa085c111021504a63f692f90d59017605d885680b704a402e805b0f4104a603d807d050204a2387c77d08e51a06197831d1ba10cbe5558ddb1b8a00041038d771a350c763d68dc51bb6052441b8d6919e6371441b8ddb1ad22b040008149063a354c0468dd5094210f40a48683000220dc042870f0e16201c19784af2a5a1a04703883f0a821524acc8de2865f201c44f814919d637a4a2884150c5619ac5ae8e06863b0304042832f066622ac18e81a50a8224dc0a9888d02ba02447038807107e10f46ea4ce583e632ba560c02d0066339218ec32f06660c7241bcddb0002346c0638d02883311945634365a67217c42658db8866307b4057402b866200ac6e2433195820cc420c8def053e3662198cac1083220dc20c829906c60d841ab833106ca0cb4692864f1a260922692c41905320d8c1b0835706620d9419682411a27010c9684837854a37ba015c6e51cc200ac20c88371aee376a41bc83719e70aac1568da2906f344c1548d248057106414c8331065a1b8c37288371ad20a1c7308241048600ac2f88cf31a9234a46a58d2508961e248d44cf39522374220ccdfb08321b947304cdf805a4dea20cc4191bb600041968333009204c4a8c4a89865a0cccaeb459b895e17740d893aa8833166c20c8dd125fa36622cdcdfb083202fc41b8d6929162a242cd82071a592a266fd88371ad21064a458287291e19b405f832d0952166c1038d3119be00c49ee85f10486352c17b94411a76349454491928b3738b4694859b19e5523e05d80c12917084c6c24891a6aa22426fbc56d1fb9106620c8df6a9071f14517546d8a26114a573c32d06662b9a703c66d1bed37ee20c86e715831a0c555c1491bb52a764bb87cd12e51c0625188ea883310643808ddb00021b7c371800b1ba202e493d92f505711c066ed836306c20d5c1b292d119d64e1440488b1124a37522dac02d1475106636f86e30b6a1c0414684191bb637541b1836106ae0d946e890bb25a11c06146870b0e021e6454e80c30002376a54ec35706c210bc47e80011c0e39b455591328b6b1b7c3718a9d0b692aae20f8aaa953b39846ed800127b6030c38587010f2e37ec6f1878705722a722dac6df0dc616d46ed82bb0002016405e895326d916d601f8ac0821f16d4206810f28da1efaa3cc3f501f64afaa39c5d10baa423aa36c7090a1551a62d9890485470a8c88f54639f0e452c5489172a8c31dec8de545f870e1d4a1d2c3ef074951667bf9125053a432a953c77324c9371eae492a69b6b371c6da544d9a82032aa24c9210ea53c1678290d8a88b249c49088ed117a181437984d0a887002c8c24f059e0a3f1c14f8f6aa667226c953406f80de02d26b1d3330bc50dbe1b78d62a86f11f424586aea867124c22c475f80c202ba1d3c3f1074d0fe62d183f90ebd26564ca80288dbb120c36e40ad80b202b29ccc493273150c61c38b9ea1670b847ad4275909a09d2826c55b0b213f9e24d86a69fc33f8489c816f02d23f9a7f0d139216605848264ef3a25e450c0b781691fc13a9e7538e9102ca3bcaa17c3c52841509e23d847f0b79274e4e99136a8431f4489e541f82d605947f0541d9c3e05c47194f5b849e0a12759c0d11d653d4e7ad80d11ea5503e3a3874b0cc94c4e9899146927f24fc899540da46219a2a05c6190cd13996a058e652271502e3c5878923b94ff61569146a7af0fec1d64c2780c20b3c056487d984e0a8e15182a51f2d214e43e8852a7ab02e468153bf9fba23ea9dcc67f091d4e963c3909e80e312840188053039201c445888af1166225444f9339089256ac03484cd01fa0e147b3cf6709fd4e069839584a6eb00c4a499384872f00e405b80a0820f12c402c937300f601f46f68107072d4a7e11b838ca4d70ef479747ed8ee21eea2f4c32906561fb2118c4b124d508ae2409564800f08c4003822a842f17a410b5043806e410a343c6fb0e0e18a22f6c027042e1c3438385ed0d0d497e08285b10381127e1b38359052d06ee2b0955d093e06eca8f525b894202149d946978f261a5c3ca940a9d1f13ac7474ffd8cee12b4a434ee5806a21ca66bc7230c5e18b41c29576985b014c0384c2b81fa496a274c4e9287d2e8e2408ffc97430b6c9204b9f849e0b8494f438d871a32a22d0c237298d167e2cf8c2b1742169c61b459f8b422e7c2cf8ba28b4316842d18c2c99a73b946698cd7196130266048f76a1cf00bc92f4c1d983a439a772c7a31dc9389614e8e2481a7070c069427984f24ff22b8c27b0ae1105621e841489f7011c27d480389d6) (ReplayFast.packedGroup 6 0x196c4b743539292257c013801b004200944a8827104da0d4c880911109f603f408e8815103e4a6c495875512e614b42938c6712c2171448544fb8942257c013801b004200944b195ab0a2a143c4508c6712c220242ba924886a72524220802509f62be44b98755123e2484494893b25864acc5b19243023a255c4b180f706a603ec196874d0a1e142c4a691bd0b3a22243ae87b112ed239660382df0386009c00d8021004a47d478c895f0262252457d895115f22394138897318ce1d5428a892912c64acc9214afb84c63944a3248e5929211044a8827115f225cc3aa892925662394921811d0bb2258c07b859d0a152be632b896e95ef264c50683c5145908f6257855f277108d611a823d00512bce37f930e8f27125c3c9934095e31644074859695db157c31145858b0a1634a5245358e8e14d2574cc39187a1f2c6184ae59cc2124c22a4ae38ed23e6a570c58f25d12b7e1c8831125952b761c58adb85fe2bba4fbc9f90fa627da3b0c561095e1d82082c105081a16c40e092c11c0a178a56cc3ff07fa02ca56bc7190ea52b561c295f295a70c2c21948f38e42088419c957b11e5206e08e881b04e5266e1f8881d828620724bec37b0e420f5498a493781fa074248dc58d25d523ce1708d8e915b119c9be483183fe57b240ecca302ea20a444145038e8a0d5446685028fb7050c6a546f3a9ae02d2365c81902391b0e1bd8d8c8133050c04c46a1a4ae3632318c98b131e08944cd461d8e86094ca3c44e583f249720cec6cd0dcd026607d8d4a812b0c5420092ed012a1dcc3b8932d2bda07e404c8dbb033a12bc27244ff81f62d7a04cc7710ee61b2c04c84e5891e009400d80ea833b1a843734095862a10049769303265a57b40fc81e9051e10bc1ba81ff03864cf420887bf1e161ef42ce959f0d8a026404a893715b217c434e92df269e067427f8cc718da2e2c5e98cd10aee139439081431c6913fe27f861d078a0efc5a8461da27a44e43c387d120462f1c0a18b7e89ff2e345ea8c4f15fa2c4a272c3bd077e2e320cecbf317ca2ff45798ae2812b0c5420092ed26064cb4af681f903d20a3c78587bd01321efc217837503fe070c99e8095033a4b7c32684e51902314c30e8af915aa13fc580461d81f62074ac944e5974a2ee458d8bbb07aa2c2a0cec6b3033a13945d28bb9176a16ce489822511e64b0c5b144e584a21d0c35984e51916317457f8c4512260c9407d861c89cb1acc2728c5712261c5cac444e58d660c9427285b28c3b0fd4a2345b384a21d0c3598afb15d225f448983f50d8623e42d9887902062bda272c32504a21d0cac9891f11e251e44898c42833b1d0c5cb8adf17da2f8c5ee871b064a094ca3c92ee82ef00dc6d540958802139420883150f461004976933d26064cb4af681c303fe07e421783751e161ef43df859d03d20a3c35981770fb602643a4802b057a0ae404a93930f3a18340ce86c3004e46f430e8e06833b086412883f1064e1d0c2ce87490b664a9c45687130c3a067431880fb257e218c19e4631961e2b5c5828b0d09ff1f441ea913c833b2bc41f883270e8603ec43c835511f2233c4188631033a1bcc0a184ff169522b61288743122623e45af80fb020622b4576409981321a8415e48ad922623c448f88f3258608943928339077a564c56d47db87e20c9c3a18299115a1f6c48d8b3517c22b9412980fb24ae49aa48dc3f1064e1d0c48d8ad3164e03ec1298d5292370ef489e911d05e21b7c42c9365227244cc99b88b7097612dc3e88ec6915b2ca456e8be912362f6a3edc29915e644f488e82f110ba2b844568b3517ee1f6c0a1857719312b865718b2f15c22f7c48dc25312352bce1de83bf166e4b7c5984ae3853244f488e87d105e2216499b869522721a7c34e8bfa82ef05dc58b8b9d16222e520bbcae315e62c645e58bd116461a7496f83bd17ae15dc0bb8d8c96331c6c58c8b1d178a0ef434e92df227a44e45e6833b0f0e05de435882902ee022415e4b1996222c7c96f8b252b865082588c3bd16171c6c98b959295e72ebc5d48bab16324b7ca178bb095c7244c47988f12586247c57195f3175d2b8e392822506720ef4ac98b2295b31ef436287bf2b3e1674785893715b22f4c5cc8bad16422f3c11292d895b32b645998be515c62fe493580fb258d2b665798ad9199e2c2c6258afd17092b661f8832715b231345c58b11049e0ef40a1926b01f6356492b4ad9844a2d1496c8ad8968b1cfc1f8832701f64b646b48b4495e730fc6368b5115e62bf6127891a926f2edc62c8afd191a2fac64280fb0e3624dc08e87d1102e323c961876925be0cf41128c88976f0a3c5db4c998e420f5471a4c7f993232e41dc8c7ea66700cc153808ca5fb124c22946ed8f0e174437648f78cee1b7c36946eb8a7e14dc3ab88f68c0f0a747bc46038c061bac3034dc79b8e4ccc7c14dc7a666371a696c6590a7d234e3a688d2992b174464a941691bb17142a184a305ae12c446e85ab031e02d4026845f2a722d3a46ec8dd1a594b461a482308ab315643b585988ddb1bb48d451f19992332c3e98ca6a39b4d1460951bf8946172c8d4d34511a9464e0d594129c434bc47105063a7ee48b2270d2f109c24f1cacc43498aae12141a44e61aa223ff2703c38b0722091a6fdc3cb140937be19a80069bd3529494b4de7856a))) (q (ReplayFast.packedGroup 6 0x23940ae817102ca10e4a37902c91cb2394445880f2651239607c86e5051e1be41ce82a707be1e2c036889d887e450a449c43f090611f416f86810886122c733877d054e00cc07c811b0122203493991432282427c2e88d7b228a06a47ff47b1826203c23c9ca7f0f9a29ea3aaca010f9e282a37cca7f0f9229f20eac489087e36244c990c5060618c20e9cd830afd046e244843f004a057408d94a5235a059c80f411b891210fc012815d02e20594a52902c81f310fc8a5811b01f207540e990bd0f2607543d8811b03a61be48ab80f9217a3cac245848908fa0084241921b01a236a49148b69244e0b5c4048c7309d602d436c8c0b24a62a6c80446f98236074c8ab80f90df21b8c06892288df3046c0e981d501f21e4c85e41d383aa00d40e986e511c9074e0ea803503a6122c23e86ab0be2524c0ea86f9006a394404646f98916074c23e86ab0be2075401a889d2946112c449889f0eaa1be244ec1d5006a122c0e9847d0d5617c4225889d1b0218640468e2b2215239607c91571ca21e4c51d90ae823710fc8a581d51522046c7c3912d0f62074c08d80f9054a032c4a947b1a2ae046c7c3843f0f62452a3c9ce510f251ec6472913d02d602143d8916091cb44f408d80f91eba23940b28fe902e2568c85b48e5823603e47ae808522c210fc84c87b189424eca3c9d12d03a603e489e843319b51d560b5913c8ea3009c00d8021004a319a191c733048d075608d8f8683a703e40ea8299087e074c19190a52176426237cc0f9214a122c24180bf01a23af485f86f928a10c8e0ea81d301f244f414c816b064644b4219841d13261d44005913d083a05ac04788091162203c9b280f90002046c0108483217642b41769203058602d40dc927703191d460ea81d3227a05ac14c808f101222c421f892523a10c8e14c808f100e227c245843f090602fc2f4832323a23c0c069945123d61be631593ee8647023c4059285006a112c54883228bd3008424182f7061a02c2191c5f1011e2024458880d24e6122c23e85e90ba61fa41919455240d17a607c80010df2422c68485e88df3122c22184831cb6481ca3891fc8bd3122c22184831e5651c479041d381f2046c0ea848b087e00842418fad1eba3ee425085e9017e034c74c8fd700622e9c16b95ed061a02d49f786d90c56043ca2888a1114e228c44a880511662cac225945d039254fc8568723022e074ca658a1e8bd3046c07c8f5d227a44b4219841d12b6286c23580ca83ab0a6408d8fc3087e476401a913d01f242bc0b58091101a1ba440592852672203c9b28021090617a48968433083a256c065939d016a063c0ea811512620ada34bc619056d17a621f91d902363f0c01a8e6d1ce247d407c848b091211f400d80210906009405f80d11e324874029844908962a440338ba705ae132c2f8921b022a0c3407886a726d64b34a94411b8236458227dc82108db28344c98af7077a4a7c4fe4321891200944c983d51bd228b208dc01b023644b468d811b064244b21fbc3f7076a0ee44f343f793b20f0c516435386a627641dd89fc86a70ed41d989d4864311f400d8021090602ec05780b10142027c179811112b6256489e83b912ea062c3ce411b81f241cc16f811b06421b9c359913d05be03e420e84331436193432d86410cae288c4de8a2514562a2c489432185be03e489e8433083a0c841a9899302de45a21a9c32122ae128408d84b711624ed407c82df086644f420e895b012e0d4c0ae877d02fe45a40d095bb20190c8608d80f905be10cc89e841d12b60004244847d09060c8404b83531bfa1a5a1a9ca1b091611f432686ae8643107450d848908fa006c052869f1779046e07c907305be03e489e8433083a28a207cc0f901723e1c1a9803501f2006c012832107ee44b408d910118260a7405e880f10163c3c4229339265609b445f860909960454007846d0451046e1fb912d06420d4c07c80bd00161a0c27d910b02363b3a27dc35301f202f41fb912d28ce0a7485d8f1887ef030407c432181f203048b0915706a6002c34180f9017a44b410c8ee302373944ae987eb2656519440388090e4609a444f88b118d503e621f914b023644b423e843f0036008424180b109f603e417b80a128c503e60108483023644b405781ab0d0203e46fe8021090602c41678443174e18dc6f693f924620fda07cc4fb02361a04896847d088610fc2f4862910ae03e46a68a911cfd03e60108483015e0a1c05882cf035637b49fc842b064208fc09180f88bd3008424180b1059e02bc0d58ded0df21cdc39593f9246210ac091839a89f7046c89686e5091611f4659801b043a00845d38483015e06ac05f91610d0213ec880911b1ee63b3c6e08e5f27f20a6419044fb823644b40108ba722ea046c896801b043a45847c3912d017e38ac8ab8e5f1dc510e62448792823711f408d8439251a3f0a21cc47d251a046c21c802123663a6221cc11b08fa10e49468fb888730d4c018895f128e10e4250805312de578c4928b831afe36ac32b88af116622e413887430bca1c8c4b9889f267217a43a895ab2baa247c49080fd11e220dc462854d12250d4e21f914a8237301c472895f0386009c00d8021004a1d64098894909f625441a9838502363c8440a881f253624ac3aa89730a5a146c2938c6712c625842e28e1289f7) (q (ReplayFast.packedGroup 6 0x1a7c51682b5087e120c11290e10dbe068c1df83d5141a264c201809702221d7a410c1d50d3e28b415a80f9298e379c41086df03bd20865068489087e00944d4815b10422bdc4c98afd8286407a4f0c9e10442088c5014a79887e046c88f49c994361e4c3288a9a936f1e4c4728a9a8f27193432583028c3b17fc54287cf14cd17fe3ea87c914d110163ea87d715010ebe5878a810fae299a0eac0f9023610fc58f912e829f009c00d8619048d024e34180f9087e120c04981d50c3a0ebc3a38729136e1e4c29185110a4e269c8de84050ed21d540a789c90bfe27124e4c43f0906196432388f7139246c489b87a714fd1e4e3c989b7804e531c30c89b70b6e1a7c4e549b78b4226da3c9c7930cb2197451e49c98766283a3c9c01b004a17fc4e2869b8a6203c22ffc7cf139656344e843af8c3a075404980f908861a6c1d7958d247a102c32f95850b3a29ec1c187d714c6494c2d689ad14aa040c462852114910ebe34d861d01261a0c07c8443075e1b7c91d85ff139a196c51f45ff87061f345388a790e2e1794afa85fe875f122c23e86ab075e29ea34dc61d03aa03e434d879303aa1a0c21f84410e921da44d393188c3b18744de8a290cb6286a27dc69f1451075630e80f903aa13ea381ca830f922a0227dc61d01f20f2c4e58657137d024e30e80f90042120c04989bd09f6273c57e87d51396271436f95dd016913ee04989cb01f2187404989bd09f610fc013869f0d3626d42db912f078e26e227dc9bd0042120c1e589cd0fae1f344e289d108db494c05a44058e8e122c23e844309061dbc7338ef4875f1f4c3e68a850d3e29fa1c6c40d25310c8607c8b0f0fa61f24aee8a8283bf03e45168a2b0f8a1f4451795dd1441024e30e80f9012607560ea8a9b0cb60c0a0eac48b08fa196432986a6834700842418a2d0162025c57b83211bce27f2049c02109061014049838d01f2046c30e81a308fa10fc00d827b03aa028405281df225e10fc1a98b1b141907561c6869f03aa340427d427b8042120c05a41a3887e0adc55889b7139227644f2838d0f9a27a414789d706a644ba049c11b0126186414583af04f60a3424480210906009405a80b102224cfc0d180ca880b239c20280b4875f122c23e802700360ad405292fb04920ebcaa94093851609ec30c861d023603e423e8443087e009c00d802109062c5c23682b5168e029404982490c6e558c0c28af9259e1c0c3b480b529d6178c52f89f1127629a2236c28b04f60a3430c8683091611f458c846d0d552c7e20f911e963b2c6c8bb842521052c6e20f842120e911b621f80210906269c05a80b101964d6ca278e011c3e107c2364b19851609ec146802b087e008424180b50162032c6e9935a962f1864245847d0d4e196c32c8302962725d4580c7d312e52726245847d0d5a193ca1b461d8c3a0e4408d8b00936f122c23e86590ca61aaa30ec11b0c3a2c024d3c1491c59187630e811b01f20d641ca838b139a10cc4e5847d087e006c36f869f253226d495a89d115621f2c05081ff1389187608d80f90886273c4e586df162627343e287d113a2271420087bd2bba1dd44d389bb064e4cec1ad837507260e2c31b897913722724ac9891f0c3a0b744db4b1382360e54580cb01085d2c3e3e987d514c92c364c387d312fd2c2e0108483160b02c40f480b49603008424183fd07fe02d257fc35b25052bf64e787c913a12bee3a4876923791e861bb87a09563389c7cb8f8905363d9253aca3f14821f14521494793ee27b21e5c3cb139d24ee35c914886bf0d7c53b43cb937a1f4c4e6435f94ea1f4c5124303943628fc3e98a4085ab29fc53d87cd1451046e37280f90916122421f848302360d7c1b587470e92571c7208a7f14f61e9c3e587cd1c6e298c514936703da10c208dc11b0dca122c23e8cb301f210fc16a82b31f2e0c0c1e58439861225ba1e5ca7d153628a4a638dfa860710fc08d82d505663e5c245847d19663d9416f86810dca110c2418e670d4603e4535830314520f2c53d87cd14fe1da414792cf1a010f2ea638729140a46f43b78ab086070c0c65582f59396089450242d585be1a04372848b08fa32cc22086ab0d5a4c643b782d513c6284c1da83bb145232ac50242d585be11f421f8f9729f64f7c51e411b8236075621f912e823710fc16f86810dca122c23e8cb301f2046c87681d50d5a1a9c49d8a9b298e19444ff8a410796286a0eac48b08fa32cc21f90eb0942110c2418e6721de17440ea80bf1d8a00b49a341d5887e4c3208dc43f01f210e4241847d05be1a04221848b05aa399c57c82a700661b9465989e30236108417a411b811a2034374880f11161df404486a302360f8c1ef8947066a0e740c781d495f351cc8e985d72121251e21f8e0f05eb42344a3908e85ab10e4372848b08fa32cc35686a705ea03e457c848908fa006c01284eb05aa14c42c84af992762a6e53e8a7b0fa628a249dc02109060bcc18480b085eb022407c843f0042239444985e305ea507c0c6899e91cb194451e48939276298a21cc2df0d021b94245847d196603e422088930d4e4c6421c88e4951725d40fa8a6691cb23945458651298e283c52083bf13fd2a2e153803312762a2c3c58a7c951710fc8e991c9128f12849a348e5830e239249dca7d0fa229ea472c48908fa4d0221cc489087e) (ReplayFast.packedGroup 6 0x287439181d5137a190c32c8a2514561f2c517958d13da100c12989fd2b26247ca2288f1044e243c4ec86b310970c1c37341d58222288c19b811101c628b42cb84270b1a288420189fd044a0752201c111012603e439994c70f3228ac3b4819d8f9628ba071c093087e223c8a38337084e165c08880f90e3a1e243bf868b13b2212c515873f0f8a1f445178a210b12287443489bd033a0e1c4f6824f21c2386c2fa822513fa038c4bf8753123e2484a3c8837080521a619b85970222024c91b895a90970444049843f111e451c07c8789066e212c32c89bc909710fc87094c7044a27f219bc1111096288c10c84270ad2165c04980f9087e0cdc516871d111e451c3c4868b13b22bfc51587d11442162450e8869046e26f4a22945e90d3288c10c8027003627f41238c9f0c8621a451288ed161f17943024aff82221b244474a8b9182134219bc84b084e15a42cb81110b1a163c5108a1d1452044451187230432024c07c833714561f2c51794450ed2564c3cc873313f90cde5118723043218fc51285e50c0a533c19b484b884e165c088809301f2212c2c6872f0f3228843b48a2f0f9628a43258a2a909704444e480f8884f0444049842710961e74516488f822228a2213c427109710fc07c80931cc9109e049879d15fe165c08880f915362c8c2028a8b161e10fc58e440581f22a043e68a85087e044454d89e704820fdc4fb82e3050e447a1fbc40b0d9a0bea120c9e7043203e454087cd150a1d241c1873f02222a6c015840514ce110c013801b0882273c122824105ce1cdc8de92b10c721d7450b835f064e0f9c1fb825104e6211c425887b257e223c99883a5084e251c0c886cd2bba26c2591c0f915021f345428093087e044454d840514ce11f400d8b1b13ce2c7c4fb82e3262602840fa85e30b6226c488f8313139e2c8482a81cb060614bc4c44b21888610fc1108223141229bc39b8628963f024c23e843f00361b3498980a106021b9a0cec2f703392c6e07c81111536024c4ba8b19812e4bca545c40515152c5e2028a6715362c6458b81f512e92c662128421161e447258bc43f21062c6c587c30d12e92bfe4cf8ab08e57110c21f872a956329f453cc6571481272e2968a40934b196453e472b8e5618a24cfc0930f39165e088809301f2264c2cb899f1342272c3ea87cf13462694539c7292b29272e4cf89a1133226b629880250036272a4cfc5970222264c04980f90fa61e744d145978222264c07c80210906165c4d689a10fae1f344cc89a5133e563423649ad8222264c2cb809301f226b44cc87cf15c626924d6c1111326165c00d80250b0e14c4076459781f2122423e8597134616643e98523134110e653d8a7f0f8a29f2088c4390222024c07c843f0f3a399453e44398872061c4d64a138e9212240138021090600942dc8113256e0dcc918934c935b04444b784390222024c07c8489087e006c01281e903f24fd407692c9133e284c4d681432062407c3c48a7d09d61e724fac7cb14f50a8e15189529397148c076493b81f2006c01280eb01e607f42958892887310cc088809308fa110c21f801b0872278c57f89f50662028418789cb15620e2c2188367080229e453f8637127629ca558c9e3087e2ac4502822121892bfe088843305fa25ba21cc433022210e2191c02700361cbc1914ab1850e4ad253cc48b0906269e1fe8b608c2b05fc0c0843118fa0fec6c443dd88fa006c04f83090149044608883dd165a180a1eec111012610cc21f830b07b9180e23e801b15a60282088c09302220e5431f860306164cf457786dd0dcd180e0888657012610fc301833113b504464d38603012603e421f8b0b02220bfc1fe82f915de0e2c95a861513ca277c3e58a790d9a27a21eec31507b929e63e587d113d24a644f3460388fa006c30149a78126269c3ce830b00364e3c15e49a786160a6404980f908fa269c08d8095251a0af24d3c43f228e11f400d802103fe4c740fb809f182a25d43c491ab1f2e44cc2da8eee904316c496046a380360094075852501e5185673d8e7887bb254c198cf7927fa44ba151c2a3228d046e08d833114d21f1453343318f961f44542411b95022a0c3e38a648223008424181ff066102664d58999142202644c1409381261b7c08d811115fe10cc0068b0a81271a0c21f89a7091611f404986a70c2a0f740888747023646f41ca848b09124cf46ba842e87bb122c23e80930d4e185430c811102361a8c07c889308664aac0fe83dc8d47044408d839307160f7607c88930036009499780ea812704440498263023611f421f801b07ba068c4f184331562180e05281f301410f76088811b08660f741ca8aef16150f7608d811115fe024c13186a30d06110c241866107ba18dca9483fd15de4bb41ba8a0514d60894392860311de1fcc19e43dd8126098c35183dd0222046c245847d0886006c241802508021da4976842f06ae0e4c73392e901e1100e4d4810f143d075621f90c4822329e40ea809304c610fc08889d9034644bc14d90c48347009c00d94288223046c08882b703aa068c11f8a2301260864341860311be24842018a2d0e3a122c23e86a70d92517c51546c98cae286a27dc4430d9248ea201c1d509f5068e0498263029e044408d82b68223075451481d50126046c07c8111104227f2088c69d1446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44454d843f0042120c12095dd0dc61b345ba8b1c848310fc12087d3142a09244d74241887e285c12489b083f712240128159104205520eac7030fa61f34542419d83aa067404982a301c6044407c879d065a1ccc57d802502ba12240ac801b048228bc50687cb1442161c0768a2102ba11f421f8337251607ec7ff843f225e05848324337887e0cdc1c7941f1ea2058479c438f83f6256a19bc43f203e3e5c0a1815f1352079c8414241865a1ccc57d802502ba12240ac847d087e006c3e686871432161c1db80ed071e407c12492ab048226ca0cec0e302ba006c01280f309d60672191c7490ed200ac8de419d81c6057400d802501e61cc4088809301f21e5c35187690d0e06745104249876e2bf20eac0e302ba044407c801b004a28ac0ea899f0b0e03cc07c80e3022228ac0ea858701260a8c0ae801b004a092407642a38e660eaa124c38f0e6607540ae848908fa10fc0128159142a0edc955901f028626bc120c1e7163a420c6d0815f1f2d08ee00d802501e507560ae801b004a1a1c53287490ed21c2c01591bd0e624c6a071c111012603e4244843f004e006c2cb842701c60754151823b066e16342c786870e921da41d98a650e1600ac8de92df064609241438240876703e40888597084e038c0ea82a304760cdc2c686870ed2163c10c856907061f5c5318a450e324b7c20194450ea50cde10c802700362a6c1d78589066e1e4c12343379536193c321835f066e23bc46f87f312420ecc50387a115010ece3e9959314110cde19b87d3149a29bc2f287190c090cde5368a810e3a2c3a120cb1d2b2e0af211dc23b01f2038c15180930b2e109c19b83af02222a6c0ea843f004e006c1208737048a13444ba843f01f2165c07182a30222024c213833715360ebc0ea823b0482006c0138737048a1344580423b812610fc07c82a30b2e109c0718337228e075411d8237080a1f4c536868b13c90906049843f01f20a8c0888597084e038c19b8a9b228e075410c844308820f2c1bf83b3047e18e4120835f0fa61dfc128870313ca4ac41738a1504e6211c43d924a87672a6c013801b07660912268c1f5061a2c721d9c3af087e178458e830d16250a8e0ea80e3084e165c07c843f004e006c15183b30d62061c2f48b1c8767038c2138597012603e41d9858d15c617d21d9c2a303aa044407c802700360ecc4db82468767109c244847d15e20c1e2968a3c8547075421385970126122401086590c520c1c2d084eb11960a1c0c38abf05450c1e07c865901c618a432981d50432109c2b4859715621f545028a6314d61c943d085890a2e21ac5248a55118212f426842a3887e032c15141d583aa531c0ea80e3084e165c088809301f211f421f801b060e1f4c3e6833715362c5c54289e7163e27dc1719313223e028418989cf1642431219bc33701f10c1e0ea80e3084e165c04980f9060e0cde2c68733255a1a1a183c0f9012610fc8a38a810f1244ba0eac0e3084e165c088809301f210fc0ea83370d362a6c8a383b31502281c345878913ca4384112830707950ece19b81d50be21a6c2cb842701f2038c1d785890e76044454d8093088611043e987cd14122a149588a17076610fc8708225044e273c18389e68d370cdc07184270b2e03e42c6869b0e57298c385c7d714f51a6e07c80e3066e165c213858d0b1e0754049843f0d361f5c503870b044a089c19c89e5060f0c1c160818916391c2e343847d087e438421083b320aa2854ab492448d3700ac07c86870e921da48de87132b1a280453289f10d36271411282e51eb51a6eac689f100561d243b491bd0e26024c3218a5f04a6190c52f83770ea6247c49088f12586243c91986b31096277a343c68714d21f3453246878fae1f3c5414339938a1f5c4e6433781c6109c2cb809301f20cdc2c6833915c618a432c89c50f9e2742314c09315c6165c213858d01c603e42faca7f0f9e298a19cc3370e52165c213858d03aa038c04980f906721c2c3cc43398e521d1c21f91bd15c61dbc3aa822521c20ecc50887cf14310cde0ea80e301f20cdc50483770e4a26944e7822514fa18fc53b82510bca181447787f310a20ce420f8272866f075407184270b2e03e419b85f501f2024c21f91470f12075434585970c52275458c89568c5310fc11290e08beb1c743ea8569140a298c28b82250b1229543d08a49097a2a2c435433783aa1c7407180f90faa109c2b48597066e281453185170b12295452484bd09a2230c3f9958f0a62261219bc1d50e3a038c07c87d5084e15a42cb8093087e451c3bf86591372271419285890a2e27044e18745097a134445d88c312221fcc2fa87a083ab038c21385970222024c07c801b004a0cdc0ea86290e5629bc3ea8a5d0b121a6a314ca9b0796193c53787d314d90cde221843f0b1a0cdc1cf840394ba1f5c53643378e5629743e78ae314e1075607184270ad2165c04980f903aa29bc50187d30faa1c845358a6d14ba162428b8a4714a612f44b484d11632230c4f087f30f410756071837f0b2e044404980f9087e1a1c3958a9b228e07545408703140e1e2478589f711e6279458c897283ab03e404980e30e56165c3e98a0916364b944f340e38222024c07c8443087e0cdc07186290e5e2722071c337084e15a42cb8111012603e4511888f01c628b42c6858f1442) (ReplayFast.packedGroup 6 0x26842bb82571336285212bc40110dd04460378a2b01ca2a0c2008489004a218c43d8111130e07940f789af02aa26842df886f142904460728a83022203ec07e89af021e295a088c06f1456281c0e1897303e625f44d040e580de03e43d180e5023610e408887c51456095c139c1ff12e5095e07c87c50866071e18a8972822303e407287a3023601bc00d8025145a071c139852f022207dc076411181f203943d18439023601bc516811104ae4cba088c0f901ca1e8c0378a2d02220e2c08d8273038e122423e84830b32178c28a8c7d0b8109ce07c80e50f4629d20e3c0e500de28b407c87a30872071c12bc31512e9071e3d180f901ca10e4015806f145a044439c824d02360e2c0e38434849b122c244836b07f651820e3c1ff12e904460728a8100de28b407c87a3087228241be81110c8629dc3278a6f2be6247c4788d7705f227e2088c111149a0394504806f145a03e43d184390236071c29089cf14de2a041be811b0cca57cc27d892713f22134a1889e7106225d20e3c0e501f21e8c12b84388223039450480f90f4610e408d8111038e093412bc64d14e909364e78a8106fa1c6c3a98921258629bc33282250a5e1c9c4c441c781f203943d184390cb629d2088c0e501f21e8c21c86411481039607c80e5060e29f43e38a6281cb195c520864b005603943d180f90f8e044452e8523038e14c429181d58036009407841118cae03e43e38111033f28d42918a30822303e43e3802b01ca0e543d184cb146a18fc32c8a39137e071c4ff81110a2e28ca088c22506f2094407c87c7146a067c428811104e6260416f931c838f1d1c245848900360094298872d237a1dec1fd957101d9067e47c8d7715b627ba088c37b0fe6207c78a893713b6070c56940e58f4601bc07c81110a5a286a037c0f9082201bc3d187c90222272c0ea406f80de2a1407c80e508222a041c1819f14de1c5c0e3958903e1071e0378a8501f203941d7841115020e0c0cf8a6f0606145452c87170e7e577420389b1142e0fac19381030fee03e454d81c70cb60f2a0f8ca9b0d661b34362894706be094c487419f81f21044072819f0605071e54d8251049e0d7c27d8946833f039407c84110c9a2a6a072c06f01f203944e5838e820b23c448940e594f201be07c87d5033e01bc0728105033e01bc29181c7060e14b427d8a430a2e3c2c3ae87750a6219644df8a31146e26045198a0f14720dfc128871f01fa1d1425e832707ce307a0e3c0f9082226da082c19f00de09ec0828523038e07c42968a4283e3122c2418517104257740ce875d0a5a07c431d864b0dad07c63598a3d137e28c451b8a33141e1b1438f84bd064e078e7148a38838f14b432c8a3c820b03e43ea80f901cb0e3c32b8a3480eb28e432189be80df03e43e989a100de285414781d480df039407c84110fa61d941dc8105161a03e40e383af0822075454d844300de48f420581e313ca0bdc0f880930042120c9e880af012e002c065869d00ea19920f1c0f903aa104454d83f707960b9c4b98301223901be0e383af03e226bc1f584111536110c241894712e601bc4f282e3074a220412b82c7049a094c31b835e838f0ebc0f889af07d607542088a9b09061acc36286cd06be251c129897300de279417183a510a60b22037c30d012e01ba082c327082203e43e983af03aa071c07289af07d62a6c1c080fb020a1fe40e6c1cd0d8a1b341af8253128d073612680f91536110c31b835f04a609444a383cb08160bea0e3c0f91536110c3a1874506be295c36286370b5a0d9c3e0410581f21f4c07289af07720fac43f92a281cb03e40ea83af08222a6c20683210b62562c366835f128e094c20685b101f21f4c4108a1507720c9c19086cd245e043cac58cc114ae078c072810501f21f4c525871f04a60c9c4c3838101fa1fd445e8b4d0ad2178a072c0e501d2261c57a8a0701fa1a820cfc0f90faa1f4c208801b004a05741e783b315360ebc0ea81fb033e261c07692450702073450a832707ce071c4d7840d064214342d8958b0d9a295c1af8cc1066d071e07d85bf0d9621fa0cfc15d01f21f541d983af03aa07ec1e787d303ce26bc0e3840307d6039c2898a070546295c1bb8d8d142a040c43192c1105616740cf4403838e0f3c52592450af228541f3881c87670ecc298853314690ece0ae80f90886006c2208025293203b429185270a2218741c78983266a2944958863f070207344e2874501fa284452f8251023a0c9c1f39254866f251c07e92bc85470f3c0ae801b004a281c07583771b1a218c43d85bf135e079e20681e724bd06762069246822318745178a2d0f8e2882071c5f51451024e04981110f3a0674071815d091211f400d802509d603b4298859282230a8c07c83370222067453c86f8854703e419b8111054617fa088c337022203e45178a2d0f8e0a8c5104337833a04441d98337076f1b2451443b3833a038c0ae809300361ca43b48afb184a1e5a1d5c52b01e50cde0ce80f905460e3c32b833714810e3e53e87d514c50cde3ea8a3485470674071815d135909063438d86833b038c0ae8111048203e40ce8a2d012610fc8a38787091211f444e8599022206741208a2d01f228ac3e88a210a420c0a124c52512fd0906071815d01f206741d781d503f64914071815d01f206741d781d503f6)) (q (ReplayFast.packedGroup 6 0x446088896712d2257c0fe895504fa35dc320896a84fb07f44aa832112e60c1c4b488f911e2214448f943104c2254c4a4830b263907f61908973060e1c6413182ff07fa2b740fe89570606252439392d704f90c86296895e822303e43e58973022225ba183c95112de196c4af41fd83fa4972181c95112ae08944b442fb8b4e274a17ccac1016101be03780991459039604c80e515090bde10c8b2083cf155c0f342f383863542171c71916990b2624d92fa858f0e2492142a3806a112a13cc7c707f109861c48ad684af0784b03424d808239aa124c06104f1089e16c85708427100494c40998efa02620fdc46f0a8907c60af870483df0dac3d9412f825e47e20f3c70926a5079603086da83bf1a0c7ef41d588d24d0a0e2c4a5264106b60198dce833b070c109417d895615320bac43d1e19050e0b78dfe821f05f49fd40f792ea02660ba80f7013203940ce814302ea043c07b809908662b7c16f830b062a0bfc4b9895112aa254c32687151eb6088c4b4419d88660c544bb417581ca29fc07b8099080210c40ba80f701320e4c1c58985140a564c49092c30d860f4c4f195ed12dd05d60878a7a828728f407b8099165a257a08dc9e1138e26e411389b4821f043c04c80f701ca215453f41118cae257a087c0f7072a043c32b80e51485043e07b80992601040e127825113e503de0378103028603dc00d80251436149c078410380de28ac07c809901ca28bc07b89fd0e420df43e88a2102064b0450683bf060614542f18a1f0ad2148450e833b169a2304435410380de03e451587d1144203dc4fe837d0e420c940728a2f0b3a16b42d88a1f1352040c0878a0d077e0c0c08d890b0221046e0378a2b06fa1fbc46341118a422872087c10300de28ac39f80f915360394517844308821dd495884071e161acc362894706be0fd4129881306aa23d4466890f1216288c39a8a1c81ef03940378a2f0e9203e42218441065a044451587150fa228840ba8993033a46f4958875d141a2bdc0878a1f01ee16742d889a902360e9c08181c510fe25fc46485251216287207bc06f0882110c0728a2f033a4ac4506832701320444515871501f21f44510817515ee1d2419691bd0eba07ec39f8a9b012606b44d481df081a079c35986cd0d8a07044bf894706be03dc1c483ef04a621e42f182cb127215a416f8791039b1a0c00541ad8882110c072806f145e06749588099022228ac38a80f90fa228840ba8993091211f40c7811b038a25fc29285990bc5043e220844301ca01bc517819d25620444515871501f21f4451081751326043c28c89a9023607144bf419d80de02640888a2b0e2a03e43e88a2102ea264c0728a2f091211f437d8739033a28742cc89a90af20c0c28a85e3143e167462f417580de28ac07c80e5145e03a450e83030a2a287c0ba86fb0e6e067451189a9020614bc4bf838915ae231448f859d11e207c43dd417594560c0c28a8a1f0e7e2a6c1968749088611048de92b10eba283419389c90cb6190451183cb06be17941c388372891044603783b6813301bc04c8111076d050e2998a1a8223026408881f7004a148c00d88648223026407284890882120c088836906c210041ff83fb049a29a450c89b30b7a1cb42858a0b14b60efc9344111822202641ca842e822302641ca80e50126122424182df08520cbc0888a7f02860f740f781e1147a146c0e6414381ca044453f809305be0cbc2148099072a1d1c0ba87bd0f8206b4918922b0286009c01082f303aa09820d6c489090606b48124175813204440f28111028705d40a141e58916120c17986d703ab191451e41758132009c14388e527d9050e245847d02221ab404982df065e10a404c839501ca122424194c702ea050c0f781e103aa14440e6c5b9142636ea0a1c1110132531c49d411181260b7c197842901320e543a3802700360084012864b06160bfc18882450b6e04440a181e10c7e09841b981130a2203c20bac9e914160f4c604414380360094a4641118132192c013830b062216dc18a81e503de026400d80250756080a04cc0f90132050c0ba81110fa20394151875082eb0c540ff88928287026407c806f1536050c37181de828701bc08880f90fa228840a180e500de0734517409981f204443e880e500de02645178a2102ea07362ef92c082eb03e408887d100de0264510817503d6256a0bac06f013203e408887d11442050e0e1811b03ea256a08dc06f135228343b280f90fa228844c98af7074e050c43f8883105205d42bc8a1d04920fc419380e500de28bc07c8a9b039a576a04cc0f902221f440e180e50912009c00d8021004a09ec0ae82a30236224c6338401012a07a427289df135605544c183d704ae2844193876507e216fc04c887f0b3a576c6dd958b0d9a297c12989f0854703e43e8827b02ba070c244802503da07fc0fe8155129a25dc4a482a304ae2562151c0fb080225bc1938765078a0fc41d387db10fe1674aed8dbb2b161b344b5825312a909ee13d81f703fe252a13dc02700360084012899903e6319a139c3fb25d90446072806f14562a0c2008111071610bc0378a2b01f2071c13988928223281c0378a2b02220f54151411180de28ac5038273022209ec3618986854726840f9897284f729940378a2b01ca2a0c0e18489004a07940f789af02aa) (q (ReplayFast.packedGroup 6 0x1c6413b8117118901c683c8eaf20f601c483b41e393a207dc4e6414f90be053c0f189d103ef1f344de41e385ce0b844f6414f94560b9c4e6411b80ea14bc00d80250a4203c2088ca4f14961f3450e4021829e0084015c2df0015008611d87490ed2078c03a8021029e002c04f807708fa0c3c14793df06a6283418189fa804307dc389823b088600840a78ae30e921da40f192b50222198491e828f0236278c0158a7b140a0eec4f590b3137507de0a792ac8223110c21f839e80571d243b481e3256a368c08882e2804308ec0a787490ed2078c03a809f091211f4015865b0c9a195cac691bd03ee4ad407c811b0e2600843ce828f0b260c0417d82f5052d0c0618a932c85f70bec1a989eb142a42cc4eb42f582ba438c89985d724b6414c0c48f62852f277c50089c525b62992010c4832b1a0084236423b829e0a5c04f830d05ea08ea17dc339137908ee3a4876903c600ac0fb823a85eb0f3404f4297829e2b8c0a7829700150b8e53d8a0505ea4c4214bc0f90e921da40f18075013e006c01282df06120cbc17d81f7052d053e3a4876903c601d404f848b08fa110c241814f05be1b9419781f70222399c0e386ab01f20c2417d801b004a0a5e29780f0829f01d40a7865b0cba0a5c171852f06150a5e03a814f0cb6122c23e86550d560a6404f80770d06132c0fb932b06ae0d8c0a48d31056a0a5a0a7c075062211ac03a85290d0607dc0a48e450e921da40f1814f033e0cbc22184410e624ac404f8cf90602149ca33826d023634c44dd89b912f2273404b837b162218c2188c0750912120c17185330a3a14bc18586df25f20e342dc430b813e03e417d840109c90c063418aab02210bd617a8a6a85c700943a4876903c6006c078419f829236b20a5c68301f21224197819f029236140a58d65084a264c0b0913284fb009424487470e52110c22087110ede0564245848308fa399c04f843307ba0c3caf68cb310c226344c7898b13220884982427ba10e44ca0cfc35706c2067a109c09f01f22cb40ffc27d14fd078e22184410615078644980f882231cbc57d4075947a00ac0f0807503c6044413d806e822301d40f08a1b146a044451f41e3943628d452187cf01f1078603a809f03c2078c0ff840109ca28f40158afb0e621ca429f41ff83c6078403a8a350886009c00d8441004a290c51e802b01f21f2c51f87470cb20e5432587290c7e1c443b781ff0b6e10cc3ac92ea83ff283c51b89bf004e006c4ff8247044a28e4521809f004e006c0108025265a2bbc4ca89ef0dba0ef435c90e8814b0294a2641e3813e0c5451e407580ea28f20f0c0991481067e19782df086901d603a89bf033e28fc1c3809f01f2026452081ff146e1c5c3a98927109a07840f1869f0dce19943628a430f9a20c450d41e3947e26fc51b89db286227bc27d866483c3027c180830d13de2e7c4ed419f937e027c01585c3088611043a385310c96145c0cf8099130228dc519872314820e1407e8745097a1ca457d871114861d743b78a0f064e0fcc0f08a1b03c60c0418689ef13b6093c752924a83c7026452087470056110c22087290e221dbc50781e30d3e276c17383b52239078e04c8a410e8e00ac22184410e521c443b78a0f064e1d743258a370dce1acc31f81e283c3078404f407580ea196451f4075813e0c4c04c8a4103fe28dc03a80f7143501d638b8099148203e41318075013e0c4c01583830f9a1d4c521891f1242563457d88f1258627bc399825313fe243c91986b313b61a7c37341ff813e00ac39780f915f6290c3e68a1b03c30c5407bc1ff0865027e04f8321042625844b7802b01ee1cc457d81e1153a03e2109c95f03c2027c29685150a5e084c1c08383130d084e07b821305c61cbc4b442e383c225bc07c82e30f9a193453642e392de00ac07b8afb0c9a29c2109c96f005603dc17189730622084c57d431181f207843e6897685c725cc39181e112de03e404f80f70ea6248449492c3117a4acc9198f2f08420f24171899712362772171c96f01ee0b8c49b856925d625ea185c32d060f1ccc3884303878e275a17fc74724e1071e3b48ef482231f5c07c409f81f2027c0e3895b0222259a17dc72b1451071e07b8729038e259a109c73312ad078604f895a838f027c4ad80f70f9e25bc191897682231f5c4b9409f83c20bfc1c5842f03c203dc17f838b267625dc088896101ce084c0e3894b08fa006c04f84890882120c1b483ff1c62501c101894d0a16161c17d896285ff084c0e3801b004a4c2a109c43303c30b7c07b8093065e084c3988afb12ee07844b78311061603dc10980f90036071c01380250f9625cc29586b1195603aa0f0c1e112cd09f64fa8a6284f71ca457d41e1822225840e380f7091611f42c386a3195632cc3ce41c781ee07840e38ca50dca25ba0e3c1c712cd07860f08432838f09f413d81e101ee084c2c7818d091203e421986150f960e540e38a7a84fb03dc08889770ed22b844b0427b83c2180c4b74213822225820f0c1e112dd07de3988afa83c307840fb80f702ba0444244848312c209ec4a68ae101d2163c3b7876912ae4bac4ac89770b7a254c2d183bb226d07f694d890a82230c1c07b8111042625bc35980f70ed21d24221844100561b14388896b0e5e1ca4399896912e616cc4ab411192ee25bc088864d12bd) (ReplayFast.packedGroup 6 0x40e081832b06720ca219ec00129d635b219cca9120c90cde3f390b683fb22c44924103a0ca0cdc04a832b03fa0cf4081867706720d2624b8cb2820702540814339812a03e408141fd806a07f4830424580361b7c24b82310692091219bd065065202541958339066d0cf605f8eb8867302fc04a8eb1054e42ea19bc0bf1d550cae1858f4a86530c2c2508f4b20c2419401a8cf311d50c9623c95ee830712840c14323806e578a190c49528490c56a9d878b0ba22f020e0c01b16f612c49c3945b125e07041b8811a82a3006ca2d849b046205449e443138a8617142bf4311812a3ab2186c0951d5a5324837430b861602548e08eac8617025405b8eac8607187c2a5411b803619dc24d82310dbe12c4497811b069218cc7f381e3a70223da088c46527c902568338095022200bc250823b03c63d2a17dd3a10f0e2e0c6bf88b104c618ac99b93e11cc50b8e3c48c751249078e0f182e30dc6044404a906705ae0bec17083018e964282165c02f00a6128421e8925170635fc4b68aa5156e22bc459826704de1d0c07283ef113e4ce416584d92b55028697b8015096202ec371831b01421204ae342fba0ca00bcac04111822241ba17bc89f267256ac033846525750b9e45086c1114d044608881e300020b8c14bc6770dca12c466e95c70c66046a088d06f05ce078c833811105c60bdc5b7411183c60b9c04a906702220a5c17bc2990942337431594511142228c40488b3270a12d47ab85d11eb90a5e01782190dca014c25082d709623374a94862b28a2228445388a3112a2014459806900ce12d4131811506320a5c35485f108962be484c429788021da465587bf0ed24ba4077818d051e4e8a088c2e703c6419c0888f53216a36446c98297212d0bd6159956285cf419c0f18095005e0b9ca2b906e85cf249425088af113e56ac27c800120de41946bc82b309361b94af18dab1abe17c426587571b6109f62009584812b09f404a82e303c61b8c833861f050e4f046bf42e383c608560889070812b08547a4827d03c6419c088905d012a00b496e8a3a812b33745b7862b0532025210ac21504f90b86000804483df12c43ab875b03de0b56a7586f281f303e41ec4297a10a174485f427da0ce078c16f906509422494457889f2b5622cc99c8d7f006251745c1838501fa094440d42778942578c6d589251afe2e0c2f287231166094499c9577070a517212bd56309ea062ca95922c848b0adc5b2424182fa21da102c5370cae14e20f4d5e31c3236aa0f1d06703c607a4102423b855623aa102c2051e9a41fc01692a5147508168378925116220244a28f4a83d3419c0f481e3040a085697a905084274a84af14205801641920f1c3a303c507fe0fb908483fb33cc51d41f984de1e0a0fbc5d12259078e83381e303d300bc5c1826d20c1078601881e083c7078c018906483c74194833868303c312844928b832bc636ac6bf88af11661c8c2f2889f26721804ad5945d11de03f41c28f448347128449295e31b5635fc45788b30e461794128889f2672180458486ef28ba23a407e81fc829f1e1c2e8939f0971046e00d86770962125c9689470808b006c0228ba3092a0b5c258811b091d052e37f856682371254022846529be48fc3b994be822303448334103817e3acc75d40f989621b7c33b87f105ae4b3436c40f7848a090c10a87390e2103a60bc904481cb0ca419587e481c754dc0e240a5803624149af87be813f02142b695c08133201cabf4095a8a2213c9c240938552344a03ac16b055a023a037c74d0a69006e00d8092804318f4369401b8042006c037402789420724a9c845e804b12846af84b48037026400d8021004a2a042938074804b00840138a67003601d4012865b0a52273c4c4864d14de2b54490892925864acc04a80e91346143c0e782c714b1025601089cf14de1c5c1c38a09044a0cf2012c74f004a009e00d852100e9006e04f802701ee006a012c02103c1006e00d8021004a0782013c01b0042027c18782fd0612038c04c80a51501006e013801b10a900960138021013e025418a809914f20264010848b08fa01d4540865b0c9a1abc37386cd0149006e04f81f3004a006c0fc80ec81c7027c245847d062a0c2435640a5939e29344fc89e705ee1c64859407181a2454a013c0e5004301d40108071004e040c07c4027814a027c0718301004d038e052809f03e633ea013c0a5013e07cc219809f00e2008403a80270036009418480f903fe149c29986510b6e03c2052c0a500e2008403a801b004a03e40ff85270a6603b2052c0750cae038c08880710042027c23e801b01f20904af683150149038e071811100e2008407c82130481038e03a8657022201c4010848b08fa046c07c814b01c609f4a638cb30865046e038802103fe03e2088c071004201d404f80f9022207e42998240822303e4038802100ea006c012811103fe149c076411180ea01c40108111040a006c0128b0b15ba03aa088c0f9013e07a4081c0e30cae0902038c0750a5a01c4290852f0042027c00d802501f203b40fa891b2bda0b52038c02500e201d4297801b0a4203b2038c02101f201d42c6809f03ea14b408d80e90912120c28a85e30b82095c08882d50b3a1e7429785c308d6196c32086e5034632a40548375029e44740f1810300e21084515897f143e)))) (q (q (ReplayFast.packedGroup 6 0x132c08c83eb19c21b9416b84b119ba54a431586350f46009c46e804d1d2649040f78889026e53aa1f5c6e5094200941f3864519b9046608c80d11d2d046604a95f71162225401b8449099a0f742fe88b3267222bc44f88b711b61b942e98053004a5144a2e80690e9e046408b826701a21d0c4878d471fae23e471488790f021e9420b87dc87cf22cc99c8053006252141eb43ddabee00dcad943d981760876020821c87af22c44578895113e112c6ee845e87ab07ec7bf8001079e0f221e9c4ad06aa0eaa1e7c2b301410f360188276879700c425088b1115e22cc44a889f26722cac22595ab28ba17f426a43c981a2459a1e3ce89223a0e947b1424d899609321c6c6331c05099620e8fd883f707ec132838c876b174c212953f116e22e49b2883d03b2063c6b682c30c0e55aa1bec25b0cbd099604a826506fa53247bc437d88d61b7c33b800106f90eae25695c724ca0caa132c6df04ca032c1da83ab07460ede74583a51ec90ed620c8fa48767149456243af8a920dfca44857f0cea1c7c25e83ec874b57dca9e90e6871b07ec1c694c91ef202541d283af0ba653245ad9148875f53248a143a5a99222e441e9143223e174c23594c9071f00e424d80b700b24f2403d815d022a077420e912e871b07ec2508095071a0e3ca9f80cb071e0e941d5c3a31f110e9e1d18e8a874b22cc99c88b1276a174c1cf90e71d16119424986170c422b1422a84cb0bc60054a4487aa873f0e8c7b2438f9d223dac7c793f321cd0e3604a8265a8ae450cafb9457223e4314459933921ce3b520fdc09503f609949118f7f0dbe174c235838d0bc632d21c6c6770dbe12c4ae3838980b211aca8a89170502027e000882d013d0df625895c7007202dc083426583f6025413280cb0d661b7c162803706fa174cafb88b1115e22cc44a889f2672112c22485f10bfa13341c48e871a3e014c012945100d21d6c3158263044a38a489686630f0214b45578ca915950e26afb838191664ce49308e8486fb00dc74892671f1d0b167418f6b04d700c4135426584ca025424d86770dbe0b1488e91250ba657dc0b788b1276a225422584490be2132c7f3877d070619c42bf85410a920cac2569018858b1b7c24d867706fa0e042e995f7116222cc9da88952672112c22492610be2132c7f3877d07060b140b781631d3d0e061c081a1834207221c1c24d25fe49fa1c0c8b32672498476d437d8dbe126c33b90cb0ba657dc45893b5112a112c2f88fe70efa09ac761816f058b08c42a0857e84d757dc45888af0ba60df20fdc1fb04d600dc9118f5e84d707ec9118f7503f6025413582c52bee488c45b936500b254541318bf11eed0c46a8a826317e23e7a177c77d0ce10b160fd92231efd09ae250843d08d609ac2e995f71162225422584490996133c26682c505de488c7b042ef8be257dc45b9365116211ac250843d0002488c68b8d151a2200ec09a8059238219cca8a891706fe098c1408f3101ae4c9c0788f63195210745a182ef05320b0c55a93a6858b4ed47b88dbd1b7e04d412690e91ff205bc2a4837f0bce15fa135c4a11ed6436424d84b7116e0e5c9e693650532098c5a190e483f707ec132c031006e3afa0fdc095062257dc45888950892112c1c081fb099a133c2fb95f7117220f445b93651162221c76885d307063b4c6768ce902de10745f88c1b16f257c40ee826b04ca0b1407d878524b10e0e2e98d071a0a3bdc0b7841d17e2306c5bc81dd04d60994a3c80fb102a047a0fdc0952bee22c444a8449089622cc99c85d3170635fc6169261022a045c7ba80952bee22bc44f84a10e8622cc99c92610bee133426784cb116222549da85d3049a44740b781fb070639bc8964383915e227cad588b1087a370c7fd8de50cea0dfa0fdc7431c2e38a40fd87850afd0e0618895f71162225422484cd099e132c22588b9107a22bc2e984a1087a0df47608ecd1d06338c673867306fe3a6c761824d02de10745e1437f810e46da1bec8950892133426784cb089617c444f8683094210f40298277170635fc61695ab04c609a40d1862b0e86045427c81e90b3a150c19e80250cc614b453080e50ce621c219ec5e30409040608087e48623249445993390622432c76d892511664ce42508dab0996517419e811504990cf625095e30bee24944599339115e227c6d58723087a4984ad5945d1c1638248cf901701fa021c12094ca86233e3c7b592611d2102568338095017e0c42081c5d12aa1027ea76833c812b025475680591196040c04a809f1d5a0de6000823588ce016401f84b1284a04d42778841122e4aa424082810c9e18f432995c7260e14ec1b982170215006e00d8234847b006c11e4377803615621b8c01b1c41096600d82588217006c08541bb803606ea118c01b04610dae00d94aa86c3006c497435f803637d21abc01b26d90d5600d876a86a7006ca7243478036498a19cc01b068d0cae00d848e8053006c014409f813e4182186c66d010a00cc155957f26f6201c4048fe51fb9027e04a810306560c3404f805911963d3c679907106a600cc19c906a86a73d3c67990592156417a19cc66d010a12848d4833911a9027e7578ebb094210f404f88491d550ce69bd8df7100d027e6798033182646a4407880726aa53cc04f85f1245a3ada186c30d02050ca648482c31bf1) (ReplayFast.packedGroup 6 0xc8408280930ad2025421380d11ee90c4604a8093020a0e9c7af838100b20c442508177099612dc45788a9086110d62eb85cd1fa110c604a8f810fc6173479987af1f0d0c467e790ad116e4d94188438189420e0425b44279d2e3f3c2e683f4874f3d7c2138001095e0e9c7a781e71f510e9e257800103ce3f4c74a80d100a63e4c1d39138884f000425781e707f30f2c7e941e78bb6155408dd1cf092e0cac24b83dd03cd0416049810507f2046a0d3c1a725ed0ffe2e684b9279653a21fcd56325021a0c05d82b88237046c1ff8001080a0fe42f583d71c7e587c77f43f980a60fe2202c0bb25010fe604a8001112e17ac1eb91e3230a173416541c1816e070208dc0010bd60ffc1fc8da70235068e01881a317050ffe94080bb0002002c1ebc6770dbe046c25895c6820b041404983ff07ae101421384eb278610c4ab18299031619b424c84a1087a560c2e18435097110c60439507086110d6458933702ea15046e444319cea3a82213d27d01a2249445893370cda13acab193c31b920a642a0847702ea17c4043922d202110162f5866d094210f449288af09d6225c9e190f107b63fba201d507230d0ffe08280930d060ff682d9280820b041404943f98bd643ca1ebc5eb22910f2e068800a874f18243ff81a0871f35041c74105820a0e9c2f59146874f04141d3800a871f0f5c005432389420c8a0d0c26d17e10466132912d08424472082c11905ea225c04a81a1020a0e3c2eb85cd23ce3d3c793438f87960e3c1fc8f4f223d0fe62f58ee6871f2d6c45c883d28ae3b54235838e879717ac9118f00820b225c04a83cb012a225c0d081c9116e4d94219810507f244b489e8bf11dc6098cade43f9806e072445888950892132c45c883d116e236c1fc911d08420ff476843f9884a0fe41fec46b016e2ae21fcc42509323b7476987a729d21f7c74e877d2649041689581051e5a44f423580b7083a2ae2082c425039222dc9b28105009a558c14c82f104c654547704105806e07244588895089617f422488af113e22dc9b284a1004e11742b49563169a0a6445d810505e106860d083cb8bae17348b741a180a606841659457223d06862b483f9034212842e683cb096d068601784a1185a072445888b7115e22cc1e5889511b6227c99c8699165656ac87385fd169a447489688bd08421e9c49081a087f358741fac02f00a6128401381c9116222bc45983cb112a227c99c8699165656ac03485fd16a90f763ca84e883cf079ca4843c78bae452a165c6c70c1104662b480950bd6225c1e394fb02320f742e683b705950f760689114878f025444b9481078e072445c883d21820f1c8668feb29d2430a1e3c5d70b9a445a1dbc053094200c40e48027116222bc44a889f1656112c22e872329a10b2e0688ecc8233034487a40c58f0e088c85140938126046406282cb064302fc7ba42cb86420b2c08c80c5012a12841d2c73d1eed024e04a8321059604640628093076e0e941e38e852bee22bc44f94510c562d7424094c2878f174c25080cb1d0e3d8469193732bee00bc4578c2d113e119408a95ab09f213bc5b5853b0eb6027a1d2ce850ba6128425c88af113e0b7c06583a52b56345c27c937308ca13bc4208ac5158e192c2f1853b026e027a1dbc3b7078e3a0c1ee8e8a878f1acc2e995f7116222bc4598895113e4ce41e383dd1ef10f1e1cf8f648127024c0688f8481270f1c7b08f952bee22c499b8092878f128439e83c6876f0b7c00583b6864304640628f7e859704640628f82834309843f040c583420c840628095059606841fa83f907ba02fc88f43dd8bf60f721fccd41017e434a1fac3f52a02128439e912e87ef3f8c55443f59a8243121f9cd4121e10ece6a08fee818b0b2c0d083f3012a174c03dc469018a00e405b8059076601ea1f9c1a105f335048a342e1a2864c248b342cb8342025417083210596060c8a142e1816e3504877849508d24ef49e6864f158d0b2e01c80011cee02dc02c8d4123ba125423493bd018a0be49e6807b095e193c292921f0b9a2b220d0c09505960684170950f1da9024e0498f5922390fbe16b830087db1e3474643eb8e861d1422d42e180a657dc45788b31172227c99c883d28a218ac17083a5005e01a4131950f0ba6447c06891490dc602ec16b894316ba0c7c0c784810822301477981d886a7035c718835285c3543c86242cb834202541f583ed059633fc77d80d105c23c7a165c2cb263e543c8f042cb8176034416f88af113e514431591670dc60b5c36a828f05950fb676d896521ce543c8c143ebaa1e43ba1eac2e322210b1620e951a834302540d095f71162225400582c524de0f5476f86e3012a57dc01b88b32672014c0348d5f04c61d6c37180bb05ae250c63e831e87af034479443d5abee22c444a926f074f03448b842c5abee22cc99c88af113e22c444a85d305be0b143598ebf073f014c0188c2d28a201a470a844a858b034486841a1812a432c0d088b1112a49bc8b2424d81a24892090d4bb024107ee08a824c823307ec1ea8119012a0b14a6494fb1ef10b16afb84a10dca0a4c23582c5006e33641eb42c5a9f63d7a08cc1fb07aa0f6404a8119074e1b9402995f7115e22cc44f933928a20e7c315802f00d2098c3cf8f78823302541ea95f7116222540fd83d90ba6000416280370892)) (q (ReplayFast.packedGroup 6 0xb848558f4285c3138c33682e126120f5486142e19cca4782162c2e1219505d6a8782bd051605d4005914882eb022402e8185008210f40bd80b90016027414c847709c61c740ba83250f1a407a0bacd7f0c5a1d0caf788b1062238bc8c1808724fa05d430285510aa6512a15ec28b0112017415e817b22724594804854902d20c548b942bda2e20a2e0448d3500b909362b483212c3a0eda0f3c4af2801075625781e68327532415e81d480bb0174ab0809282c7046455d409f80b24aa202ec095049a1284a9f8095012601740b1824d013e064c4599339115e227c45882191d0a1a0c44a85d30d660b247bc426b80163de204fc8af113e0254126809300ba058c35982190002027c07c8e951a8a5144135862b1f522d740238ba2813f024c424809300ba058c04f813f80163ea204fc09300ba058c742805d0126058c0658095049a12c4457889f28a218ac47b87a30dbe19dc98382190d6609ac7c495c70c32089c45488b711b6174c2508001067a0a2c125809f00be0b1409f80ae867b19847d6874f084a1f82126c09300ba3dfc0b1c001049a4bd419e809502c60e94849911f0d06128439e838e874b0cf404a8163094254fc1d285d30d660864250873d11664ce4457889f11622254768839f223d0e96341838f801644ba19ed2f502c6000412681908623002c816426babee22cc99c88af113e22c444a85d300a60e7c0188b2b28a2112c03484cf2a65058e97a8001168e058c126c2af0141058e00591468243002c8ee405d8126025402e8121049a058c424843e82c7024c02e812102c6076c7c1416381260174090816301260174090826b05970fe47d4426b812601740908f79049a024c10c826b01290b160d18fa6849b024c02e8f7f02430254090824d25ea1a0c16582c50796585c76a42c5875e1a0c250800b05890b2e34195f711624ed416583cb228a2cf489742cbabee22cc99c88af113e22c444a86830ba608648a482c98872002a126d2f50242025412682c905960e3cb0b8efe8597174c944949f0c3202dcafb88b1276a0c440bf82ca85930b2419e438180621a6219ec3cb228d0b2625080952bee22bc44f95ab09f222c49da85d3043210f415a949f0c32057421883811a7619c4265877d09a60b243358bb3000630b408a833c8703068c0bf902e849b09341c0838f23d10e062e984a1087a4a24a4f8619016e57dc458817f08623aa2126c5d3043257dc45888af1166225444f9339049a0b7c05d839f251247a2126c24d070107a601884a1170609440f4424d8c3209321c0c00b23d10936afb88b10ba60864250843d293e10c40bf826b2065048697a81210d06025412683cb2285093610c922123be1734849800b03923c7c16f88b1115e0f244594121812a093497a8121251202dc76d424da5ea086412685cd0346476a126c3b72285048612691dc80bb02541c08121012601747c284a1033a0e947ba443f8d0610fc1e58f78887f174c10c8fab2bee002c6a088b1115e22cc16f8e970793225444f9339073d0e06049805d1efd048609081939092024a090c09300ba0484049805d02c7558474241218b3a08640d18f7880bb0254090805d092a064c0b1838101a20ebe05f8ee087031284341800b095e10f41c09397075e53f476a43af80023a846ae9604870312bc0008f011c8258120b1c19300ba1254090816301a202fc78f41638d0612bc000800b02c5064e02e849502421a0c10c84a1012a064c2e995f7116222bc45993b5112a227c99c83810e7a0fb42a483af01a20e7c9739032875f002c97390108703125410c83812bee22cc99c88af113e22c444a85d305be03441cf91b087031a0c005849525ce128421e901f272e46c20c9c49507920646341800b22850176090809525ea01740c986830322128421e92e7058a4e5c80f873d20210b168c3873d2361064e34191430323002c82d885682430e0409041639df638ccb024121812a04842eb85d325ea4782090c121095e4bd400081631c7e581477f4163a51202dc76a4121894210f404a81210936125425a8e391c7a47a48ee88b1115e4ed444f8d7f2b5618b4973903102c60eba090d2f50b3a128404a843f1c7238f48f491dd01a254fc8c288b1115e22e46bf93b5113e20f431795ab25ce3f8489c9031278a0b14a4481910326048221fc619095e128421e84bb1162450c21881bb1ffd10c69da949f02ba0dfc2a4866b0afe1df416443818b3a08641c0849b03460e3a1c0d093012a0e042e98edb0b3a08640d1424d849a002a1c0d093095e167410c81c911624ed40d1838f0c320c440dd82ca8623527c0ae84750cd60b243be857f1db50b2e250843d1d3a0dfc76d4093812a024c08282cb06220e02122c4b10cee1b7c14b824486230c4421886830d660724458889524de07244599339115e227c45888951a82002c741843985be0e7a188c3110863175c7c343a786c23f52188c001074e1acc2b483f5062212c46a080bf0cee1b7c122d5c704890c4674a8ce10621109e1b08e94874f3dbc68b8311852e0912165c10501260b2c1888381aa0e3de2194c4af06510c4618893091ebd0c460c18f7085970c4404a8093020a0e9c7af83811fa63ea47e680d11e9e17347c982cb1d290e0604981052a9e3de2165c05305950c86aa78faa862304141fc8095012604147af83a70622) (q (ReplayFast.packedGroup 6 0x128401988ea832343141c4800521a20644a8384a10422025419483792992443c44d941a86f30de4aa08ec8871b05b4aa84329813a12840168da911d60e8c7824211a6d20de41b881c3094210f402984b7125a2df46bf88b1115e22cc13482710c5a227c99c819b00ce004e07e811502ba021408e88150422004c06693788323541c3368311054a12841c68095283611947648059071e4434a12884109de545409a819108fe194c29d853f101216bc194438f854a1bc459c438da6d20c4415284a1071d0e2621f823b813a3de211ad3691d0907de01f8469092212c4229845509e6182c2704191854a01d462390e4829f1a0c0a48244800b053c218823b000a02746e282450321001604e84a1046a02540fb80051826202445883c70971001600082451b4e43cc002838907e500162e690ad235222c40028823154e568c1d942358bc207dc235813b11a6374415e41f7813a08d47628da5062209140fb423b829e447c218814f0476450c250809d029a02540b690c5076a452a11dd11f218a08d6a3f8ed483ef43cca3f8efe829f541c218814f029208d411d83fd03ee02546d483da847711947068441233907de0a48465047607dc33b86df0c42124c30b8d5b09da115400c838d07a638442588355286907de0a4823b075600cc04e84a11b8e07dc9a343ab88ca43746cf83ab21b508ee23285c50a8608ec019834b0cee1b7c5b783d50532538446c434b809213bc0988b4f26b222c4727901a84770e8c86e42358862053c0a482350862053c250845b04760d2ca3f8c13101222c40a48465097217441e48f2a869712841a580950ba605b4236434b829211941a585d1222e44646e083ab9ffa398457286770dbe1884249855f003213b41c683aa86970de425084b92aa222c40b38809011a0a645b7911303523fda11dc431029e116c25085c50a8608ec04a8da902da11b414e834b0996188476f446d86f2554222dc14908ca116ca3f8f1d19fe110222dc465221e36cc220c6770dbe188424986171ab612c4220423b88b608ec609445b8b8a12841bc8b4f2aa222c40b38809011a0a645b792911fed0de6016837187463b2a0a7c379029e371411a423b901220ba0a7c4a1029e025411d84a11b5205b41b8414f8942053c11dd0d9006608ea0a7c4512afe0aac40488b11da2053c896445189423b04016804909de04c49ac912d1fda110e0b3810286f3110c9b483788887110c18880331db61bb477144439d7e0c46250802d062110c6049809d08863d946948f891a560af42184443887e0fe2220c35508aa50d400c838c887f024c21c927d26d20c8221cc09d1ebd10c693e8e8a87ff05c473743fda99244a21fcc09d1ee90426084802887b70e8c77543d58926185c6ad8df108a10f2636f86770926185c6ad845108aa1cc400c838d07a631ea1d7d4350c410dc61b88ec0874b50d4375438f9d92210476785f119290dc6019833d820644b2190c09d1d090c4615288ea85c31ee436c42c58972174478142578a8617145e08b4e847f18cc33e85ee83af04642198bee839b02e494441058ba60252079ccff28ea3c7a04ec09d290202740c5849901120b8411f810501e60b12082c09d01e60b8408281cd012a173485688b9107a3fec88e8161032a075c88f811504ad0b1604e8897224d0416082809d03161264044800b047f368404940f3813a520404e95630532062c04480f3124a22c499b82e1012608fc9ae84f5245a095c2f886950efa165211fc09d020a0b8416f809509420b147ff838f07fe225c8a240f3858a041404e95630316126402081490622451c9ae84f5245a500c12b8613047e03cc29780d927fe37cc1b842e185c20272188c09d039a0b86020938e858b04141fe809c839b02240494105813a062c020949f01124e3c082412fa2fa549a04ec08900ba04bc0a481cd013a1b8caa1848108f6080a109d2cf01dd0736044805d030a073410995ad0015084e04480b900b90736097808900ba4f5469a9146825f022402e812f01060734044805d025e027471d818515ce374c10991ae857b5254109c29526dd04be04e808900ba04bcaa1847b09020b7c34086e30407571ca3a412faa1e04bc34181918016447a097d50f0d0604bc0058ed4825f543c04e86b3011201740e1927d04264314044805d0386027435981910426128425b88b100820614a878cf5266e4ed434181851ba604bc11380b9235e566c8a28123067e17141c780ef0996080a109c4a1096e22bc44f95ab1afe22cc99c803128ba2e0c07e8271042504be25681850082374c05c91af036204ba0c8d50f03210a2eb008b4e84071e3481d890282eb157c195409d857a080c044805d013a05d48bc4203813a1a0c0ba808900ba0614020950f19ea02e4005928d1e02390423d936f270e0a541408a8c813b022402e81850082543c1018d49018e027414c828b112219b4a7986910f1a430c2fd912e8517080c044805d1a92543c162420382ea080ca878683011201740c28041087a57bc19288b726ca05ec05c800b1d420274808936f28220a643b1420382ea543c044805d0cda1a0c250843d2bde22bc0bd800b06223bec1ed949723b505d6044805d030a0104029828b057a543c0ba8d49018e027414c82e122ce452486885fb24de50149428115116607245a785c3040606c48b642e189c6) (ReplayFast.packedGroup 6 0x2b22062d309005e014c0e1809d09423f347e38d3f1a862d3c2e28543116222bc4598027185a225444f88a9267218b43178b2b2b5601a426784cd09fa09bc08e8fd5102a1e9c95f89110b5619d43c083f10ecd020e00980c90125019e01b80130126001404e8067010604447d34083813a020c062418385be1a0469b94751f910316062811181821b9420c40c585be1a040884083805e030437284190d6602747d687a715a22e0c6508dbb2831019e009809d1f0600dc017800505be004c0498681013a019c04180c501822b1c23281119a5651d47d5410185be1a040c140c5813a128437189251f563f247e78fd7116222bc2e287870a864ed444f8c2d0af656ac08a84cb08ca13e429d864b1081020e0338037005e001416f801301261a0404e8083018a040408881839a7a51d47e741118b960de2080c2df0d023f5c6a69474818b001400980c10125020e04e84a10dc624947eb8fab1f9e22bc2e5889f185a56ac08a85e109ce13e41024067806e004c049800500ce1284af788af113e56ac4589337005e2e0c04e80c101063f140628fd0810719b4af788af087a2a7c4589337013a020c0628fa51e7e11940d2895d150e169462040c5818a463a041c09d1f5a3f2c232895d0515019e0098093006e014c01795ef11664ce40338115094222bc44f95ab09f219b404e85e102223eb47cb82a905c501ce16f8681062d00de0028013012602740418e848027001416f8013152200d40398277006d039e25088071016227c99c928515d64e24a2e8b03054609441c285e50e4655da01bc073000a004c54880bf05be0cbc7658037012a03443f48ecd052e3b2201bc073000a004c05f82df065e01d407380372b4e569474d815d02e2060a039c005002600d404284a1087a01cc3f480d303fe014c84582e716d20fd422e8809112a173458182a3285617f410f81010ff507fe002801300e6034c3f48a91017e0b7c19781ff26663b6c04e8edf048a3bda0ffc00500261fa454880bf013a202445881c9215a175c79080d305be0cbc795824503aa3c92039c013094202540ff805305ce11743a2807326660014009807515220b7c197831718e2015c89b91350b8a42120ffc005002602fc16f832f019200dcad2933302ba3b6cad38e9d030703040d28c27026251bc1008485085210ac6788a8c806f0b7c1978809116200dc0e440c9800a01d6060820a806f0c5c63d4013802601d46d48037218a541c8654075806e001400990c500ea02fc1b840758192432c0c180752185060e250955881cf02fc76440c99e9e3afa009c0c9000a0b7c3408095006e004c18b90cc8027025416f86812a0e43540738299002600b404281830b8a2d3c1458c2d116219ac08a880928464924721815d26ee3fda0c1cdb3234a443a009c095087a541c86a802d00a6021425090cb0b8a2d3c1458c2d116222bc337889f1afe2e0c49695ab04a20e1400940e78b6a4352064c0372189020609186ea806f020401b805300660214250843d124a23ac5c1892d115e22cc10d815d26721f9403380cd022a4de201bc081006e001406480e7006612840b680bf02063b8a0bbc4af04fe0a4416a40e7a8120012064c0950746020c16f831d062e039c06440f38dc6060a073c2df063a0c5c04180e701e633bca3a40f39e5255fc40488b1169e3c92073c30d1dbd032678e80f32afe20244588c7b16b500de01b800501920a9c04e800101ce541c122931281cf541c06891b08193541c0198037012a12841e39346806f00dcaa78081a61a084201bc00502ee084401982df0d020aac2488081006e3b7a040c0c9052600fc2348a8f0102114c11080e71559016e37182df0d020a4c01f893300b5060e16b830128e905de019809d09424c4c475403780a61784250922d09ce119430d860b00de4bc494a815d2492201c17b880a800b001417d81ff013a3d8404981831f1e053401b8e8682274d6c06a805f022500de04e80370942070c6908d1f124a0c8c0bb8b83116e22bc45985f70bfa1334137826711b6227c99c95ab28ba03f408e8815103e44b448892bf125617443d287810ea61f620c1c09d1ec2060c0a780371b8a1284492832302ee22bc45984cb113e4ce489683291d0e2e0cad5945d044a13e408a85e103aa14e41028f91298e31820c1c09d03063e4a0ffc34b0d060bec1118d9b1b3a001419e90d90fd202540a681ff1d810cf688e925b02d6059454980948447001417d833d04450e26ae9880b250a0a8c2f88807113e51949dd8aea844742ecafe822316fa3b4219ec2fb000a053404a84a1223a44b41538dea85f70cf417d843886f31784564434b8016001219ec2fb013a49f4742814d01250ca605e85e1027611ac47e8d2d158d0bee00284a1006a23ac0c8c29d0542430a002c191000a0fe20d6d5b9105d00161948191000a06b486f834b233e0cf477680330746469c89686e705560bea19ed0df233e00cc2508379012a05b419e4379a33e437c01984a109de5474896844320390d2e0c88005080606b6194819106f20e240d690d91d8236a42288094835b06441bc8329000a00cc25081ad012a55041c741ad835a00cc1d1834a871f0274250945911d50d2e232919d069646842ef912d0dce403a1c4c19121820ca41bc8191299244a4186912486f3541c194d11f03230e240c8829d0423))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac0b28095120e404202ec083004e4e1402e8005800a077c01340058106039c16f8027005a001410c827681cf009c0fe88092ba6039c89c82a12885039e041802700ce15a402b813e81070434013811101063764005408380ce0444002808302ea3b845c380d08107009c033811101ce4474041816b02ca02544838e9c81cf009c08890bb05423b4a033c0e72286009c08e81e10942556c04a80e701ee2d3c03340f7823a009c07b80e7013a22c44048331270903de01380f7023a0014250955b02410476073810d82223b52073c0f705be1a040138a91021a047407381a31cee07240e794752bde48920e7c2df004e2a44073815d00a6001445888b31012225499c95d30546011c14382990be2468a0e4ca912111068e07b811d021a001409082df004e2a4407381a3215a0bca0d1c005043222cc99c83b7039e5172073c027000a086407395a4823b043408e4121970e0252086c0f7004e2a440eb802701ee2a4408681712272009c07b87e9021f02545c38004821b009c3f4809515220b7c34081112b4a20244588b4f021a0c5c791410d804e021421e84a12b4a201ca538809116207242b5883f169e227c1f594a3099a1c8c3f480950222001402b82b1024204340874121800a0864339410f862e3c9207bc111004e128409080f7230646b477d82a11ca903de0908027034650740888005094205b40b88167012a3bbc88e8e1d203e019c0168311008e043ca3785c52272158c9a3861902620a645be935904c603da0d1c1a303c324b401341a3824204440138ee71df63bbc150808f101222c408884a10589048601381df0346020c01381e1024207a60b8913883c3009c02b813f03af009c00282190fd207820d1c083004e044476d81711da5066e12c86f2827f014c0138035010a001410c84a1087a12dc6d595fd1afe22bc391874303d2179444f81a30482066a08ec1111db5046e0b5911c822355840024083a4b6009a033c17102ce433c89b405d854244ba02ac2a12275009e013811d00b9009e08d802704761a0c08880830386001410c809d0796002c7e780670b9a04fc85640278476044404e808303860b2c08d805d000a086401380d1049a019a013c111013a020c0e182cb00ba15a40028219086a0edc74280830386001430c8219007a0a34235805900fe046421981d7192e14c429286651936324c31583870e321d4c013892700aa09d208dc11b04761a0c04181c3079602740888f848237044402e80830386000404e85db0aaa0b2c257811a8223017408e809d02223de209fc8b1115e22cc44a889f26720b22088c09d010604fc21a81f905be128425b88af113e22cc99c88b1112a04443598083000a086404e839f1a823a1209fc13f03f20b5c05f81110106070c000809d094212dc45893370dc63a146bf862b03de2d741988f971f5a19ac78b41ef800a089c6af874703dd07e604e811104d504fe088805d0ad2020c0028219013a04fc7d480bf084e0edc2eb83a68223001402e8497013a1864a1e8083038604640008361022207e42e6819503fe0764374939083ff07e40b08d2728f907e624b82310ab63434a3e41119a7a51f202ec08303860172033c0d100cd020e041809502220b7c340809d1a3a51d202dc46500b505d60028677069104460888683013a002c0808f78822304440028849000a086404e81e11ef104460418005012a02740ba8683046a04420c1c5df0f6a50e20bac08309620254002809d029205d408886770dbe571c03c8e8482eb076c9b48e948223002c6948d2b00f23a2a087c56528dd024e2a48826810702747c28083012a044416f8681012504064248004812704040ba811d094219b404e95ef116e243435d88b3267222bc44f88b1112a040421e85e1062e024c6bf95ab0c5a043c04380a318823e9c69c84c10aa600c4595945d2bc61c8c615410f813a57bc2f088b1112a4cdc729810f1656132c1448f371e8e4b541f0410f9a56043c79c4093817e3384749810f012505d60808005017e0b7c10c809d1d2a04741e68fa8820304042508005050e05d472980bf05be086404e843d062e3a146bf862f1f023dfc33681ad000625744b6894f1ef2578c32b85f9050a25c20bac66d1ca657bc45880050c3e012c05f8287013a10f42328133062e11544ae940f08f605d46bf862b04921994291875b0a562a349ad820882eb3a44adc8e928223020c04a800b013a3de4088811da79e0012088c09d00163de4002811d000a187c02581012bde22bc44f866d013a128421e8e852b5613e40c18f8f064a3cd40d2846508aa05d423d81111f21060eaf788af113e128404e80051d0a56ac27c861f0096060c25781b10221060e04e8101087a3dfc23295ef11624cdc33692c5226e05d64ce81ac823b11a4223411188ca177c8e28454820302747c140f5802e57a2064c67b02e9031633c96108107020c34180c5000a08640f040c5800a076c11d408381060252049c0a31d01020e19080f50009019e05f8e96804b02fc77b4013881a2e82002c09d000a004c7af4005804a004c0498073000900de232853e804b00dc01780530026024c0e18005013a12840338083004a04040c18b4f0b8a22c445788b3004e30b444a889f2672112cad58069122613f40fc4025813a03147c086e5018202742508f870b9657bc01283e70a5a) (ReplayFast.packedGroup 6 0x203440494a324e622c415b81e4810307e4026801b021e02042e883a323a1020601080f9006612c400d808118262034939829d04da1b7c0198677268e51ec237800f249a17c489f8d5b0efa15ec265939881031b7c33b917f231a124c040836b033d043e0fc804d003604262e284a3006604fc9a340f980363b5a026c0330d06052433b86e1009a03e40a881019ae6025207cc67709621b8434181490036054404a85d32aaa05b440692730102472c8e891ab02021e2c6bd90288103521c6ad85410e1d013633b86e100661a0c0a484a30b8a05441c680948073177c04040218382006c863868302920134ad082d9024a02dc25893870072043c24d80590cee1b7cae38aa901f235f4010404d83f21a0c0a4804d18260a744078845048a0422026c04d012a07fc3418149048a0782026c6770dbe0132100c0bf2241078600d80bf1f160804407884503c20422100d18b2b6a3e2a0ffc01b299244fa0fec5d70b9a480a0fcc01b1ef507be20e8e0e83cb17c463b41e1827e3dea0efd0c722620a6c89041d7854239f20e0c01b2299067e0b39012827f0a74890412f8d4a0d5496741118be2378207cc059007604ba026c03b096201649ca95c706ae464c9b7401b8036013416f8681079d029e14b80f8809b013400d86771966125c07c404d82220e8c053801b009a040637082d70372075a026c0052266362c0e080052266067c6ca801b0dc204fc403889f115202fc0ef84b119ba18ac16b95290f460784026805324823ad4789818f0201078600291331b2a04fc403915b113e129c22f41df803600149058f11094e014ca358cdc83af12b42b09529051e42520e0c497014e156c11840a7800a3df400d86e10cee070425695c7014e0014899819f210e0b7c340919b05ae337405f95290c5618cc3da83af000a04fc403880d113e49cc8ac90691db24584029881108bd0706053819f000a3df40029133210e006c3708677233612c466e80bf0c56070424986171ab60124a43943306aa130a0e0c005027e201c44f915b1db2129c575419f80360b7c34086e10cee05462588202827f574c048803321d9029e00d82df0d020a5a00dc0a7168e006a086c4971d1d03de0b48f3c814f001489183a3000a43248a0810d027e001433b801b0936029c1a380f71a6a09ec89984ad0656067c2a080051db249848b087fd0f16175462a40a7821a0e8c00d804109361b7c33b8d35038205fc60280a7096208c4ae385650ac605420e0c10d027e03dc00d800522661b7c33b827b22b6001403390c9228200140cf8ed904da49846cc87fd0be24ed41778fe6833f0014834411389621b5c16c811329d9054698c8fe725d20e0a097c35707ed03de911801b80360442010c6df0cee0cac07b876d0ee60084353410d803604340028ddb07ad049601c93db00b20d5c0e0410d800a34c412240fd890a22ac36c40e1a8fa091200dc01b024a0384ab081df01120912070c21900360494044878f0489006e0029123000a006c0f080e08037001476c80e10036014c00286830d6644cc15095d328ca4dd49958807101609a4391889f26722c24a2e846115d603f425394ca81c3006c09f80052a9e450200dc1ef0746001400d9141000a376c0028ed90262070c36f86770962001407086d70c56075c0298035011a4caca32880710161334138810c81c3014c01a86df0cee12c4ae380050d061acc16c82db2192186489981710542022ca5394a328ca201c40584cb099e098c134889f267204bc6dc81e51612038419f846106e64d6c43a410d913e4ce422f846128ba129c07e8f6680370e8c00d815081ab1b7c33b84b12b8e20b40fe8372803707bc341800500360cb40cf8cf91b0a014c086401b8112032c9b986df0cee12c4ae381ef000a006c6b680b10dae54a4206805f0c660dcc09b875b03f23b640eb800528ca4dd41c482630be2129c0f29104803702240659373000a0b6c8648ed920d2014c086833f06e610b4899805f01aa0a8420e801b152d07f63ad813704960cfcaf341f980c2005400e84b115861ee43da82d50e2213c41a180f081d3069407441ef874600148a0800503c3519c76c4125800a049489141df8d0633f40cf41d7854244ca0e7c1b3122904960928059000a232c8644125853a304c4078845021300ec02c83570dbe19dc25895c7057a04d423595150392245c14081090dae54a405a8647081a1bd42f1853c821301642358917238200ec1ab86df0cee12c4ae380a929da0424092820d0215042601982190076016436f86770962571c8e0846b2a2a245c131924d045217c419a81cf0dae54a405a825b081a04220e7c059122e00ec1ab80a929da03540928b77005214441be41c9807601641ab947700b254544168fe2838f0164146803d044e50b20d1cfe3285905d6002912282a300148a0414b8da253b43ad865e827f00148ac41218c6a41f208ec5c71f8504460028f7c821f02dc0a8410d806a05b4ada94a729460d944054101894e150c2e485aa81ef159c2f684c70051039e3b49469038e4ba429c409d86aa052c3cd4083803a054a033c29b2191017624d8396804f061c098804b092213d48e185e105fe4ffc1bb95d8800b040425095cf000a020c013809d24924e1402e8331000a019c013810f092e05ac0af91b9203d0176041802724920014033805d223a)) (q (ReplayFast.packedGroup 6 0x16a200dc00522c1004e041832a801f003c341801b0442029c01c86770dbe004c06d822701a900e607686770d06006c11080130dbe003c30680dd0d4a12c4ae380e1047a4ba4118812f01b6089c30c85df024600e407388f70c9257aa076c0130cee1b7c06d800f09621a0c00d82212b8e1864353847f0362089c258860d0bbe060c03c90250e2205cc1b9824b0682530410440dd8026003c341801b044219dc36f80db0962571c070861909a62d940d884b10bbe060c81292cf0496090a06dc4b105b60b8203cc50503c1004e36f86770962004c4d3800f0d06006c11080a70c3210cc217839107160e54a608b0506a21b7c33b84b10026269c007868300360884ae380e1014e10cc217838b0c320e441ca8393168e07940ed94c102aa01e405781ed04b501e60f9820280270374341801b04421b7c33b84b12b8e003c0538b47002601e4112952905b6071a009c0dd0962003c33b86830036088436f95c701c2076c0538b470c3203b40f2928702aa036c11287692b0a0a3c96780132b3a1a9411880e90acd036e00d868304421b7c33b84b12b8e038411180dd001e029c3068b470c3254a40e0809705b6032c05481f511ce043c352823106aa159c0d2815301b6092a087c00f01ba1b7c258952905b6239c0e08b470d06006c11080a7019619dcae380e10446025c0fa80a903ca18645b28b4102ae274c0b88ea701ee3ec401687008217178c56440ed81ba12c40f1800f0cee1a0c00d82210dbe571c07080a7168e1ca432281e50f360d543528c2881bb003c36f80dd096219dc341801b0442571c07680590026071a076c00f0dbe037414786770c32134c14c84b10d06006c11095c701c2076c0538b4702aa042c0d980cb021e088c8f881eb03ea14842978f6d09620d4405a801d002a03b2087c6770dbe003c30c86a708fe134c341801b044212c4ae380e1168e502c087823703d607d45b8815702a2087a085c4b12b8e1d6c0858259004208342f1816282171d6c25895c7044e032c0bc82330472197432386d7260e052c091810b022505e625895c70eb61d5c0bc86450a3614cc08941798962571c113935b0c1a198c36880b50de6007400a87b70e2204c426f80ed03ea08a465a40dd801e1b7c2698299096219dc341801b0442571c07081db168e03746698155a3ea3ee48e891fd1ae2480a06ec4b111ee191c36f952905b619dc00786190d4e11fc269868300360884ae380a7168e071c16d84b12b8e089c306875b0eae0dcc0aa80dd0a0e137c26441558962571c1b9805f0e221dec19c819f01ea4c9c057815502f2032a12dcac9159a1f2c568419f8762067a12cc4b122f503f624680fc81c30f5c070424d8baa1bda0c9d09d032508460bc861483c312bc1084017802e07820c1c55f030508ee1b1823a80f30d7c03c4249892e0f72062c6110189091e24b8e66848b1d1443b42418e8a379211dc36d06dd078e36f867703c505c610f817102d23cea11ac6fd0e0e1e6a104c8a50da20822114d1570447088c8a64225ab0a10342058d6c844717442e591f684430524722421f9f3240840b391b48437242c27f88ce842306c49f5420d812a426a104c5df287108167d081712391080e07a95c483cb079489841ff883e06a20f2d12105423dea0f0c4c503c1043e63f810e83c3042c2854021804207840f29239215107e62ae8aec804300841a290ae83cb173c2e390a683c3175c3f385cb216107466668ccb0f92329a0e0cabd159a1f3456841b3959e2b343e98abc835331e463183bf195d06960d28d5502a6158c3b68333060e03d20a8c1511906314c1e28c68833f0a3c64e843682a32dcc5ab83bf1691053e61a8c0d077e305a0a2c0351a9d04fe023824700461ec2092c1b71741043e899810f226d03de07b9132823b103420486d8821f44f42e591f081ef209407b8fba813b3eec08e8fbc812f333466487cd194d013e41e93608043051419b400f83820084007868302920f5a010c021009d020e3bc83ac8043006c0108ed70036453c04b801b001e1a0c0a480832262126c118855d047a150425886770dbe571c98c8fe70efa027469a8094813b09b40b785d30afe235c9b28bf0812f006c007868302920f3c89040838106515c00740838036008476b86770036003c258849b04621a0c0a483cf03be020c36f912104da02747f385f11b3244fa041c01b0d060524007849b0462008433b85650ac605ec18580831e0e3c2467b8ef102de1b7c98c8fe70efa095a041c00f02f60c2c24d82310ac6159400d868302920f3c0ef8541096219dc01786df2b8e043c98c943b1fce1df4092813f04da107404191f70b9a4e0a041c41d096205bc2e9857f11ae23649b2883d05d24f14161818f0166490404b8082827f462c8c6816f215a4f6418941258efa46d48d585d30b16132c1c1410f851e32741d6410983661ee42dd40f9808205fc8254081881a5612007c00f0381014620f85cb2705003e0a7800f009f006c863404d8c1e4e62007c00f0036453a007c1f90066008400d804d01f2020402b81090ba61744896826d18260a743f588bf28f6203c99585fd0bee003c0278845111613342ba857304520dec0e88815102e4b0c19d8e5900a2244420983a107bd042600d802103f2013407c80810212043c4338c12821f1b7c00d918d020206a48098e4302ce) (q (ReplayFast.packedGroup 6 0x5940028d41235604ec0b280051a82006c20f878901c200f4498801d0eb21e74102816081c3006c3c4841f1a8221f416080e11876568c3ce40e18582051c61d8c2319564a5c99680e082cb35048a0416182c22b3a06ec0dd187905866728b9082af3e7456741558a92150c81c414b800a4482001c16d0b9a128ca0d955104ae1a2400141478582572c54c412f800a453a08ed161001300148a94003800600240d641198dae047495c4111857630e2081c023002d03a6288865e81c71d2c3a3865e80ab0e8c012c02522b602b4071948100ea02b402a80e301d204642198025226e401c0b0818b16cd038e07485d700aa0442056c02522b60094074800f22da44dc8a28f8102d6038a02ac05505ea00948ad8025015a44dc081816b000a3eca094c0312bc5040e01280ad001e01540819137025e175c2108129226e3f3c01a816b02aa022a097c4210bae3e9c8f281c5117220f40a34103804a01d40078095226e040c8b6812902d605847a041299f02038e01a80e282073e9c8f2941f01c600b405f8efc80ab0f6402a40fb812a42a202ac02522b603a402a80750bc60084012800f22da129489b8421020604a47e28d390f16332c943816f17021ea42108ca7000a0714564831511720c3c17e8541107a2fd4624821102860774127835d06ea03ec2858503197d04a60b59551006a4512074c075004a41b202ac0750bc6008401289d3031a2e02012c075004a0154097814b01d210cc08c9133092e003cab1915f0f4e055c89140e981d2052c097849700aa009403a800f02e61e9c0b2913308660464094815702ea3e320abccb10f821f0c3f6815682eb44cc0b58119092e003c0ba87ed25f21a5c3534175886606045b64129892e003c0948cb082cb009403a8055025e052c07481731efa12ac3d3912302ca400a0b9c00f1f82003c8cc8171208e10942e781730532574c40686e9028e44ca0b9c425226610cc1508c2282e31d049698c0a82cb173c3a0854f032a5514419414b825e0bd40a54155901a1ba40a3c1471c1d052e0978075004a0154074800f2266052c068914c829710842e78fc102d6569440686e91c1e063c0ca939b208d04be02a802500ea178c00791330842173c09787a7020503a6012914080ab01d4834802580ea003c01282df00aa02b4212800502961e9c07485e3086632c43e195dd177e39740ca900082970094056800500aa172c007814b215a22e441e91bb29d2520481e4153865613dca48414b804a02b416f85cb022301d42f18110815b01d404a4055804a172c03a80ad012a00140b190ad116222dc404889511b60154687877d1ef6125c01a95d32b4a0a640ae86a91ace324202ad0ad11622024002800f1f6e0154ae940ad80ea003c2f18095215a03a445887a7101245247c295b522cd009603a80ad004a418424b800f22561e9c88e8433023232c43e087c30fda4be409483590d4e54240a54025815a0bd4012811a829710840d440e98b9603a208dc0051ef502b601285cb00ea003c2f180ad012a04462198119194d02b62e58095015a1e9c074cccd02061f043e18dbb0f764be42108417081a321c3ae91f1179206540e59331000a2c1c43f851f0a56232465f8501197902b62e5814b013b02ec56440258946172c03a800f013a02b401a802501d2025408d80e281d300d40744025806a172c00780bf004a034404a8ee501c605ac77881112041009601a84a320e255440b5815f004a409c088c111070102b60568151800a45fa056c4a30b9601d400780bf015a034404a84b9116220248d58ef902d64922056d0971e0200b4056955081d3420408d9550815b05ac8d8409d8b9601d400785e3013a1e9c66681030f821f0c3dd92f919420da41b383e5081a321c3848707199631245e483270772025428586370846065c0ca8cbf198a328c3a282531d49027625185cb00ea003c04e80350946172c838955102da459a04ed097230e477c05f816d1e0200b4aa8407580ea456c03a800522a101d603a8907013901d6056817302aa10ec04e815100ea02b425587a7006a003c24b91330542054c20f80852006153c0b28091100e20fc33580e90f821f0c6dd8157a5f20d640ff95090d4d03a6899900302ca05c204ec075015a44cc20f815702a20b7c3d3800f02ea05ec7dd809d0a8631443c58941276a39bc2bd815d099603a409880ef080e09cc65841758f4e456489985c718a225049da8e6f1a6a03da0abc075015a055489982a102ad05c65c98cb103e62b4203ac075015a448a03ac171170e01d20b8c0ad02e205ce69a8f7c82e302b40aa912322662e1c8cd81579cfa45620aad141015b058c0a885cb001e05543f692f9015a039c2558031000a578c2f88fe70d520a649a48f7a82ab058c0a885cb0f4e055c0aa80e682af12ac01881571b55058e002913e82af070c6668cbb0a5e14b428a8b1519aa330c13092e3058d02b605e80ac82ab02f45684153825230f2056c7c1194206bc0564151822604ba0a5c0051f6d04be007915e8227003c087c00522a9040e6668dbb194d03b6999927507fd039e0028ed681c303845a08c0f077a3062070c0e107a20f0462d40e196b20eec5a940dd8f9a308a04bc09701ba1f5c3e78cd481bb025c65887cb19590356239846f0205029e0ba91208037006c8ab4083a266001489840398a2e) (ReplayFast.packedGroup 6 0xc05f95a3202501d6028800f0d0605240ea807500b600ac0028003094a07f48e6956121f501d60028003017e01443418149001e07548c6405b8006488c08d405180063504004404b800201d2004c1630003012c007800522a6000c004803d0002012c04a8157000a016c028807b0126558487c40938006002401e80010096055c002809500b6014403d8e4d1826202445890ad039247da03dcdd703ed016e0a580099092051c02d809502ae012c0078005255e002202dc00300b6012e0018f4f000a453c00194c9000a012c00180bf007a041404a9191240a014403d8fb680a30a94004404b800a000ca648003017e129401e809500a20794a0d804a80a3000c05f8059016e49ec0c982b88097000c01e80951f163e6439e8fb4805702540a680028013174c4338c468007039c001811b2a1e00aa001c02d0056012c232800900060144152808d101222c44079355000a024c91685f10c16186c34a868f0efa11c425c80c703fa0832063c49109ce178403785911baa4bc2049c00900060144152808d101222c400280930012000c02886ed237e47da049c00523fa2d3c901404b80562124015800900060144152802d011a203c9b280050096024c10680c721fe30442129208818f002400180510056012c0498005041a1194152802d011a2024458880f26ca4d54259935723fa43e42128c10812711944a2880f26aa024c25981830362177c85c802d000a031c16188a5002a018408094df01e611fc0e781228203392c3768e5681e7007c00a846517460e94305893c818f00b400284d721f21bb4880409388ca001487f84d70586229400a809323f61244a564093805a00143769208809701440048003054a012c0154051800a3b5c002915300a20024a2b816280a300ac0ed81130012000c0028f7b000a431c252829d1ca900ae0b18009800a3b5c028802b001101460028ed70226031c004809301e6014404a8ceb02010146002800f0236042c8dd800f0312527c002810b21fe09b414d920900a22f64900410b8312527c00282df006212946d584cb24f2077c89890c722a2455c136805081e7002406380f3000a003c8aa849b000a1294af78129116217c4085949f056a05748a7812f01f24002097c43b020a0592085c095020357bc45b9365000a44c40d090c681e734d4063c00501263dea056c2550de5024e0048005001e455400282df0062289c04481e4809f1b8c6994009800a448400484050012000c340804f24ee001422286e5015a455a027c0050006454c0028a911ef50026027810101760874004404f82021a04049812f01e6041402780bb0dc6042a027d2f700be005400e8943031e001405d952d037e453c9b982d70dc60c041b99231063e0e2c2088105012a21b407580f102ba132c02781d88127000c08080c7012605ac0ba9521021e10ec19295ef11624ed40bf80051fb6174c0aa83ed204105d60018101018e024c0b5810f261257bc86188b1276a414459e90cc82d710ec0ba8d19000a05aa049c0c70202000c3408181000a02ec9738093055e4554002843b064a35840bc40938316402c0c58005237643fc937889924e6024c2e99070831710ec19293091fd50606080800301761a040ba82af000a39348b3817980621294af78129116617c499c82831b2e4f9a0bad1672612432a063c1011a921a040018101062e05d40bd8031018e0a640bc95ff169e17ec45890c3266e1e3469790d082f305e482793091fe905e6002843b064a48020bac17b000a10ec0b5d163206e021c2a78c4122cd05969da854926fe0dfa080c68102ca000c08d816b01e604020b5c00f152245920b2c16500061a0408d812f02d600148aa84a52ab602543728445062e02b4681800502ea059c81f4175ab4a20244588b4f22dd05ae0979171094a556c8378005062e47fc5a788b1101207a4ad2416580062a4421d80051f623edc0ce8325012a340c79d40378eb600da025c6f10095031e02080c71b99054627a84911545000e0b18003028f541c097404b84ba4e12022c04b2bb2189c28784548007052c0738163008a000a096c7770259035618283090735004e1d687770025011602280d508ca00144208b8f1f7217c48b540d5894a00b4aa08045012a21243368005005a012409884ef10824d642f89531055644040a88ff0808b0e8c0044003821e058c001816502d6035404a80050d02051c16b86e30602011479d8fb90f0e4ea446b927326aa22d499084710de21a320a3c00505ae12c43718301008a3ecc0dc8581016a00540ba8ba309da137436c93230dad03563408095000a0b5c3718301008a03547dc878704ad035616b86e3060201140b78f988007058c0b2809502d6000c04a8105005a05b406a80050d02051caab880d24e640fc049913c82eb0c04232801d002a52bc5d184570db21ed49fb4147828e06e4901414785ae1b8c180814682e74fdc420416b800a003c8a94165821e058634080f282af543c08d415182ce03562e8878701a9051e9018049108212b47118ba3051e52fa09dc2b301f104b63bc832a81c305448c040bd82c6450203ac005239100f601e8059017a00ec0968c14807b00f4a64803d0036525c03a403da6d200f2061d4d9101d00f617c803d27b6006c0618165000a1e740ab8acf0f1246d201ec03d1a8205440b2403d85f2)))) (q (q (ReplayFast.packedGroup 6 0x214072925102ea530c04a94a328ba112406781f6802f020c03b801700ce0a6415a803e80cf01dc0348d35010606042a4800f0236515c05e8209083a10ec24d806700fa04bc0ca84ab0b924f1441a883b10664ed4411837f26ca22a42bf93b70b560f0c133407d83fa062c25780c91586188c2a48087001e046c00b843b028e006c25480530f1617542bf816511a222844a0883f08be1ad41264067802e019c01fc05b04da00fc0a340778082346c0534075804a006a034c069093612bc0dd4069a902052409d80a702fe527c02d817b02fe126c0418c0501560d4c2a08129083a05bc05b814b01f20a64136812f0b920bc442c885d276a1ba42be81fb03b9017620580b2807f00bc029803e80b3014c018803f883a216c034403d89e2137c3118711046a1a9a01dc017010500ce13282e8802f052c00b956100b5005e01984eb002e052a01ad507017900ce0a4814b006602fc10c9223056d00ce00b84ef017a350402e8003017e005c27780bd1a820174019816f09960512019ce250536001200bd223002e02fc01e805900c60904019815d010601d40a4818d026a00ec06b80f1066a00fc15080bd025200d4ad2841d101e20341a7936511161ba41ce83e327461e14097839d083a0a840c6814102ba17240f781dd031e06640cb8d890752121443f80b510320b0c08f838505d101d61209223002e07f405e80031a821f8c0c0807524ee04ba03ac0bf007a04a40b8801a807f488c0014033802e02f49118003007e05240418241054200d40198091101e222c09a80ef066a01d420e83e30f16006a03ac0bf047500fe6a094b701b2033449a805900760d5c91180bf007a125c094818b0006060401a81bd025e12bc2aa8152806702fc01e820c8053001448e8200802f4b847a7803f002e00a459f935108ce114c97e847b0902119c05f803d1b8e17c403b8149000600cc03a868500f900ce019808d101e078c9aa94f3023501f60f294f3005501de3d6803f00b252fc054810704de01f2014c017081a1d2409587ad1fc6119c04f4017807e016405f8017167e119c22992fd08f611fc05a802900fe095412f88ad00ee16e428f86e70ccd01de00b803f08ce114c014805908f602d459f92fd00fe0954456825f0a6201dc333407f817e11ec02c80b508fe003416e840b284e170428b86e70036371c15d80dd022101de05f86e6805300fc05f8f4f002e119c59f92fd1b8e0aec37380bf007a178c0108c30802f4d44a2d80bf001e0aec6e3805924820b6410b846700b200fc014807724820b645d0812b1e9e1eb4229807f08fe005c49981a2802f016425880af24822e8405f803d0c961b346b184e50b7a005c010859f186e30cc61087cd038901de02c924105b212c40578ba102561eb401f807708a6115c240829506e609be32795c682573d3c05f803d00b24d44233812b115a194c31284670256142429d41119b8e0442120c0bf014d07de44f84cf099a10ec0fb802b0ce612a45c486ef107e48d43168547048109ae0ce811284cf1adc176408f854a023a130d50f017909762af87710655092e46888fb271634946f1404d89de0132047c08f249e3eba075c0eb049603c2124c249292107fe3a1874508c607fa12dc465090e1204a6f84530ee2501a12cc4dd27c501be23284910bc248b427385f10c16186c03793d30d2507d604181a583c60ab4001407180e20812087c1f50402067410140d381f60694069810e84af0a8459d42538f6a048616f831d08ca1b8c9fb825302425032129c2df063a1b8c91893f71cc5093e2b08c64841b08340414127824e04dca5e82d12719092e0ae84cb0899090e3c6879d1721050e46c883d028508ee01e812883971e243c681ca84731bfc87e40c7807a031a11bc6ff282908ce2ad832a82330c0408c40458e9a011202ac59d00a901e62ae807884630d6c11d42298ac6106a112c4650749088e25782d481333f7404c422182ce024210fcc73114103de0f182070179000600080f680cf0004033421d80020d32108c001127d08360008d9484130004843420580024862101c0011f8108060008fbe83ff000472341fd8002376a0fbc0011b5d07d60008f5483db00047e141eb800239a20f4c0010bb10796000910683c700048ae41e18002484a0efc0012331076e000919483b300047dd41cf800248320e5c00124210726000920a838f00047de41c58002485a0e0c00123a906ce00091c6835f00048e941ad800247620d4c00123ad0696000921483430004907419f800248720c9c001232d062e0008dde8313000481541818002400a0bcc001208d05d60008ff282d700048204163800241220abc0012069055600090148297000476c4149800245620a3c001229904be000915a82530004834411b8002457a089c00123e5043e00091ee8217000487b4105800247b2080c001231103ce0008e4881cf00048fa40c780023ba204ac00121d9024e00090d680f7000488540758002415a02dc001219101460009102809700047b4402b80024422004c0011f4500160008f8c80073df4000c051001e043c02d8001006a12940159541000a00248a740018056016c03a80050012000c25280010096174c8e6956121d501d600282010005002602d802b00ea173400284a5000600248e69561218d002602d802b001200d403a8873000a) (q (ReplayFast.packedGroup 6 0x2a440f6408f85be1a04993837307f6362441c407186b20e2c3ce8083002601c202ec2df0d020b5c37183010962003c94792c1080209f402e80a5071612740418069061201c60d2814e80d30b5c371830106360c0c15f405f80720b7c34080690176011425882d70dc60c0497b80a126e601e456c80fd003a1e7425f808300be4b04052809b02b1017e25880210bc61b6424080951565013606880e6807302a401085e3017e052c01c81c901f6071404e81c7005a555c0b6880d24e6034c00781e10f0e1b3c2c18a9108ea132c05e813327624dea01cc01b007e00e401085e305be1a0402a804d012e47c497c82392b0a1da404683690e6239ca026c055007e0b7c3408757015a4b0402687bb0f7e02340db870d01bd013653992c10eb600fc01085e30aca1dc402f92b700ba0134038808f0f0e02ec565408f80e20854047819d015501763b882df0d0212c49f887b70c6a0172047c4650c8a02f49f8808f021d02b62f1805500421e740e8403980720b3c16982df0d0202b406880f3297902b601c82d7023500e601c80a98dc60116022811a807300fc00d80af015200e406980ad01a2046a057c0210bc647c404b92f9001e1e72056c21501ce015404f40ab8042178c0d08205033e1e1c65b40a98a56147c114803f05be1a042588757278e023436c87b7024d027e1358070811f2a44038408d8e224f1c31993f080f30d741b481b50de501ce10a8071033a046a02fc1b526e1017699386f2809b06840688104807f03cc06883ef03d500e601c80bb05be1a0418f9231036e00fc059404581a2051a01cc0bb007200fe23d8c04807b038c2f9403980be06d40574029805a074a00fc1b90ac20eb40ad400d86aa49b2004c01f036212bc0068073001202e43af890128810026001801f023601cc05380090542020a004c0290072525c0a59385003e01cc004803d017a00fc0a3843b10164a14403802d010a12a42b784488087519c02d403d805202f401e80290072525c0a59385003e01cc004803f80ae051c238880b250a201c44f802d00a6112ca33844903fe401201ec01b001a1e8c01c8029292e052c0429385017a10ec4059285101e236c4868807005a051c2549465089220fc35f82e50ad61f7a004c00b038206b40d480e100120a943c3866d19bd00a600f803900e612bc006803f0ee2157ca43803d292e052c0148003005a0234407935503c6006c8c7811a807f003403c874903fa05ca01cc00d0e92007c257803902921554acc87710f7a579400a84910aaa12bcacc81fd00f2139ca1f8249275a116201ec01f095e02e424a825d00b900e60d88039007a07642ef80b901fd00f60d884af275e000a01cc039007a01cc0ed403d807e007c2aa85dd26c613e403981df0202038401e800a807f07f418b80c6807300e40a4403d892e087c377403985be0434055400d803e525c0d8859b0296177ca138d0b007a00e40ec81a1020a00b400681af007e519c045804300a100360d8801f0bbe01cc00686e72872157c85c807903fa013201cc01f0bbe50e42af81fd036242e403c8073001a1b9c026803d0362007c2ef942700e600343738d0b0d0616ec27c8761292e052c022811302f2080c0d48053005a00e46e588071016227c99c9285006101160d885df284e342c001803d0bbe1d84a4b814b008a06240ab9467007e05d402195a4808b525c0a5802d1b96051c01fc807113e525c0a581b10bbe16ec27c86ee801b003401ec073014d003600f859b0362177c2dd94390abe1234a1390b900e601e4a4b814b03fa0034089803d008a06a400581cd03f21a9c35582030532519497492cf04c604fa01ec01f0bbe00340d88113284e525c0a5802b0072342c1014039a8ce530c0d4400d803e166c0d885df287215043b09427292e052c006809f04da042c02881750072012c01681671b96201c4059339250a00fa01cc5df0362509c685400d803e166c0d885df0b7650e42af942700e601e40fe84af008a00f405c81cd0ebe5104005879d001a06b401c8cd2807b010c2cd85df2872157c0d885bb00f2509c0fe8045091a42e4039808f03f200f435392cf15c21e6c3948047026203c400e954b03e602b201ec0430b36177ca1c855f036216ec03c942703fa011424690b900e604c404781f9007a084c353408f801606bc00481ad03821e1c04740438b36177c0d894270ec2057400080b90085027e2cd81b10bbe16ec28494390abe42e4039949703fa12bc0e1859d0152127c04f8399072202b604b801a81532e6c5fa8c03015230049678be7016a07a447189232a0602b205ac7cb015b3bd45ff40a98f8e09e447081e8813f02b41b9403180621bbc23093890892112c128934a803f07f42ef809f0f6a06c485c80b5015201e400f409f836242e405a80a92872157c2ae801f813e007a05ac00f2a5a02ae00580bc815354b4007800b017a06c42ef90b9030601e40fe93f7015100a660e8028815306c403c818303fa177c85c9477114a0b6409180a9095e1194a6f822508ae11fca1386330b723c2c07440a98bbe42e400c93f7047e089204fc05f002a00740d885df217212bc09e809f03fa066a04fc5df0f720424a13851d28d9007e00f801527ee2e8c49e8224812b0fec009407f837e355a02ec7bd037e017203ec5431fba092a033c137154100fe21e802d00a6) (ReplayFast.packedGroup 6 0x2034939880f108a0aac0a6814b005a00240068007022a0cd46db803700420094000802302ce4e9201bc2ab249a083cabf880f108a001c0a6814b005a00349b293550d2a304417581cb0d860fa440082cc80030004896400b8002002a017c001019500a600081de804b00040ed40238002064a010c00102a9005600080a680270004049400580020012006c80f045a202a000c00d00720002008c21d0392153c0b54001800200441d181e28023003400480110dca01d2008c00d01ee0092000c001087a051a000c011002600040a38181001a009434180f72a0e153c012808509de210409985f100f600ac02893bf271500060068025040e004405f814b005a004c155800102ae044c0d9866d08ca028c9ae880704420412000c025055600341038011002602fc0a5800102f206a42a795070342067c0b385c70029000601282ab0432003410380c1017e052c01680130cda00040c4820b082a06bc4038220800319b401280850026000442095070be205ac0b1923511f64e2a000c025001a0b7c34080bf029600b40448013082a23ec403806f0002024200ac787005100460068009025d0036094800d00260602006c00d001e0112006c1e3008a008c02d802502be02fc0a5802d0116201c928802f037a004440686e9101e21141558015017a0124277800d017e052c012802d1082541c2f8822f066a00840f8402f801a005405e80bf029600940af802d01162034939950703924ea40e24023802a006642480bc802b2a44012400d8dc600fc16f868105ae00bc00680db27e218d4111400d85be1a0401f802f00320b5c0078015044605dc0308227269a18d4011800d295e08dc78d400d85ae00fc16f8681005e0054111863502ee19f433f8481003202f400784af004a004c38887570cc217c439a800d1522528ca1f8db4802b19f433f848d05be1a0401f802f003200f416b84af00261ee4a3b81bf003a005448a85c10bb6358c28285150a2e1c4401b8669061e0ec42074037817a00942f8873701d5006600c947701b600545d1401985ae12bc11181770de60db4030934d023200645d1402f807e0b7c340835d06b21d6c148802f006e1194333940d0c66013201bc02f09960a4416b803706320a64012932b017900be14882d7006e0c6414c803f05be1a040078025011200bc05e95d310164a1415185f100ce0afa017c75b06b20d742578465281a186c020802f174622149e3404186b20d743da8ac3024100de148875b06b20d7416f8681007e12bc436804108ca199ca0686330c36013401b853b0a0a16b49e3802e809b50d4227823c808300940448013042202f402084cb294d010601e830906b221b41c5875b0082007400a80f080830b5c9208889004a022400781f5002603bc0c685db15d2006a01ec03f05be1a0416b800f095e009404480131afa01fc1188ba70446007418d804f05220a641c58211057e01a4a6080bd0be23a8c26586bc80730b7c0b0402f85ae1b62012c039015200940f1804100b6051c0018039007a002409784a7002606042a78087087a02fc0a5802f017619b400d804d017a17ec637404d801204bc24a929308ca01f40a440418072000c6a480a8807b1b8c08d4039802606040128003007201049c7814900720614020938f0106078c0b48242807301140f180130176020c4a1818f0036060401c9281029100e609481432751009616f80770005007e07680828027340c00f80130dca00f2009c01f0072004c16f8681004a00f608d801f042a004c0689481013d00960ea954f004900e6026819e803f1b8c16b84b10026156c00f803900aa1b6433f800f007a4eb4916403d8dc60b5c009855b003e00e402a84b10db219fc00780bd275a004c16b86e30602156c00f803900aa1b5431984b10db219fc16f8681185e01e40388d6b036e48c431a932700ba19ac3be81a7001e00f402f84bf0726020c3cc8af30a1614e42c2801d01ea2e9c0d2806b1522410c025405f85ae1b8c18082df0d0212c403c80130ab601c46b581b72462007c01c80550daa18d4993805d0db219fc02f804f063214bc28a80d509b61ccc0464071802600e454a805f11ce161400e812480bf004c0d386e3003e156c16b803900aa017425886d90cfe0c0400782df0d02025c04d8af320c602f202ec6e305ae12c4009855b003e00e402a86d90cfe003c7cd4055a58202046b54039803e0b7c34082d70dc60c0425880790026156c02a803900ba120436c93f1258218d431d86451ad606dc01e405d85ae1b8c02a8039060212c400982df0d0208cc33f867d00ba0b5c371830100260b7c34085170eae136c04640558026069c007809b02a202f201cc01f0962004c02a8039046619fc9eb8e0500250176617904c8073007c16b86e30962004c24080390db10156371801319a600e69608e04803f0b5c00984b10ab606e42ed93ab03ce24543da801d003d004e00984af03721584022800f05ae1b8c4a192410b02007401c80bd093a04b404a809b003e1ee412785c10f3a145c669403983720b5c920801505be1a042b084af26ce01e4371825904b61b6406d82528027004c01c86e501a6015400d40398026017c039401380be00e401085e305be1a04258800f05ae1b8c180807901fa017436a86d90c6a12040478359071601c43ce8083002657b4559409b823a))) (q (ReplayFast.packedGroup 4 0xcd420e82a1111a0f8c1a795ab15d61d942f282448023541c004c849017a00240088149001618643418057000204a401d8219005a0214029816d2aaa528ca53880f100e202c40684cb099a222c44f9339250a1ba49c4945d0062098c1388269022a045c3a295eb01060cd420e82a107c60d3c2f38573246a086c9e2401184320004094803b005a0094014816d2aaa12a4403880b113e4ce442480bd0016528ca53938928ba2bac3418cd68013003c00580188003002400c800080130024008800b1a6a000c0418015029204bc0eb801a8023000400f80110179007e54480268023061c00080470012002c27585e1026201b43ac8c2504564ffc17f82470206514c06240018002004405e800b092e061c00484eb0bc204c448c88030b2606aca63929c8023541c000c015002200040a6814b0027010c05e4011800200440098d350005004e00581c080230004341800b017900060a6814b00124f540008005038e012c0ec826d0746080414f84ef108204c42f881ed282e04e447f815d108637bc0774001801200041d181cf03c2079400f811c800302140a6814b0012210494885f10022003404c814d02960004006c01300a201ec4a282a501850006024814d02960024abf880d24e6003413680250002008c94887870b8e35ec010400daafe) (q (ReplayFast.packedGroup 3 0xe8c42081e50be20032003c001025200ec029802d002a09b4609880b2672019408a880f108a4d9414e804900c6022401794c309de210423d85f1000e0cd4078801d01620b0c019400f800204a40048015006a15a401d802d010a10f4005805728ce003c01584a90032201c405889f26724a1457595ab28ba112415185e5022e1c8c0084019807606449c24011a99605f4122400980220024007800b0069004600081290076005400882570105004600a8001002202f40058057025200ec0048569008e00b4044880f100e202c445889f26724a149c4945d08920a8c1318115099617c43918d6f297257ac04192770422) (ReplayFast.packedGroup 2 0x147000e0004002807700160982000c0012a1e000a000c001025200ec05e800904da020c14d80588013000405e800b0252016c0048003002e0522004c0bd001633ac001c003000f0004094803b00120054009800f00120004094803b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37464 : (runProg 6 (evenMask 217) (s37464,get4 s37464 0) p37464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h56 h71 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u1 Z3 1)⟩,⟨Z824,Z4444,(R Z7789 u99 99),Z824⟩,⟨(R u91 Z1586 91),(R Z5413 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u52 52),Z6456,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z192,Z3594,Z7432,Z192⟩,⟨(R u116 Z1025 116),Z4724,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1892 101),(R Z5669 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2748 u85 85),Z6715,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u27 Z528 27),Z3814,(R (R Z7538 u99 99) u128 128),(R u27 Z528 27)⟩,⟨Z1237,Z5000,Z1237,Z1237⟩,⟨(R Z2194 u44 44),Z6010,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2934 121),Z6846,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4084 u36 36),(R Z7644 u104 104),(R u74 Z704 74)⟩,⟨(R u27 Z1400 27),(R Z5174 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),(R Z6316 u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3161,(R (R Z6966 u21 21) u85 85),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,(R (R Z7344 u94 94) u99 99),(R u65 Z27 65)⟩,⟨Z894,Z4528,Z7835,Z894⟩,⟨Z1622,Z5457,Z1622,Z1622⟩,⟨Z2584,(R Z6509 u94 94),Z2584,Z2584⟩⟩,⟨⟨(R Z296 u69 69),Z3644,(R Z7458 u99 99),(R Z296 u69 69)⟩,⟨Z1109,(R Z4820 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1959 37),Z5725,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2795,Z6769,Z2795,Z2795⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3859,(R (R (R Z7569 u21 21) u85 85) u99 99),(R (R Z591 u10 10) u44 44)⟩,⟨Z1253,Z5068,Z1253,Z1253⟩,⟨(R u108 Z2260 108),Z6055,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2953 57),(R Z6873 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z750 u7 7),Z4180,Z7679,(R Z750 u7 7)⟩,⟨Z1451,Z5215,Z1451,Z1451⟩,⟨Z2389,(R Z6357 u94 94),Z2389,Z2389⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6992 u99 99),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3489,(R Z7371 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z930,(R Z4584 u36 36),Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5521,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2679 116),Z6564,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u71 Z387 71),Z3713,(R (R Z7489 u21 21) u85 85),(R u71 Z387 71)⟩,⟨(R Z1147 u94 94),(R Z4857 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u57 Z2076 57),Z5829,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2833,Z6794,Z2833,Z2833⟩⟩,⟨⟨Z618,Z3888,(R (R (R Z7589 u21 21) u85 85) u104 104),Z618⟩,⟨Z1348,(R Z5098 u56 56),Z1348,Z1348⟩,⟨Z2276,Z6090,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6927,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z773,Z4280,(R Z7718 u94 94),Z773⟩,⟨Z1508,Z5265,Z1508,Z1508⟩,⟨Z2434,(R Z6400 u128 128),Z2434,Z2434⟩,⟨(R Z3262 u128 128),(R Z7014 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3551,(R (R Z7411 u21 21) u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨Z985,(R Z4657 u56 56),Z985,Z985⟩,⟨(R Z1789 u36 36),Z5601,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2695 116),(R Z6618 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3758,(R Z7512 u94 94),(R u74 Z491 74)⟩,⟨Z1202,Z4945,Z1202,Z1202⟩,⟨Z2148,Z5956,Z2148,Z2148⟩,⟨Z2889,(R (R Z6816 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z674,(R Z4016 u8 8),(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z674⟩,⟨(R u91 Z1383 91),Z5140,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R Z6260 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),Z6947,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z806,Z4348,(R Z7758 u128 128),Z806⟩,⟨Z1525,Z5337,Z1525,Z1525⟩,⟨(R u108 Z2474 108),(R (R Z6425 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R Z3289 u56 56),Z7297,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R (R Z7329 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z828,Z4464,(R (R Z7796 u99 99) u128 128),Z828⟩,⟨(R u91 Z1596 91),Z5432,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2568 116),Z6469,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z247,Z3602,(R Z7441 u94 94),Z247⟩,⟨Z1029,(R Z4784 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1898 101),Z5693,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2762,(R Z6720 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z550 91),Z3820,(R Z7544 u104 104),(R u91 Z550 91)⟩,⟨Z1241,Z5039,Z1241,Z1241⟩,⟨(R u108 Z2203 108),(R Z6028 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2940 121),(R Z6851 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,Z4116,(R (R Z7652 u99 99) u104 104),Z712⟩,⟨(R u27 Z1404 27),Z5180,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,Z6325,Z2368,Z2368⟩,⟨Z3173,Z6972,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3456,(R Z7353 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z904,(R Z4540 u56 56),(R Z7852 u128 128),Z904⟩,⟨Z1640,(R (R Z5469 u36 36) u56 56),Z1640,Z1640⟩,⟨Z2592,(R Z6534 u99 99),Z2592,Z2592⟩⟩,⟨⟨(R u71 Z334 71),Z3661,(R Z7463 u104 104),(R u71 Z334 71)⟩,⟨Z1113,(R Z4826 u8 8),Z1113,Z1113⟩,⟨(R u37 Z1970 37),Z5735,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2801,Z6777,Z2801,Z2801⟩⟩,⟨⟨Z596,Z3863,(R (R Z7575 u21 21) u85 85),Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5075,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2264 108),Z6062,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2973 121),Z6881,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z754,Z4212,(R Z7686 u128 128),Z754⟩,⟨(R Z1473 u21 21),Z5240,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2404,(R Z6366 u99 99),Z2404,Z2404⟩,⟨Z3220,Z6998,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3509,(R (R Z7376 u104 104) u128 128),(R u74 (R u65 Z70 65) 74)⟩,⟨Z934,(R Z4608 u56 56),Z934,Z934⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5568 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2683 116),(R (R Z6572 u99 99) u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z396,Z3719,(R (R (R Z7493 u21 21) u85 85) u104 104),Z396⟩,⟨(R Z1170 u21 21),(R (R Z4885 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2112,(R Z5847 u56 56),Z2112,Z2112⟩,⟨Z2839,Z6800,Z2839,Z2839⟩⟩,⟨⟨Z642,(R Z3976 u8 8),(R (R Z7595 u21 21) u85 85),Z642⟩,⟨(R u27 Z1362 27),(R Z5117 u36 36),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2285 37),Z6094,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6932,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4296,(R Z7735 u99 99),Z781⟩,⟨Z1512,(R Z5294 u56 56),Z1512,Z1512⟩,⟨Z2439,(R (R (R Z6405 u21 21) u85 85) u94 94),Z2439,Z2439⟩,⟨Z3268,Z7025,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3568,(R (R (R Z7415 u21 21) u85 85) u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z995,Z4672,Z995,Z995⟩,⟨(R u116 Z1860 116),(R Z5615 u36 36),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2699 116),(R Z6624 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3775,(R Z7520 u94 94),(R u74 Z504 74)⟩,⟨(R Z1222 u8 8),Z4967,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2155 108),(R (R Z5977 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2914 57),(R Z6821 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z681,(R Z4028 u8 8),(R (R (R Z7622 u21 21) u85 85) u128 128),Z681⟩,⟨(R u91 Z1388 91),Z5145,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z6270,Z2329,Z2329⟩,⟨(R u121 Z3132 121),(R Z6951 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z811,Z4368,Z7766,Z811⟩,⟨(R u27 Z1558 27),Z5349,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R (R Z6430 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3321,(R Z7306 u128 128),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7333,(R u1 Z15 1)⟩,⟨(R Z852 u21 21),Z4488,(R (R Z7807 u104 104) u128 128),(R Z852 u21 21)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨Z2574,Z6476,Z2574,Z2574⟩⟩,⟨⟨(R Z272 u38 38),Z3620,Z7447,(R Z272 u38 38)⟩,⟨(R u116 Z1033 116),(R Z4799 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1936 101),(R Z5704 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6725,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3833,(R Z7556 u128 128),(R u91 Z558 91)⟩,⟨Z1245,Z5048,Z1245,Z1245⟩,⟨(R u108 Z2252 108),Z6045,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2945 121),(R Z6857 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z725,Z4144,(R Z7658 u99 99),Z725⟩,⟨(R u91 Z1425 91),(R Z5188 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,Z6341,Z2376,Z2376⟩,⟨Z3183,Z6977,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7359,(R u1 Z39 1)⟩,⟨Z909,(R Z4556 u36 36),Z909,Z909⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5490 u56 56),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2616 u52 52),Z6546,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3690,Z7474,(R u71 (R Z349 u69 69) 71)⟩,⟨Z1134,(R Z4838 u8 8),Z1134,Z1134⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5749 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2805,(R Z6782 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3868,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5082,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R Z6070 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2978 121),Z6918,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4248,(R Z7695 u94 94),(R u71 Z759 71)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5245,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2418,(R Z6372 u104 104),Z2418,Z2418⟩,⟨Z3234,(R Z7003 u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3515,(R (R Z7398 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R u27 Z945 27),Z4624,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1759,Z5587,Z1759,Z1759⟩,⟨(R u116 Z2687 116),(R Z6589 u99 99),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3742,(R (R Z7499 u21 21) u85 85),(R u1 Z424 1)⟩,⟨Z1181,(R (R Z4900 u8 8) u56 56),Z1181,Z1181⟩,⟨(R Z2138 u44 44),Z5866,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2850,(R (R Z6806 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨Z648,(R Z3988 u8 8),(R (R (R Z7600 u21 21) u85 85) u99 99),Z648⟩,⟨(R u27 Z1369 27),Z5122,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2294 37),(R (R Z6241 u21 21) u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3074 u52 52),Z6936,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z793,Z4312,(R (R Z7740 u99 99) u128 128),Z793⟩,⟨Z1517,Z5300,Z1517,Z1517⟩,⟨Z2449,(R (R Z6410 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3276,(R Z7030 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z178,Z3574,(R (R Z7421 u21 21) u85 85),Z178⟩,⟨Z1006,Z4692,Z1006,Z1006⟩,⟨(R u37 Z1880 37),(R Z5649 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R (R Z6628 u104 104) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u74 Z509 74),Z3784,Z7526,(R u74 Z509 74)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4985,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5988 u94 94),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2925 57),(R (R Z6830 u94 94) u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z691,(R Z4037 u8 8),(R (R Z7630 u21 21) u85 85),Z691⟩,⟨(R u91 Z1392 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,(R Z6289 u128 128),Z2336,Z2336⟩,⟨(R u121 Z3142 121),Z6957,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z816,Z4396,(R (R Z7773 u99 99) u104 104),Z816⟩,⟨(R u27 Z1565 27),Z5366,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,(R (R Z6439 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3337,(R Z7311 u99 99),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,Z7338,(R u65 Z22 65)⟩,⟨Z883,Z4512,(R Z7815 u104 104),Z883⟩,⟨Z1617,(R Z5450 u56 56),Z1617,Z1617⟩,⟨(R u116 Z2580 116),(R Z6489 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z289,Z3637,(R Z7452 u128 128),Z289⟩,⟨Z1095,(R (R Z4809 u8 8) u56 56),Z1095,Z1095⟩,⟨(R u101 Z1940 101),(R (R Z5713 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2788,(R Z6730 u128 128),Z2788,Z2788⟩⟩,⟨⟨Z582,Z3840,(R Z7565 u128 128),Z582⟩,⟨Z1249,Z5060,Z1249,Z1249⟩,⟨(R u108 Z2256 108),(R (R Z6049 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2949 57),(R (R Z6862 u104 104) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z734,Z4164,(R Z7665 u104 104),Z734⟩,⟨(R u91 Z1429 91),Z5203,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,(R (R Z6350 u21 21) u85 85),Z2380,Z2380⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z6983 u94 94) u99 99),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3472,(R Z7365 u99 99),(R u65 Z62 65)⟩,⟨Z921,(R Z4572 u36 36),Z921,Z921⟩,⟨Z1659,(R Z5503 u56 56),Z1659,Z1659⟩,⟨(R u116 Z2674 116),Z6557,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u71 Z381 71),Z3696,Z7480,(R u71 Z381 71)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4849 u8 8) u36 36),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5784 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2824,Z6790,Z2824,Z2824⟩⟩,⟨⟨Z608,Z3879,(R (R (R Z7585 u21 21) u85 85) u94 94),Z608⟩,⟨Z1329,(R Z5092 u36 36),Z1329,Z1329⟩,⟨(R u108 Z2272 108),Z6081,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2982 121),Z6922,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4264,(R (R Z7702 u94 94) u99 99),(R u71 Z765 71)⟩,⟨Z1504,Z5255,Z1504,Z1504⟩,⟨Z2430,Z6389,Z2430,Z2430⟩,⟨Z3257,(R (R Z7008 u99 99) u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,Z7405,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z973 91),Z4644,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,Z5593,Z1763,Z1763⟩,⟨(R u116 Z2691 116),(R (R Z6599 u99 99) u128 128),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3749,Z7506,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u71 Z1193 71),Z4916,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5878,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2856,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z669 u69 69),(R Z4004 u8 8),(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),(R Z5134 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R Z6251 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u116 Z3093 116),Z6943,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z801 u8 8),Z4328,(R (R Z7747 u104 104) u128 128),(R Z801 u8 8)⟩,⟨Z1521,Z5320,Z1521,Z1521⟩,⟨(R Z2460 u44 44),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R Z3285 u56 56),Z7293,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z188,Z3579,(R Z7426 u104 104),Z188⟩,⟨Z1016,Z4708,Z1016,Z1016⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5659 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2732 101),Z6666,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z515 27),Z3792,(R Z7533 u99 99),(R u27 Z515 27)⟩,⟨Z1232,Z4995,Z1232,Z1232⟩,⟨Z2170,(R Z5998 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R Z6839 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4060,(R (R Z7634 u94 94) u99 99),(R u74 Z698 74)⟩,⟨(R u27 Z1396 27),(R Z5168 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,(R (R Z6300 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u121 Z3150 121),(R (R Z6961 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z820,Z4416,(R Z7784 u99 99),Z820⟩,⟨(R u27 Z1572 27),Z5403,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2558,(R (R (R Z6445 u21 21) u85 85) u128 128),Z2558,Z2558⟩,⟨Z3343,Z7318,Z3343,Z3343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u1 Z4 1)⟩,⟨Z825,Z4448,(R (R Z7790 u99 99) u128 128),Z825⟩,⟨(R u91 Z1590 91),(R Z5414 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2564 u52 52),(R Z6458 u99 99),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z193,Z3595,(R Z7434 u94 94),Z193⟩,⟨Z1026,Z4728,Z1026,Z1026⟩,⟨(R u101 Z1894 101),(R Z5670 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,Z6717,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z531 27),Z3816,(R Z7540 u104 104),(R u27 Z531 27)⟩,⟨Z1238,Z5005,Z1238,Z1238⟩,⟨(R Z2195 u44 44),Z6018,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2935 121),(R Z6847 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z706,Z4096,Z7646,Z706⟩,⟨(R u27 Z1401 27),Z5175,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2355 u38 38),(R Z6317 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3167,(R (R Z6968 u21 21) u85 85),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3443,(R Z7347 u94 94),(R u65 Z31 65)⟩,⟨Z896,Z4532,(R Z7836 u128 128),Z896⟩,⟨Z1625,(R Z5460 u56 56),Z1625,Z1625⟩,⟨Z2585,(R Z6513 u94 94),Z2585,Z2585⟩⟩,⟨⟨(R Z297 u69 69),Z3645,(R Z7459 u99 99),(R Z297 u69 69)⟩,⟨Z1110,(R Z4821 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z5731,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,(R Z6770 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z592 74),Z3860,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u74 Z592 74)⟩,⟨Z1254,Z5070,Z1254,Z1254⟩,⟨(R u108 Z2261 108),Z6056,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2954 57),Z6875,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z751,Z4184,Z7680,Z751⟩,⟨Z1457,Z5221,Z1457,Z1457⟩,⟨Z2392,(R Z6358 u94 94),Z2392,Z2392⟩,⟨Z3211,(R Z6993 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R Z7372 u104 104),(R u65 Z67 65)⟩,⟨Z931,(R Z4588 u36 36),Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5526,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2680 116),(R Z6566 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z390,Z3715,(R (R (R Z7490 u21 21) u85 85) u94 94),Z390⟩,⟨Z1148,(R Z4858 u8 8),Z1148,Z1148⟩,⟨(R u121 Z2096 121),(R Z5834 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2834,(R Z6795 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z621,Z3890,(R (R Z7591 u21 21) u85 85),Z621⟩,⟨(R u74 Z1349 74),Z5099,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u37 Z2278 37),Z6091,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6929,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z777,Z4284,(R Z7720 u94 94),Z777⟩,⟨Z1509,Z5267,Z1509,Z1509⟩,⟨Z2435,(R (R Z6401 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3263,(R (R Z7015 u104 104) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3563,(R (R (R Z7412 u21 21) u85 85) u94 94),Z141⟩,⟨Z989,(R Z4660 u56 56),Z989,Z989⟩,⟨Z1791,(R Z5604 u56 56),Z1791,Z1791⟩,⟨(R u116 Z2696 116),(R Z6619 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3760,(R (R Z7513 u94 94) u99 99),(R u74 Z497 74)⟩,⟨Z1203,Z4947,Z1203,Z1203⟩,⟨(R u74 Z2150 74),Z5973,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u116 Z2892 116),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z675,(R Z4020 u8 8),(R (R Z7618 u21 21) u85 85),Z675⟩,⟨(R u91 Z1384 91),Z5141,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R Z6261 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),(R Z6948 u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z807,(R Z4356 u56 56),Z7760,Z807⟩,⟨Z1526,Z5340,Z1526,Z1526⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z6426 u21 21) u85 85),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R Z3290 u56 56),(R Z7299 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R (R Z7330 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z829,Z4468,(R Z7803 u104 104),Z829⟩,⟨(R u91 Z1597 91),(R Z5433 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2570 116),Z6471,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3603,(R Z7442 u94 94),(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1030 116),(R Z4785 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1899 101),Z5695,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,Z6721,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z3823,(R (R Z7545 u104 104) u128 128),(R u91 Z554 91)⟩,⟨Z1242,Z5042,Z1242,Z1242⟩,⟨(R Z2222 u99 99),Z6038,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2941 121),(R Z6853 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4128,(R Z7654 u99 99),(R u74 Z715 74)⟩,⟨(R u91 Z1421 91),Z5184,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2369,Z6329,Z2369,Z2369⟩,⟨Z3174,(R Z6973 u99 99),Z3174,Z3174⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7354 u104 104),Z35⟩,⟨Z905,Z4544,Z905,Z905⟩,⟨Z1649,Z5481,Z1649,Z1649⟩,⟨Z2594,(R Z6536 u99 99),Z2594,Z2594⟩⟩,⟨⟨(R u71 Z335 71),Z3663,(R Z7465 u104 104),(R u71 Z335 71)⟩,⟨Z1114,(R Z4827 u8 8),Z1114,Z1114⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2802,Z6779,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z600 108),Z3864,(R (R Z7576 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5077,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2265 108),Z6064,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2974 121),(R Z6882 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4228,(R (R Z7688 u94 94) u99 99),(R u71 Z755 71)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5241,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2406,(R Z6369 u104 104),Z2406,Z2406⟩,⟨Z3221,Z6999,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7383,(R u65 Z71 65)⟩,⟨Z935,Z4612,Z935,Z935⟩,⟨(R (R Z1735 u36 36) u38 38),Z5572,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2684 116),(R Z6578 u99 99),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3721,(R (R Z7495 u21 21) u85 85),(R Z405 u104 104)⟩,⟨(R Z1173 u7 7),(R Z4887 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2117,(R Z5848 u56 56),Z2117,Z2117⟩,⟨Z2840,Z6803,Z2840,Z2840⟩⟩,⟨⟨Z643,(R Z3980 u8 8),(R (R (R Z7596 u21 21) u85 85) u128 128),Z643⟩,⟨(R u27 Z1365 27),Z5119,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2287 37),(R Z6098 u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6933 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,(R Z4300 u56 56),(R Z7736 u99 99),Z783⟩,⟨Z1513,Z5295,Z1513,Z1513⟩,⟨Z2443,(R (R (R Z6406 u21 21) u85 85) u94 94),Z2443,Z2443⟩,⟨Z3270,(R Z7026 u128 128),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3569,(R (R Z7417 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨Z1000,(R Z4680 u56 56),Z1000,Z1000⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5634 u56 56),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2700,(R (R Z6625 u104 104) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u74 Z506 74),Z3776,(R Z7522 u99 99),(R u74 Z506 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4972,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z5978 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2916 57),Z6826,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z685,(R Z4032 u8 8),(R (R Z7624 u21 21) u85 85),Z685⟩,⟨(R u91 Z1389 91),Z5146,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2330,Z6273,Z2330,Z2330⟩,⟨(R u121 Z3136 121),Z6953,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z812,Z4376,(R Z7768 u128 128),Z812⟩,⟨(R u27 Z1559 27),Z5358,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z6432 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3322,(R (R Z7307 u21 21) u85 85),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3410,(R Z7334 u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z859 65),(R Z4500 u56 56),(R Z7809 u104 104),(R u65 Z859 65)⟩,⟨Z1608,Z5441,Z1608,Z1608⟩,⟨Z2577,Z6481,Z2577,Z2577⟩⟩,⟨⟨Z284,Z3632,Z7448,Z284⟩,⟨(R u116 Z1034 116),(R Z4800 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1937 101),(R Z5708 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2778 u38 38),Z6726,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z560,Z3835,Z7558,Z560⟩,⟨Z1246,Z5049,Z1246,Z1246⟩,⟨(R u108 Z2253 108),Z6046,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2946,(R Z6858 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z727,Z4148,(R (R Z7659 u99 99) u128 128),Z727⟩,⟨(R u91 Z1426 91),(R Z5189 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,Z6343,Z2377,Z2377⟩,⟨Z3192,Z6979,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,Z7360,(R u1 Z41 1)⟩,⟨Z910,(R Z4560 u36 36),Z910,Z910⟩,⟨(R (R Z1656 u94 94) u128 128),Z5491,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2621 116),Z6548,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3691,Z7476,(R u71 (R Z350 u69 69) 71)⟩,⟨Z1137,(R Z4842 u8 8),Z1137,Z1137⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5751,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2806,(R Z6784 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z605 74),Z3873,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5083,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2269 108),(R Z6071 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2979 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z760,Z4252,(R (R Z7696 u94 94) u128 128),Z760⟩,⟨Z1501,Z5247,Z1501,Z1501⟩,⟨Z2420,Z6380,Z2420,Z2420⟩,⟨Z3237,(R Z7004 u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R Z7400 u94 94),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),Z4628,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1760,(R Z5588 u36 36),Z1760,Z1760⟩,⟨(R u116 Z2688 116),(R Z6590 u99 99),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3743,Z7502,(R Z429 u10 10)⟩,⟨(R u71 Z1182 71),Z4905,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z5869 u56 56),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2853,(R (R (R Z6807 u21 21) u85 85) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z665 u69 69),(R Z3992 u8 8),(R (R (R Z7602 u21 21) u85 85) u99 99),(R Z665 u69 69)⟩,⟨(R u27 Z1372 27),(R Z5123 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2296 37),(R (R Z6242 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6937 u99 99),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z796,Z4316,(R Z7742 u104 104),Z796⟩,⟨Z1518,Z5304,Z1518,Z1518⟩,⟨Z2450,(R (R Z6412 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3277,Z7034,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z184,Z3575,(R (R (R Z7422 u21 21) u85 85) u128 128),Z184⟩,⟨(R Z1011 u52 52),(R Z4696 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1881 37),Z5656,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2712 37),Z6654,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z510 74),Z3786,Z7528,(R u74 Z510 74)⟩,⟨Z1229,Z4986,Z1229,Z1229⟩,⟨Z2160,Z5990,Z2160,Z2160⟩,⟨(R u57 Z2926 57),(R Z6833 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4040 u8 8),(R (R (R Z7631 u21 21) u85 85) u128 128),(R Z692 u10 10)⟩,⟨(R u91 Z1393 91),(R Z5155 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,(R (R Z6297 u21 21) u85 85),Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R Z6958 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z817,Z4404,(R (R Z7774 u99 99) u104 104),Z817⟩,⟨(R u27 Z1566 27),Z5398,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,(R (R Z6440 u21 21) u85 85),Z2547,Z2547⟩,⟨Z3339,(R Z7312 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,Z7340,(R u65 Z23 65)⟩,⟨Z884,(R Z4516 u36 36),(R (R Z7816 u104 104) u128 128),Z884⟩,⟨Z1619,Z5451,Z1619,Z1619⟩,⟨(R u116 Z2581 116),(R Z6493 u94 94),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z293,Z3639,(R (R Z7453 u99 99) u104 104),Z293⟩,⟨Z1106,(R Z4810 u8 8),Z1106,Z1106⟩,⟨(R u101 Z1941 101),(R Z5714 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2790,Z6765,Z2790,Z2790⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3841,(R Z7566 u128 128),(R (R Z587 u10 10) u44 44)⟩,⟨Z1250,Z5061,Z1250,Z1250⟩,⟨(R u108 Z2257 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2950 57),Z6869,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z737,Z4168,Z7673,Z737⟩,⟨Z1446,(R Z5204 u56 56),Z1446,Z1446⟩,⟨Z2381,Z6353,Z2381,Z2381⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6986 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3473,(R Z7367 u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨Z924,(R (R Z4573 u36 36) u56 56),Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5504 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2675 116),Z6558,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u71 Z382 71),Z3707,(R Z7482 u128 128),(R u71 Z382 71)⟩,⟨(R Z1144 u85 85),(R Z4852 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5785 u36 36) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),Z6791,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u108 Z609 108),Z3880,(R (R (R Z7586 u21 21) u85 85) u94 94),(R u108 Z609 108)⟩,⟨(R Z1330 u10 10),Z5093,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2273 108),Z6082,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2998,(R Z6923 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z766,Z4268,(R (R Z7703 u94 94) u99 99),Z766⟩,⟨Z1505,Z5256,Z1505,Z1505⟩,⟨Z2431,Z6391,Z2431,Z2431⟩,⟨(R Z3258 u128 128),(R Z7010 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z7406,(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z4648,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1786 u36 36),(R Z5594 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2692 116),(R (R Z6600 u99 99) u128 128),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3750,Z7507,(R u65 Z443 65)⟩,⟨(R u71 Z1194 71),Z4918,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2144 108),(R (R Z5902 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2857,(R (R Z6812 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R Z670 u69 69),(R Z4008 u8 8),(R (R (R Z7607 u21 21) u85 85) u104 104),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),Z5135,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6254,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6944,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4332 u36 36),Z7754,(R Z802 u8 8)⟩,⟨Z1522,Z5327,Z1522,Z1522⟩,⟨(R u108 Z2462 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3286 u56 56),(R (R Z7294 u21 21) u85 85),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨Z189,Z3589,Z7428,Z189⟩,⟨(R u116 Z1019 116),(R Z4712 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1889 101),Z5660,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z6678,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3810,(R Z7534 u99 99),(R u27 Z518 27)⟩,⟨Z1234,Z4996,Z1234,Z1234⟩,⟨Z2181,(R Z5999 u104 104),Z2181,Z2181⟩,⟨(R u121 Z2931 121),Z6842,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z699,Z4064,(R Z7640 u94 94),Z699⟩,⟨(R u27 Z1397 27),Z5171,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),Z6301,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3155,Z3155⟩⟩,⟨⟨Z821,Z4424,(R Z7785 u99 99),Z821⟩,⟨(R u91 Z1580 91),Z5406,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2560,Z2560⟩,⟨Z3351,(R (R Z7320 u21 21) u85 85),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R (R Z7326 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z826,(R Z4456 u56 56),(R Z7794 u99 99),Z826⟩,⟨(R u91 Z1591 91),Z5424,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2565 u52 52),(R Z6461 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3598,(R (R Z7435 u94 94) u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1027,Z4732,Z1027,Z1027⟩,⟨(R u101 Z1895 101),Z5688,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,(R (R Z6718 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u91 Z544 91),Z3817,(R Z7541 u104 104),(R u91 Z544 91)⟩,⟨Z1239,Z5036,Z1239,Z1239⟩,⟨(R u108 Z2197 108),Z6021,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2936 121),(R (R Z6848 u99 99) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4108 u56 56),Z7649,(R u74 Z708 74)⟩,⟨(R u27 Z1402 27),Z5178,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2358,(R Z6318 u104 104),Z2358,Z2358⟩,⟨Z3168,(R (R Z6969 u21 21) u85 85),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,(R Z7350 u94 94),(R u65 Z32 65)⟩,⟨Z898,Z4536,Z7840,Z898⟩,⟨Z1626,Z5462,Z1626,Z1626⟩,⟨Z2586,(R Z6514 u94 94),Z2586,Z2586⟩⟩,⟨⟨(R Z298 u69 69),Z3649,(R (R Z7460 u99 99) u128 128),(R Z298 u69 69)⟩,⟨Z1111,(R (R Z4822 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u37 Z1961 37),Z5732,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2799,(R Z6771 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u74 Z593 74),Z3861,(R (R Z7572 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5071,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R Z6058 u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2955 57),Z6876,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4188,(R Z7681 u128 128),(R u71 Z752 71)⟩,⟨(R Z1469 u21 21),Z5235,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2395,Z6362,Z2395,Z2395⟩,⟨Z3215,Z6995,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R Z7374 u104 104),(R u65 Z68 65)⟩,⟨Z932,Z4596,Z932,Z932⟩,⟨Z1712,Z5529,Z1712,Z1712⟩,⟨(R u116 Z2681 116),(R (R Z6570 u99 99) u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z391,Z3716,(R (R Z7491 u21 21) u85 85),Z391⟩,⟨Z1157,(R (R Z4861 u8 8) u36 36),Z1157,Z1157⟩,⟨(R u121 Z2106 121),(R Z5843 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2837,Z6796,Z2837,Z2837⟩⟩,⟨⟨Z639,Z3891,(R (R Z7592 u21 21) u85 85),Z639⟩,⟨(R u74 Z1353 74),Z5110,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2281 37),Z6092,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6930,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z778,Z4288,(R Z7724 u94 94),Z778⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨Z2437,(R (R Z6402 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3265,Z7022,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3564,(R (R Z7413 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z990,Z4664,Z990,Z990⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5605,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2697 116),(R Z6621 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3762,(R Z7516 u94 94),(R u74 Z498 74)⟩,⟨Z1206,Z4949,Z1206,Z1206⟩,⟨(R u74 Z2152 74),Z5974,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u116 Z2898 116),(R Z6818 u94 94),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z679,(R Z4021 u8 8),(R (R Z7620 u21 21) u85 85),Z679⟩,⟨(R u91 Z1385 91),Z5142,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6262 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),Z6949,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z809,Z4360,Z7761,Z809⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R (R Z6427 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u1 Z9 1)⟩,⟨Z830,Z4472,(R Z7805 u104 104),Z830⟩,⟨(R u91 Z1598 91),Z5436,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2571 116),Z6472,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3613,(R Z7444 u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1031 116),(R Z4787 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1901 101),Z5699,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6722 u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3824,Z7552,(R u91 Z555 91)⟩,⟨Z1243,Z5044,Z1243,Z1243⟩,⟨(R u108 Z2250 108),Z6040,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2942 121),(R Z6854 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4132,(R Z7655 u99 99),(R Z721 u94 94)⟩,⟨(R u91 Z1422 91),Z5185,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z6337,Z2371,Z2371⟩,⟨Z3178,(R Z6974 u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,Z7356,(R u1 Z36 1)⟩,⟨Z906,Z4548,Z906,Z906⟩,⟨(R Z1653 u94 94),Z5487,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2606,(R Z6538 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3665,(R Z7466 u104 104),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1115,(R (R Z4828 u8 8) u36 36),Z1115,Z1115⟩,⟨(R u101 Z1998 101),(R Z5747 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2803,(R (R Z6780 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z602 74),Z3866,(R (R (R Z7577 u21 21) u85 85) u128 128),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5080,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6066 u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2976 121),(R Z6883 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z757,(R Z4240 u56 56),(R Z7691 u94 94),Z757⟩,⟨(R (R Z1495 u85 85) u94 94),Z5242,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2414,(R Z6370 u104 104),Z2414,Z2414⟩,⟨Z3225,(R Z7000 u128 128),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z7385,Z88⟩,⟨Z936,Z4616,Z936,Z936⟩,⟨(R Z1737 u38 38),Z5578,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2685 116),(R Z6580 u99 99),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z406,Z3722,(R (R Z7496 u21 21) u85 85),Z406⟩,⟨(R (R Z1174 u7 7) u21 21),(R (R Z4898 u8 8) u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z2122,(R Z5849 u56 56),Z2122,Z2122⟩,⟨Z2841,Z6804,Z2841,Z2841⟩⟩,⟨⟨Z645,(R Z3984 u8 8),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z645⟩,⟨(R u27 Z1367 27),Z5120,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2290 37),(R Z6100 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6934,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z789,Z4304,(R Z7738 u99 99),Z789⟩,⟨Z1514,Z5296,Z1514,Z1514⟩,⟨Z2444,(R (R (R Z6407 u21 21) u85 85) u94 94),Z2444,Z2444⟩,⟨Z3271,Z7028,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3570,(R (R Z7418 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨Z1001,Z4684,Z1001,Z1001⟩,⟨(R u37 Z1878 37),Z5644,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2703 37),(R (R Z6626 u104 104) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 Z507 74),Z3780,(R Z7523 u104 104),(R u74 Z507 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4983,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2157 108),(R (R Z5979 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2917 57),Z6827,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z686,(R (R Z4033 u8 8) u56 56),(R (R Z7625 u21 21) u85 85),Z686⟩,⟨(R u91 Z1390 91),Z5147,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,Z6274,Z2332,Z2332⟩,⟨(R u121 Z3137 121),Z6954,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z813,Z4380,(R (R Z7770 u99 99) u104 104),Z813⟩,⟨(R u27 Z1560 27),Z5360,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R Z6437 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3327,Z7308,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R Z7335 u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z866 65),Z4504,(R Z7810 u104 104),(R u65 Z866 65)⟩,⟨Z1610,Z5443,Z1610,Z1610⟩,⟨(R u116 Z2578 116),Z6483,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z285,Z3633,Z7450,Z285⟩,⟨(R u116 Z1035 116),(R Z4801 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1938 101),(R Z5709 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6728,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z565,Z3837,Z7559,Z565⟩,⟨Z1247,(R Z5053 u56 56),Z1247,Z1247⟩,⟨(R u108 Z2254 108),Z6047,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2947 57),(R Z6860 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z728,(R Z4152 u36 36),(R Z7661 u104 104),Z728⟩,⟨(R u91 Z1427 91),Z5195,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,(R Z6345 u128 128),Z2378,Z2378⟩,⟨Z3201,Z6980,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3470,(R (R Z7362 u99 99) u104 104),(R u1 Z42 1)⟩,⟨Z914,(R Z4564 u36 36),Z914,Z914⟩,⟨(R Z1657 u128 128),Z5492,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2627 116),Z6550,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3692,Z7477,(R u71 (R Z352 u69 69) 71)⟩,⟨Z1140,(R Z4843 u8 8),Z1140,Z1140⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5770 u36 36) u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2817,(R Z6785 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3874,(R (R (R Z7582 u21 21) u85 85) u94 94),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1307,Z5085,Z1307,Z1307⟩,⟨(R u108 Z2270 108),Z6078,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2980 121),Z6920,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4256,(R (R Z7699 u94 94) u99 99),(R u71 Z761 71)⟩,⟨Z1502,Z5252,Z1502,Z1502⟩,⟨Z2427,Z6382,Z2427,Z2427⟩,⟨Z3251,(R Z7006 u99 99),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3539,Z7401,(R u1 Z104 1)⟩,⟨(R u91 Z967 91),(R Z4636 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1761,Z5591,Z1761,Z1761⟩,⟨(R u116 Z2689 116),(R Z6591 u99 99),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3746,(R Z7503 u99 99),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1183,Z4909,Z1183,Z1183⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5870 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2854,(R (R Z6808 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R Z666 u69 69),(R Z3996 u8 8),(R (R (R Z7603 u21 21) u85 85) u99 99),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),Z5124,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6245,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6938 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z798 u8 8),Z4320,(R Z7745 u104 104),(R Z798 u8 8)⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨Z2451,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2451,Z2451⟩,⟨Z3280,(R Z7035 u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z185,Z3577,Z7424,Z185⟩,⟨(R Z1013 u52 52),Z4700,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),Z5657,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),Z6662,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u74 Z511 74),Z3789,Z7529,(R u74 Z511 74)⟩,⟨Z1230,Z4988,Z1230,Z1230⟩,⟨(R u74 Z2161 74),(R Z5994 u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2927 57),(R Z6836 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4044 u8 8),(R (R (R Z7632 u21 21) u85 85) u128 128),(R Z694 u10 10)⟩,⟨Z1394,Z5158,Z1394,Z1394⟩,⟨Z2342,(R (R Z6298 u21 21) u85 85),Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R (R Z6959 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z818,(R Z4408 u56 56),(R (R (R Z7775 u99 99) u104 104) u128 128),Z818⟩,⟨(R u27 Z1570 27),(R Z5399 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,(R (R Z6441 u21 21) u85 85),Z2548,Z2548⟩,⟨Z3340,Z7315,Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7341,(R u65 Z25 65)⟩,⟨Z887,Z4520,(R (R Z7817 u104 104) u128 128),Z887⟩,⟨Z1620,Z5452,Z1620,Z1620⟩,⟨(R u116 Z2582 116),(R Z6494 u94 94),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3641,(R Z7455 u99 99),(R Z294 u69 69)⟩,⟨Z1107,(R Z4811 u8 8),Z1107,Z1107⟩,⟨(R Z1957 u104 104),(R Z5716 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2792,(R (R Z6766 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3854,(R (R (R Z7567 u21 21) u85 85) u94 94),(R (R Z588 u10 10) u44 44)⟩,⟨Z1251,Z5066,Z1251,Z1251⟩,⟨(R u108 Z2258 108),(R (R Z6052 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2951 57),Z6871,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z747,(R Z4173 u56 56),Z7675,Z747⟩,⟨Z1447,Z5205,Z1447,Z1447⟩,⟨Z2382,Z6355,Z2382,Z2382⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6989 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3475,(R Z7368 u99 99),(R u65 Z64 65)⟩,⟨Z926,(R (R Z4576 u36 36) u56 56),Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5505 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2677 116),Z6559,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u71 Z384 71),Z3708,(R Z7487 u128 128),(R u71 Z384 71)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4855 u8 8) u56 56),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u57 Z2067 57),(R Z5798 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2829 u56 56),(R Z6792 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z610 108),Z3881,(R (R (R (R Z7587 u21 21) u85 85) u94 94) u128 128),(R u108 Z610 108)⟩,⟨(R Z1331 u10 10),Z5095,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2274 108),Z6084,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2999,(R Z6924 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u71 Z768 71),Z4272,(R (R (R Z7704 u94 94) u99 99) u128 128),(R u71 Z768 71)⟩,⟨Z1506,Z5261,Z1506,Z1506⟩,⟨Z2432,Z6393,Z2432,Z2432⟩,⟨(R Z3259 u128 128),(R Z7011 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3548,Z7409,(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z4652,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1787 u36 36),Z5595,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2693 116),(R Z6605 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3754,Z7509,(R u65 Z447 65)⟩,⟨(R Z1196 u85 85),Z4939,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2145 108),(R Z5918 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2858,(R (R Z6813 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨Z671,(R (R Z4009 u8 8) u36 36),(R (R (R Z7609 u21 21) u85 85) u104 104),Z671⟩,⟨(R u91 Z1381 91),(R Z5138 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z6256,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R Z6945 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z803 u8 8),Z4340,Z7756,(R Z803 u8 8)⟩,⟨Z1523,Z5328,Z1523,Z1523⟩,⟨Z2465,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2465,Z2465⟩,⟨Z3287,Z7295,Z3287,Z3287⟩⟩⟩,⟨⟨⟨Z190,Z3591,Z7429,Z190⟩,⟨Z1021,(R Z4716 u56 56),Z1021,Z1021⟩,⟨(R u101 Z1890 101),Z5662,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),(R Z6686 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3811,(R Z7536 u99 99),(R u27 Z522 27)⟩,⟨Z1235,Z4997,Z1235,Z1235⟩,⟨Z2188,Z6006,Z2188,Z2188⟩,⟨(R u121 Z2932 121),Z6843,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z701,Z4076,(R Z7641 u94 94),Z701⟩,⟨(R u27 Z1398 27),Z5172,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),(R Z6305 u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R (R Z6963 u21 21) u85 85) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z822,Z4428,(R (R Z7786 u99 99) u128 128),Z822⟩,⟨(R u91 Z1584 91),Z5409,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,(R (R (R Z6448 u21 21) u85 85) u128 128),Z2561,Z2561⟩,⟨Z3352,(R (R (R Z7321 u21 21) u85 85) u94 94),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R (R Z7327 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z827,Z4460,(R (R Z7795 u99 99) u128 128),Z827⟩,⟨(R u91 Z1592 91),Z5431,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u52 52),(R Z6462 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3599,(R Z7438 u94 94),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1028 116),(R (R Z4774 u8 8) u36 36),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1896 101),(R Z5689 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2760,Z6719,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z546 91),Z3818,(R Z7543 u104 104),(R u91 Z546 91)⟩,⟨Z1240,(R Z5038 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2200 108),Z6023,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2939 121),(R Z6850 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4112,Z7650,(R u74 Z710 74)⟩,⟨(R u27 Z1403 27),(R Z5179 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R Z6319 u104 104),Z2367,Z2367⟩,⟨Z3172,(R (R (R Z6970 u21 21) u85 85) u128 128),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3452,(R Z7351 u94 94),(R u65 Z33 65)⟩,⟨Z901,(R Z4537 u56 56),(R Z7841 u128 128),Z901⟩,⟨Z1627,Z5463,Z1627,Z1627⟩,⟨Z2587,(R Z6526 u94 94),Z2587,Z2587⟩⟩,⟨⟨(R u71 Z331 71),Z3651,(R Z7462 u104 104),(R u71 Z331 71)⟩,⟨Z1112,(R Z4823 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1969 37),(R Z5734 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2800,Z6773,Z2800,Z2800⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3862,(R (R Z7573 u21 21) u85 85),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5074,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),(R Z6060 u94 94),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2956 57),(R Z6877 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z753,Z4192,Z7685,Z753⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨Z2401,Z6364,Z2401,Z2401⟩,⟨Z3219,Z6996,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3508,(R Z7375 u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨Z933,Z4600,Z933,Z933⟩,⟨(R (R Z1733 u36 36) u38 38),Z5535,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2682 116),(R (R Z6571 u99 99) u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z393,Z3718,(R (R (R Z7492 u21 21) u85 85) u99 99),Z393⟩,⟨(R (R Z1169 u7 7) u21 21),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u121 Z2109 121),Z5844,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2838,(R Z6798 u104 104),Z2838,Z2838⟩⟩,⟨⟨Z640,(R Z3894 u8 8),(R (R Z7594 u21 21) u85 85),Z640⟩,⟨(R Z1355 u94 94),Z5116,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2284 37),Z6093,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6931 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,Z4292,(R (R Z7733 u99 99) u104 104),Z780⟩,⟨Z1511,Z5293,Z1511,Z1511⟩,⟨Z2438,(R (R Z6404 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3267,Z7024,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3566,(R (R (R Z7414 u21 21) u85 85) u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨Z992,Z4668,Z992,Z992⟩,⟨(R u108 Z1859 108),Z5607,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2698 116),(R Z6623 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3763,(R Z7519 u94 94),(R u74 Z501 74)⟩,⟨Z1212,Z4959,Z1212,Z1212⟩,⟨(R u108 Z2154 108),Z5975,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6819,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z680,(R Z4024 u8 8),(R (R Z7621 u21 21) u85 85),Z680⟩,⟨(R u91 Z1387 91),(R Z5144 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z6269,Z2325,Z2325⟩,⟨Z3129,(R Z6950 u99 99),Z3129,Z3129⟩⟩,⟨⟨Z810,Z4364,(R Z7762 u128 128),Z810⟩,⟨(R u27 Z1554 27),(R Z5348 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2493 57),(R (R Z6429 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3319,Z7304,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3378,(R Z7332 u94 94),(R u1 Z10 1)⟩,⟨(R u1 Z833 1),(R Z4476 u36 36),(R Z7806 u104 104),(R u1 Z833 1)⟩,⟨Z1603,(R Z5439 u56 56),Z1603,Z1603⟩,⟨Z2573,Z6473,Z2573,Z2573⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3616,(R Z7445 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1032,(R (R Z4789 u8 8) u36 36),Z1032,Z1032⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5700,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6723 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3830,Z7554,(R u91 Z557 91)⟩,⟨Z1244,Z5045,Z1244,Z1244⟩,⟨(R u108 Z2251 108),Z6044,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2943 121),(R (R Z6855 u99 99) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,Z4140,(R Z7657 u99 99),Z724⟩,⟨(R u91 Z1423 91),(R Z5187 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z6339,Z2374,Z2374⟩,⟨Z3179,Z6976,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,Z7357,(R u1 Z38 1)⟩,⟨Z908,Z4552,Z908,Z908⟩,⟨(R (R Z1654 u94 94) u128 128),Z5488,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,Z6545,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3689,(R (R Z7467 u104 104) u128 128),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1133,(R Z4831 u8 8),Z1133,Z1133⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5748 u56 56),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2804,Z6781,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z603 74),Z3867,(R (R (R Z7578 u21 21) u85 85) u94 94),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5081,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2267 108),(R Z6068 u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2977 121),Z6917,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4244,(R Z7694 u94 94),(R u71 Z758 71)⟩,⟨(R Z1496 u94 94),Z5244,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2415,(R Z6371 u104 104),Z2415,Z2415⟩,⟨Z3227,(R (R Z7001 u99 99) u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3514,Z7390,(R u1 Z90 1)⟩,⟨(R u27 Z941 27),Z4620,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1755,Z5579,Z1755,Z1755⟩,⟨(R u116 Z2686 116),(R Z6582 u99 99),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3724,(R (R Z7498 u21 21) u85 85),(R u1 Z417 1)⟩,⟨(R u71 Z1180 71),(R (R Z4899 u8 8) u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2134,Z5854,Z2134,Z2134⟩,⟨Z2843,(R Z6805 u128 128),Z2843,Z2843⟩⟩,⟨⟨Z647,(R Z3985 u8 8),(R (R (R Z7599 u21 21) u85 85) u99 99),Z647⟩,⟨(R u27 Z1368 27),Z5121,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2291 37),Z6233,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z6935 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z790,Z4308,(R Z7739 u99 99),Z790⟩,⟨Z1516,Z5298,Z1516,Z1516⟩,⟨Z2445,(R (R (R Z6408 u21 21) u85 85) u94 94),Z2445,Z2445⟩,⟨Z3274,Z7029,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z172,Z3572,(R (R Z7420 u21 21) u85 85),Z172⟩,⟨Z1003,Z4688,Z1003,Z1003⟩,⟨(R u37 Z1879 37),(R Z5647 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2706 37),(R (R Z6627 u104 104) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u74 Z508 74),Z3783,Z7525,(R u74 Z508 74)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4984,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z5980 u21 21) u85 85),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2918 57),(R Z6829 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z687,(R (R Z4036 u8 8) u56 56),(R (R (R Z7626 u21 21) u85 85) u128 128),Z687⟩,⟨(R u91 Z1391 91),(R Z5150 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,Z6282,Z2335,Z2335⟩,⟨(R u121 Z3138 121),Z6956,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z815,(R Z4384 u36 36),(R (R Z7771 u99 99) u104 104),Z815⟩,⟨(R u27 Z1564 27),(R Z5363 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R (R Z6438 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3331,Z7310,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z7337,(R u65 Z21 65)⟩,⟨(R Z878 u85 85),Z4508,(R (R Z7811 u104 104) u128 128),(R Z878 u85 85)⟩,⟨Z1616,Z5447,Z1616,Z1616⟩,⟨(R u116 Z2579 116),Z6485,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z287,Z3635,Z7451,Z287⟩,⟨Z1036,(R Z4802 u8 8),Z1036,Z1036⟩,⟨(R u101 Z1939 101),(R Z5710 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩⟩,⟨⟨Z570,Z3839,(R Z7560 u128 128),Z570⟩,⟨Z1248,Z5057,Z1248,Z1248⟩,⟨(R u108 Z2255 108),Z6048,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2948 57),(R Z6861 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z731,Z4160,(R Z7662 u104 104),Z731⟩,⟨(R u91 Z1428 91),Z5196,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2379,(R (R Z6349 u21 21) u85 85),Z2379,Z2379⟩,⟨(R Z3205 u128 128),(R Z6982 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,(R Z7364 u99 99),(R u1 Z45 1)⟩,⟨Z920,(R Z4568 u36 36),Z920,Z920⟩,⟨(R (R Z1658 u94 94) u128 128),Z5493,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2646 u99 99),Z6552,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u71 Z380 71),Z3694,(R Z7478 u128 128),(R u71 Z380 71)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4845 u8 8) u56 56),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5772 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2821,Z6787,Z2821,Z2821⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3875,(R (R (R Z7583 u21 21) u85 85) u94 94),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1318,Z5086,Z1318,Z1318⟩,⟨(R u108 Z2271 108),Z6080,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2981 121),(R Z6921 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4260,(R (R Z7700 u94 94) u99 99),(R u71 Z764 71)⟩,⟨Z1503,Z5253,Z1503,Z1503⟩,⟨Z2429,Z6384,Z2429,Z2429⟩,⟨Z3252,(R Z7007 u99 99),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3540,(R Z7403 u104 104),(R Z113 u7 7)⟩,⟨(R u91 Z971 91),Z4640,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨(R u116 Z2690 116),(R (R Z6598 u99 99) u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3747,(R Z7504 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u71 Z1184 71),Z4915,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5871 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2855,(R (R (R Z6809 u21 21) u85 85) u99 99),Z2855,Z2855⟩⟩,⟨⟨(R Z668 u69 69),(R Z4000 u8 8),(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5128 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R Z6249 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6940,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R Z799 u8 8),Z4324,(R Z7746 u104 104),(R Z799 u8 8)⟩,⟨Z1520,Z5310,Z1520,Z1520⟩,⟨Z2455,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2455,Z2455⟩,⟨Z3283,(R Z7036 u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z186,Z3578,(R Z7425 u99 99),Z186⟩,⟨(R Z1014 u52 52),Z4704,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1886 37),Z5658,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u101 Z2729 101),Z6664,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z512,Z3791,(R (R Z7531 u99 99) u104 104),Z512⟩,⟨Z1231,Z4994,Z1231,Z1231⟩,⟨(R u74 Z2162 74),(R Z5996 u99 99),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2929 57),(R Z6837 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4048 u8 8),(R Z7633 u94 94),(R Z697 u10 10)⟩,⟨(R u27 Z1395 27),Z5165,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,(R (R Z6299 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u121 Z3149 121),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z819,Z4412,(R Z7782 u99 99),Z819⟩,⟨(R u27 Z1571 27),Z5400,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2551,(R (R Z6442 u21 21) u85 85),Z2551,Z2551⟩,⟨Z3341,Z7317,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R Z7343 u94 94),(R u65 Z26 65)⟩,⟨Z890,Z4524,Z7834,Z890⟩,⟨Z1621,(R Z5454 u36 36),Z1621,Z1621⟩,⟨(R u116 Z2583 116),(R Z6496 u94 94),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3642,(R Z7456 u99 99),(R Z295 u69 69)⟩,⟨Z1108,(R (R Z4816 u8 8) u36 36),Z1108,Z1108⟩,⟨Z1958,Z5718,Z1958,Z1958⟩,⟨Z2794,(R Z6768 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3858,(R (R Z7568 u21 21) u85 85),(R (R Z589 u10 10) u44 44)⟩,⟨Z1252,Z5067,Z1252,Z1252⟩,⟨(R u108 Z2259 108),Z6053,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2952 57),Z6872,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4176 u56 56),Z7676,(R Z749 u7 7)⟩,⟨Z1450,Z5214,Z1450,Z1450⟩,⟨Z2388,Z6356,Z2388,Z2388⟩,⟨(R Z3209 u94 94),(R Z6990 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3477,(R (R Z7369 u99 99) u128 128),(R u65 Z65 65)⟩,⟨Z927,(R Z4580 u36 36),Z927,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5516,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2678 116),Z6560,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u71 Z385 71),Z3712,(R Z7488 u128 128),(R u71 Z385 71)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4856 u8 8),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u57 Z2070 57),(R Z5819 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2830 u56 56),(R (R Z6793 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z611 108),Z3883,(R (R (R Z7588 u21 21) u85 85) u99 99),(R u108 Z611 108)⟩,⟨(R u74 Z1347 74),Z5096,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2275 108),Z6089,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6926,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4276 u36 36),(R (R Z7709 u94 94) u104 104),(R u71 Z770 71)⟩,⟨Z1507,(R Z5264 u56 56),Z1507,Z1507⟩,⟨Z2433,Z6395,Z2433,Z2433⟩,⟨(R Z3260 u128 128),(R Z7013 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R Z7410 u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z980 91),Z4656,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1788 u36 36),(R Z5598 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2694 116),(R Z6617 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,Z7510,(R u65 Z450 65)⟩,⟨Z1201,Z4940,Z1201,Z1201⟩,⟨(R u108 (R u74 Z2147 74) 108),Z5954,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u116 Z2886 116),(R (R Z6815 u21 21) u85 85),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z673,(R (R Z4012 u8 8) u36 36),(R (R (R Z7610 u21 21) u85 85) u104 104),Z673⟩,⟨(R u91 Z1382 91),Z5139,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z6258 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R (R Z6946 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z805,Z4344,Z7757,Z805⟩,⟨Z1524,Z5333,Z1524,Z1524⟩,⟨(R u108 Z2468 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R Z3288 u56 56),(R Z7296 u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z191,Z3593,Z7431,Z191⟩,⟨(R u116 Z1022 116),(R Z4720 u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1891 101),(R (R Z5668 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),(R Z6708 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3813,(R Z7537 u99 99),(R u27 Z524 27)⟩,⟨Z1236,Z4999,Z1236,Z1236⟩,⟨(R Z2193 u44 44),Z6008,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2933 121),Z6845,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4080,(R Z7643 u99 99),(R u74 Z702 74)⟩,⟨(R u27 Z1399 27),Z5173,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),(R Z6314 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3160,(R (R Z6965 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z823,(R Z4432 u36 36),(R Z7788 u99 99),Z823⟩,⟨(R u91 Z1585 91),(R Z5412 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u52 52),(R Z6449 u94 94),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3353,(R (R Z7322 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37464 ok37464)
