import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s25728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214867365946) (lf 57349) (lf 57349)) (node (lf 20401618990) (lf 9150620974244193681436) (lf 20401618990) (lf 20401618990)) (node (lf 14967070931) (lf 129751499767816) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 8707854084876131860516) (lf 17114833147) (lf 17114833147))) (node (node (lf 1171595) (lf 136352865214584) (lf 1171595) (lf 1171595)) (node (lf 106115557187765) (lf 9150539916047970631720) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321745) (lf 7674539165976971395084) (lf 6510321745) (lf 6510321745)) (node (lf 3178765) (lf 8781713156148537688168) (lf 3178765) (lf 3178765))) (node (node (lf 10478164998020038606860) (lf 6862900447727854010392) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027664488512300269574) (lf 1135039059170656302) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 107761669537806) (lf 66527500738601) (lf 66527500738601)) (lf 3244369)) (node (node (lf 125905692565637) (lf 8486213928416270598172) (lf 125905692565637) (lf 125905692565637)) (node (lf 184724396580942) (lf 1080981572540874836) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192058031) (lf 122058407919676) (lf 132507192058031) (lf 132507192058031)) (lf 963877532842246168))) (node (node (node (lf 1335443) (lf 1035935128356700206) (lf 1335443) (lf 1335443)) (node (lf 1564857) (lf 8264952079822667284510) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 120955406614536) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852565098911132447113276) (lf 127556637229126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1171597) (lf 1144031966183538774) (lf 1171597) (lf 1171597)) (node (lf 9298023808194401632412) (lf 837768498280611892) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520133) (lf 130851279847436) (lf 59930162520133) (lf 59930162520133)) (lf 3375389)) (node (node (lf 10551960982613777367054) (lf 6862972505321892069400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 7822284280641524072506) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 8781532962685419290638) (lf 136904835899561) (lf 136904835899561)) (lf 3408231)) (node (node (lf 15503515811) (lf 1116987276057837596) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074449) (lf 122059750096976) (lf 132507192074449) (lf 132507192074449)) (lf 878300893853155356))) (node (node (node (lf 1105927) (lf 109964250529850) (lf 1105927) (lf 1105927)) (node (lf 8120639513) (lf 1080987066475216926) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 8117504215927661133832) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523735103) (lf 8781541995173441486908) (lf 8523735103) (lf 8523735103))) (node (node (lf 5838725143) (lf 1117019164512288870) (lf 5838725143) (lf 5838725143)) (node (lf 17114325179) (lf 1008922876307046484) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 8560280119092047478796) (lf 130307766132901) (lf 130307766132901)) (lf 3391797)) (node (node (lf 1843359) (lf 9297996766251510611992) (lf 1843359) (lf 1843359)) (node (lf 1925327) (lf 1135039059975962682) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 1261594) (lf 15906726115) (lf 15906726115)) (lf 3309935)) (node (node (lf 92919941079177) (lf 7084387479601361141788) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364932) (lf 1144050660901109880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 137455329886418) (lf 7305649328194964455450) (lf 137455329886418) (lf 137455329886418)) (lf 1116978478823964700))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 1122313) (lf 1122313)) (node (lf 104466222637210) (lf 9150368779262130241576) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202699579551) (lf 8190993956846249820172) (lf 140202699579551) (lf 140202699579551)) (node (lf 8389599329) (lf 8560226107782356140102) (lf 8389599329) (lf 8389599329))) (node (node (lf 32437673631771) (lf 6198808653873847435288) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 8412553062806469427246) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 127552879132686) (lf 131407277777123) (lf 131407277777123)) (lf 3547567)) (node (node (lf 55528894308389) (lf 1080987066072563736) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 1026937276695609428) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091621) (lf 127554355527716) (lf 139104396091621) (lf 139104396091621)) (lf 3277185)) (node (node (lf 129753983254668) (lf 9150539909450900865052) (lf 129753983254668) (lf 129753983254668)) (node (lf 8120967255) (lf 78074452492296) (lf 8120967255) (lf 8120967255)) (node (lf 16980549813) (lf 108862657576996) (lf 16980549813) (lf 16980549813)) (lf 94569275416616)))) (node (node (node (node (lf 1106053) (lf 123156846174304) (lf 1106053) (lf 1106053)) (node (lf 11363716799950966136868) (lf 1144046257217454108) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846119067) (lf 8559982879317617229832) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 108864268189756) (lf 17114816747) (lf 17114816747))) (node (node (lf 147335430619140) (lf 1008922874092453972) (lf 147335430619140) (lf 147335430619140)) (node (lf 106115557138605) (lf 8486511172588747358248) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321425) (lf 7231862344203410636812) (lf 15101321425) (lf 15101321425)) (lf 3293453)) (node (node (lf 14832345243) (lf 9150296712871999160344) (lf 14832345243) (lf 14832345243)) (node (lf 127007083520135) (lf 1080966177230372916) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789404901) (lf 122055320911886) (lf 132506789404901) (lf 132506789404901)) (lf 3195229)) (node (node (lf 8412490009117514285188) (lf 6641584557038233780252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 22549364817) (lf 9371981933915436531796) (lf 22549364817) (lf 22549364817)) (node (lf 140203773485231) (lf 108864805060676) (lf 140203773485231) (lf 140203773485231)) (lf 131951597019160))) (node (node (node (lf 1089541) (lf 1135002772938129454) (lf 1089541) (lf 1089541)) (node (lf 1564823) (lf 9297969747952281223198) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 130851011411976) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 127557308317776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1712269) (lf 131956428857440) (lf 1712269) (lf 1712269)) (node (lf 4362592303) (lf 1135006073687605300) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 8560136003903971360780) (lf 64328745918533) (lf 64328745918533)) (lf 3440927)) (node (node (lf 14966579355) (lf 7896017195049270280216) (lf 14966579355) (lf 14966579355)) (node (lf 128106595131529) (lf 1008916280176803898) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 8707754993589701623822) (lf 136904835670185) (lf 136904835670185)) (lf 3211625)) (node (node (lf 8486285992611741450374) (lf 8264925057125391384604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 9298276029010826690656) (lf 14698569875) (lf 14698569875)) (node (lf 132507124990160) (lf 122060555403356) (lf 132507124990160) (lf 132507124990160)) (lf 109961632899100))) (node (node (node (lf 4764803079) (lf 1116994971498381370) (lf 4764803079) (lf 4764803079)) (node (lf 16711622837) (lf 9150611968144450551838) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 8560280116893024223240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 8191246189211708604484) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14429642899) (lf 136355549569144) (lf 14429642899) (lf 14429642899)) (node (lf 9371810785588751483038) (lf 1117015864433901664) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081079493) (lf 8781650055176219508748) (lf 134706081079493) (lf 134706081079493)) (lf 3522869)) (node (node (lf 1581213) (lf 1008916277895102488) (lf 1581213) (lf 1581213)) (node (lf 1925339) (lf 8265096213702441074752) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 114359544709146) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391859)) (node (node (lf 128104447385737) (lf 9371783744745506291740) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376054855) (lf 5682227753418909384712) (lf 6376054855) (lf 6376054855)) (node (lf 8389566565) (lf 129752707727386) (lf 8389566565) (lf 8389566565)) (lf 1144000076588236828))) (node (node (node (lf 1188972293469052934) (lf 1144019867797536832) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 137451705688218) (lf 8264979106917989695528) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371954918371161129118) (lf 84671790792716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1729451534465302592) (lf 8781641079862801956934) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 120409073868947) (lf 7084252369413516525592) (lf 120409073868947) (lf 120409073868947)) (node (lf 1459212463387459588) (lf 131954818531374) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608413863) (lf 6936669404126758780942) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)) (node (node (lf 99517145063587) (lf 9150611964845915668504) (lf 99517145063587) (lf 99517145063587)) (node (lf 14966989007) (lf 1008923977697722454) (lf 14966989007) (lf 14966989007)) (node (lf 1135039063399416036) (lf 1605700) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 878287699444989976)) (node (node (lf 3154436111) (lf 1080981568782778396) (lf 3154436111) (lf 3154436111)) (node (lf 6510256153) (lf 8559928836122088685576) (lf 6510256153) (lf 6510256153)) (node (lf 9298276040562678857908) (lf 130852890460196) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 954855489308098600)))) (node (node (node (node (lf 1597573) (lf 16107724972) (lf 1597573) (lf 1597573)) (node (lf 134702591025317) (lf 6862945487022662680606) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057749) (lf 7674584199774221926408) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 114362363281476) (lf 16846119099) (lf 16846119099))) (node (node (lf 11611119757) (lf 1117009265149542484) (lf 11611119757) (lf 11611119757)) (node (lf 139101174472877) (lf 9371954888128416448552) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 8781388846397831544844) (lf 7181492323) (lf 7181492323)) (lf 3244303)) (node (node (lf 14832607389) (lf 900812294651707416) (lf 14832607389) (lf 14832607389)) (node (lf 7896134315035445444742) (lf 8265006135112823734324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 7305757407988951777294) (lf 136905372803303) (lf 136905372803303)) (lf 3277151)) (node (node (lf 1368103) (lf 1080956280014962716) (lf 1368103) (lf 1368103)) (node (lf 132506252353737) (lf 1080987070233313366) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 130855037943876) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1134990678310223896))) (node (node (node (lf 2483134469) (lf 109964250480692) (lf 2483134469) (lf 2483134469)) (node (lf 4362543157) (lf 8486340030305348829214) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 7305793433487435923464) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 130856648556636) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403111059) (lf 1117015865977405536) (lf 10403111059) (lf 10403111059)) (node (lf 4228243487) (lf 1135009372222488634) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 8117459182130410602508) (lf 130307766132963) (lf 130307766132963)) (lf 3309861)) (node (node (lf 14966579343) (lf 9297969744653746339864) (lf 14966579343) (lf 14966579343)) (node (lf 1044945627757707400) (lf 8265105217603160948794) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052578913616040) (lf 8560280120191559106574) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244397)) (node (node (lf 3825541157) (lf 9297942725255005323292) (lf 3825541157) (lf 3825541157)) (node (lf 6241820741) (lf 9150621013826612281444) (lf 6241820741) (lf 6241820741)) (node (lf 1007715) (lf 127558247841886) (lf 1007715) (lf 1007715)) (lf 963856091493089308))) (node (node (node (lf 10134560903) (lf 109964250579008) (lf 10134560903) (lf 10134560903)) (node (lf 16711622825) (lf 1135039058096914462) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195679) (lf 8707908112678497615880) (lf 123710025195679) (lf 123710025195679)) (node (lf 140203706269886) (lf 8191345268403510935620) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7895918115861830975622) (lf 139654084452478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532537) (lf 138554572636284) (lf 532537) (lf 532537)) (node (lf 9003074085041039229124) (lf 90169483231246) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473719)) (node (node (lf 15101075609) (lf 9150539907251877609496) (lf 15101075609) (lf 15101075609)) (node (lf 1695823) (lf 1080987068756918336) (lf 1695823) (lf 1695823)) (node (lf 200119438647402) (lf 130852219371546) (lf 200119438647402) (lf 200119438647402)) (lf 3449251)) (node (node (lf 1044936279962468488) (lf 1080969474154692636) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122060220809414) (lf 7305541231908302716936) (lf 122060220809414) (lf 122060220809414)) (node (lf 7852564533) (lf 8560172040397571784730) (lf 7852564533) (lf 7852564533)) (lf 954870333990141982))) (node (node (node (lf 11342651529) (lf 117661167542358) (lf 11342651529) (lf 11342651529)) (node (lf 68723839311931) (lf 1080969474959999016) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 107761535320076) (lf 6510338141) (lf 6510338141)) (node (lf 3318163) (lf 8191345275000580702288) (lf 3318163) (lf 3318163))) (node (node (lf 8043618171440365453450) (lf 8412417942723020161048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111478853765) (lf 1080987067548958766) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166999206) (lf 6936714440123032567822) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211591)) (node (node (lf 125906229436579) (lf 1117024659184746520) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714439) (lf 1135030264822464608) (lf 16040714439) (lf 16040714439)) (node (lf 1135039063399366828) (lf 1818718) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 810731505138958360)) (node (node (lf 131404458745999) (lf 1080987066340999196) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 1114120) (lf 1794139) (lf 1794139)) (node (lf 136905574121656) (lf 8191237164420267802660) (lf 136905574121656) (lf 136905574121656)) (lf 131952670171176)))) (node (node (node (node (lf 1597575) (lf 864786795295408174) (lf 1597575) (lf 1597575)) (node (lf 134153036562613) (lf 7895990176750040891422) (lf 134153036562613) (lf 134153036562613)) (node (lf 12839492374438441861204) (lf 8781388844198808289288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389501021) (lf 130855037943876) (lf 8389501021) (lf 8389501021))) (node (node (lf 9961593105863866925062) (lf 1144030866671910996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 139100905906333) (lf 9150620980841263448104) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 120955675049996) (lf 15504007331) (lf 15504007331)) (lf 3391763)) (node (node (lf 17044242358287) (lf 954857689203769368) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 1117024661063794740) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803301) (lf 7305793436785970806798) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)) (node (node (lf 11342766243) (lf 810742501396086812) (lf 11342766243) (lf 11342766243)) (node (lf 1080987069898670280) (lf 1135039061855010902) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9372026984762097385646) (lf 127556637229126) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 878288799225069596))) (node (node (node (lf 13221568645) (lf 1116999922052169780) (lf 13221568645) (lf 13221568645)) (node (lf 4362543145) (lf 8265105202209998159902) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 8707745983091911983112) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1139544861982818492) (lf 7305793462074738245692) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1237015) (lf 1144037463741677664) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 1135012670757371968) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 8117504218126684389388) (lf 130307497681061) (lf 130307497681061)) (lf 3260721)) (node (node (lf 1302685) (lf 8264979098121896673304) (lf 1302685) (lf 1302685)) (node (lf 876635) (lf 9150593969139103825978) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 8707908115977032499214) (lf 8255283307) (lf 8255283307)) (lf 3162479)) (node (node (lf 57727112224777) (lf 8264952078723155656732) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653364932) (lf 1117024664419237990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007251) (lf 130857453863016) (lf 2007251) (lf 2007251)) (lf 1026927927893983260))) (node (node (node (lf 11208351879) (lf 1008913531800387648) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751533025091610) (lf 131952939434024) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612375) (lf 78074720927756) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523849793) (lf 8781650085962545086532) (lf 8523849793) (lf 8523849793))) (node (node (lf 1261038683667218440) (lf 1144050657881211000) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 565315) (lf 1144052855360962684) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 108861181181966) (lf 61029942616135) (lf 61029942616135)) (lf 3391803)) (node (node (lf 11208532131) (lf 9150548914451132366872) (lf 11208532131) (lf 11208532131)) (node (lf 5436465167) (lf 1117024661869101120) (lf 5436465167) (lf 5436465167)) (node (lf 132507057873069) (lf 108862657576996) (lf 132507057873069) (lf 132507057873069)) (lf 3416479)) (node (node (lf 130303739076749) (lf 954873082634993692) (lf 130303739076749) (lf 130303739076749)) (node (lf 999917328870719638) (lf 8559919828922833928200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114389) (lf 8191345245313766752282) (lf 16712114389) (lf 16712114389)) (lf 1116979578335592478))) (node (node (node (lf 106507) (lf 126457260564582) (lf 106507) (lf 106507)) (node (lf 35738221977629) (lf 131954818482216) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 122055186694156) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 8781650092559614853200) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 9297861658262689251352) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026930679425286276) (lf 8486529190285791756334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 8191093037137563779086) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 125906229469349) (lf 6420178592157042720796) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040714383) (lf 138554572865660) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 107764756545596) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 878307490654584856)) (node (node (lf 130854635823246) (lf 8486529180390187106332) (lf 130854635823246) (lf 130854635823246)) (node (lf 14967087323) (lf 114358336749576) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 8707755005684329529380) (lf 2056315) (lf 2056315)) (lf 1135014319756378152))))) (node (node (node (node (node (lf 286727) (lf 105564660129856) (lf 286727) (lf 286727)) (node (lf 167130062766120) (lf 9298194926834138529820) (lf 167130062766120) (lf 167130062766120)) (node (lf 16846151899) (lf 130851011411976) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 8781641061171104284708) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 138551888470140) (lf 1269899) (lf 1269899)) (node (lf 106115557187757) (lf 8265105207707556298792) (lf 106115557187757) (lf 106115557187757)) (node (lf 794705) (lf 8191048000041778364428) (lf 794705) (lf 794705)) (lf 3195149)) (node (node (lf 1279072875734867980) (lf 8264852997332330070040) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 12027736546106338197510) (lf 1144046258425413678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621353597059760168) (lf 108861181181966) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293521)) (node (node (lf 125906229436549) (lf 9150296715071022415900) (lf 125906229436549) (lf 125906229436549)) (node (lf 22549241934) (lf 9150548947436481200212) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735759) (lf 127555966140476) (lf 140203907735759) (lf 140203907735759)) (lf 1008889888743620632))) (node (node (node (lf 1597587) (lf 131953073414190) (lf 1597587) (lf 1597587)) (node (lf 1515687) (lf 8412526032412612132894) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 122054918258696) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 129755660517446) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1171593) (lf 1026943873429831776) (lf 1171593) (lf 1171593)) (node (lf 9298010295745849426076) (lf 864790096044884020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930430971973) (lf 7231970430594467725324) (lf 59930430971973) (lf 59930430971973)) (lf 3391773)) (node (node (lf 10671579287) (lf 9297942723055982067736) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 7896071256936496496698) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 8117459183229922230286) (lf 136905372803273) (lf 136905372803273)) (lf 3424615)) (node (node (lf 11745419399) (lf 1135001674567352348) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 1117024664016584800) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856721) (lf 127557308317776) (lf 132507057856721) (lf 132507057856721)) (lf 878304192388087836))) (node (node (node (lf 1006706695) (lf 1008908580441292858) (lf 1006706695) (lf 1006706695)) (node (lf 12953526453) (lf 9150593953745941037086) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 8191291192222633558024) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523604031) (lf 8781695117560772362300) (lf 8523604031) (lf 8523604031))) (node (node (lf 10268893331) (lf 1135033559263707238) (lf 10268893331) (lf 10268893331)) (node (lf 12819226783) (lf 131955623821396) (lf 12819226783) (lf 12819226783)) (node (lf 134705812644037) (lf 8781641047976964751372) (lf 134705812644037) (lf 134705812644037)) (lf 3424565)) (node (node (lf 15101075615) (lf 1080969473886257176) (lf 15101075615) (lf 15101075615)) (node (lf 1695883) (lf 9298276008120105762874) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 103364428267546) (lf 16846266603) (lf 16846266603)) (lf 3342703)) (node (node (lf 128104447402149) (lf 8264979100320919928860) (lf 128104447402149) (lf 128104447402149)) (node (lf 134155184283844) (lf 1144052859924365436) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007157) (lf 103364428267546) (lf 2007157) (lf 2007157)) (lf 1116999920441557020))) (node (node (node (lf 22541666164741) (lf 1116999922857476160) (lf 22541666164741) (lf 22541666164741)) (node (lf 137451705696443) (lf 8264952085320225423400) (lf 137451705696443) (lf 137451705696443)) (node (lf 9371954918371161194702) (lf 8559928838321111941132) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389599297) (lf 8781587036667273412678) (lf 8389599297) (lf 8389599297))) (node (node (lf 120407060603027) (lf 774704908015468568) (lf 120407060603027) (lf 120407060603027)) (node (lf 1859779) (lf 8486340039101441851438) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 129751902421006) (lf 128108608643271) (lf 128108608643271)) (lf 3178821)) (node (node (lf 10773132748219717271556) (lf 9150593950447406153752) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6375989263) (lf 131955624050772) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823917) (lf 129753378816036) (lf 132507057823917) (lf 132507057823917)) (lf 3309953)) (node (node (lf 129754989961356) (lf 8265105201110486532124) (lf 129754989961356) (lf 129754989961356)) (node (lf 6510272537) (lf 6936615357632695353352) (lf 6510272537) (lf 6510272537)) (node (lf 16443547861) (lf 114360215797796) (lf 16443547861) (lf 16443547861)) (lf 107213927809064)))) (node (node (node (node (lf 1138821) (lf 123158389948512) (lf 1138821) (lf 1138821)) (node (lf 1387172460931514421) (lf 9298275991627431346204) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 9224371956933029675162) (lf 90169080578056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 127555966140476) (lf 17114816731) (lf 17114816731))) (node (node (lf 147336437276682) (lf 1008922877850550356) (lf 147336437276682) (lf 147336437276682)) (node (lf 106115557138589) (lf 1080987067146305576) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101305041) (lf 7305649320498383061004) (lf 15101305041) (lf 15101305041)) (lf 3326221)) (node (node (lf 121506572230797) (lf 9297870665461944008728) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 9150422829054728552500) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 127552879132686) (lf 136904835916005) (lf 136904835916005)) (lf 3277149)) (node (node (lf 8412526037914533249156) (lf 8264898035527627112476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027448521) (lf 1117024663211278420) (lf 14027448521) (lf 14027448521)) (node (lf 140203773452495) (lf 114362363281476) (lf 140203773452495) (lf 140203773452495)) (lf 131954482806808))) (node (node (node (lf 872488965) (lf 1135014320159031342) (lf 872488965) (lf 872488965)) (node (lf 1368215) (lf 7822257243650597011486) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 7231970428395444469768) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 130855843250256) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1712265) (lf 131956428505155) (lf 1712265) (lf 1712265)) (node (lf 4362592287) (lf 864793394579767354) (lf 4362592287) (lf 4362592287)) (node (lf 59930162274341) (lf 7305793435686459179020) (lf 59930162274341) (lf 59930162274341)) (lf 3490079)) (node (node (lf 10671546511) (lf 8412526029114077249560) (lf 10671546511) (lf 10671546511)) (node (lf 1044949476249747652) (lf 131954818629690) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579048063144) (lf 8781541969884674048014) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309929)) (node (node (lf 1384489) (lf 8486285986010308657180) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 9372063005305799114848) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124957392) (lf 127558113624156) (lf 132507124957392) (lf 132507124957392)) (lf 109964250284060))) (node (node (node (lf 1543626759) (lf 1116999922454822970) (lf 1543626759) (lf 1543626759)) (node (lf 12953526441) (lf 9150620975343705309214) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 8707854069482969071624) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204511707358) (lf 8560181070686570725444) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10671546503) (lf 138554572365948) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 1135030262943416416) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 8707908114877520871436) (lf 134706081079461) (lf 134706081079461)) (lf 3359031)) (node (node (lf 1843357) (lf 1117002668952191000) (lf 1843357) (lf 1843357)) (node (lf 1794187) (lf 1080980471687053376) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 120956614574106) (lf 1941613) (lf 1941613)) (lf 3473779)) (node (node (lf 828755251310133384) (lf 7822284264148849655836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 122609976631495) (lf 6051162634893771505672) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8117414153830718210074) (lf 8389566549) (lf 8389566549)) (lf 1144021518205829148))) (node (node (node (lf 1188972293469052932) (lf 1144021520621748288) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1548349) (lf 8486340035802906968104) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 90169349013516) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1729451534465105984) (lf 8560289158177139441734) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 6862900449933387776138) (lf 7822122132363240767512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459221259480481796) (lf 8265096203806836424750) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143526599) (lf 7231817309306648477710) (lf 131407143526599) (lf 131407143526599)) (lf 3293509)) (node (node (lf 125905424130211) (lf 9298185917435860516888) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040730831) (lf 1117010368754810966) (lf 16040730831) (lf 16040730831)) (node (lf 1080994218402152620) (lf 1622086) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 711652313336627224)) (node (node (lf 4228243471) (lf 9150548916650155622428) (lf 4228243471) (lf 4228243471)) (node (lf 8120868889) (lf 8781289765007005958152) (lf 8120868889) (lf 8120868889)) (node (lf 2039929) (lf 7305757420083579682852) (lf 2039929) (lf 2039929)) (lf 1008898684836642856)))) (node (node (node (node (lf 1138823) (lf 136350985707640) (lf 1138823) (lf 1138823)) (node (lf 134702859460773) (lf 8264898036627138740254) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 8117306057544056471560) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 120959433146436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 774704907278172292) (lf 1117009268907638868) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 139101174472861) (lf 1080989266169593896) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 107761535320076) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 121508719730829) (lf 8264898033328603856920) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486430125394151096454) (lf 1080987067951611956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 8117414147233648443406) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 3154452519) (lf 9150341751067296202780) (lf 3154452519) (lf 3154452519)) (node (lf 15101206729) (lf 9150593984532266614870) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017710) (lf 114362497499206) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1135014318682636312))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 3825639465) (lf 9150422816960100646942) (lf 3825639465) (lf 3825639465)) (node (lf 139103053717661) (lf 8117450172732132589576) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054703804) (lf 127558247841886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14161207443) (lf 1135030260728823904) (lf 14161207443) (lf 14161207443)) (node (lf 8523341855) (lf 109964049088576) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425541) (lf 8560181039900245147660) (lf 128108474425541) (lf 128108474425541)) (lf 3457321)) (node (node (lf 14966841503) (lf 7084387477402337886232) (lf 14966841503) (lf 14966841503)) (node (lf 1044949476249747592) (lf 8412724206189379584058) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 8781641049076476379150) (lf 1925227) (lf 1925227)) (lf 3260781)) (node (node (lf 2751766537) (lf 6862999529118679597084) (lf 2751766537) (lf 2751766537)) (node (lf 7852433477) (lf 1117024664285020260) (lf 7852433477) (lf 7852433477)) (node (lf 1666398940121808978) (lf 129757271130206) (lf 1666398940121808978) (lf 1666398940121808978)) (lf 963877533110681628))) (node (node (node (lf 11208302727) (lf 954870336271843392) (lf 11208302727) (lf 11208302727)) (node (lf 16711622809) (lf 9298275992726942973982) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 8781695088973470040072) (lf 140202833862871) (lf 140202833862871)) (node (lf 1148555359906676926) (lf 8560280149878373056580) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1253401) (lf 1135043454868357240) (lf 1253401) (lf 1253401)) (node (lf 12953575613) (lf 139654084264062) (lf 12953575613) (lf 12953575613)) (node (lf 9003074085041039229092) (lf 1163278) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506487)) (node (node (lf 1843393) (lf 9298113859841822457880) (lf 1843393) (lf 1843393)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 200119438647396) (lf 1343524) (lf 200119438647396) (lf 200119438647396)) (lf 3187075)) (node (node (lf 1044936279962452104) (lf 9150449837458353291292) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122060220809366) (lf 7674476113383164837896) (lf 122060220809366) (lf 122060220809366)) (node (lf 7852433461) (lf 8707755000186771390490) (lf 7852433461) (lf 7852433461)) (lf 1008893187278503966))) (node (node (node (lf 13490135177) (lf 123158725222496) (lf 13490135177) (lf 13490135177)) (node (lf 33539064504349) (lf 954873083440300072) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051153) (lf 108861046964236) (lf 53332690051153) (lf 53332690051153)) (node (lf 3514795) (lf 8560280156475442823248) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 8486204919017992585240) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907571875973) (lf 9150593962542034059310) (lf 125907571875973) (lf 125907571875973)) (node (lf 1044962122311188646) (lf 7231862345302922264590) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227975)) (node (node (lf 99517413531813) (lf 1135039057694261272) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893165199) (lf 131956697792612) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 1900648) (lf 1957999) (lf 1957999)) (lf 837753102903230488)) (node (node (lf 104465350049934) (lf 9150593952646429409308) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376104027) (lf 103363220307976) (lf 6376104027) (lf 6376104027)) (node (lf 16712106168) (lf 8781532974780047196196) (lf 16712106168) (lf 16712106168)) (lf 131954482937896)))) (node (node (node (node (lf 1204363) (lf 878307492130979886) (lf 1204363) (lf 1204363)) (node (lf 134152768102564) (lf 8264925058224903012382) (lf 134152768102564) (lf 134152768102564)) (node (lf 12839366271999406669852) (lf 103363220307976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389500989) (lf 114362497499206) (lf 8389500989) (lf 8389500989))) (node (node (lf 9961593105864873598986) (lf 1008923977362178134) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7084401006900703232156) (lf 1117024660258488360) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 122055186694156) (lf 15772442787) (lf 15772442787)) (lf 3375385)) (node (node (lf 52228882915343) (lf 1008900884732313624) (lf 52228882915343) (lf 52228882915343)) (node (lf 128106595147973) (lf 1135039059573309492) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 8117450176030667472910) (lf 132506789388489) (lf 132506789388489)) (lf 3457381)) (node (node (lf 11745435815) (lf 837764099160358940) (lf 11745435815) (lf 11745435815)) (node (lf 5839167571) (lf 1144046261109768278) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 129755660517446) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 783712106397941788))) (node (node (node (lf 11074117765) (lf 1135014320561684532) (lf 11074117765) (lf 11074117765)) (node (lf 4362543129) (lf 9298122870339612098590) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 8117459179931387346952) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089087) (lf 8117450201319434911804) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 131956697751652) (lf 2080579607) (lf 2080579607)) (node (lf 17114341567) (lf 1144019870012129344) (lf 17114341567) (lf 17114341567)) (node (lf 125909316706469) (lf 8191291194421656813580) (lf 125909316706469) (lf 125909316706469)) (lf 3309873)) (node (node (lf 1302681) (lf 8412553050711841521688) (lf 1302681) (lf 1302681)) (node (lf 12175328519692063621130) (lf 9298167921729048674362) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449960547) (lf 8781695092272004923406) (lf 7449960547) (lf 7449960547)) (lf 3211631)) (node (node (lf 3825541129) (lf 8486313007608072929308) (lf 3825541129) (lf 3825541129)) (node (lf 120960574963908) (lf 1135039062928752742) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056419) (lf 130857722298476) (lf 2056419) (lf 2056419)) (lf 1035913685531148316))) (node (node (node (lf 13355835527) (lf 1035935129564659776) (lf 13355835527) (lf 13355835527)) (node (lf 105016045559963) (lf 6641611585233067819048) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099679) (lf 7231763265011608305676) (lf 122610245099679) (lf 122610245099679)) (node (lf 8523817057) (lf 8781695121958818873412) (lf 8523817057) (lf 8523817057))) (node (node (lf 10268893321) (lf 1144052853146370172) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 8486313017503677579310) (lf 581699) (lf 581699)) (node (lf 13208364209916567371814) (lf 114358739402766) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3440955)) (node (node (lf 15235063971) (lf 9298122867041077215256) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 1135039060378615872) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 114360215797796) (lf 139104127639781) (lf 139104127639781)) (lf 3539325)) (node (node (lf 130304812884109) (lf 1008916278163537948) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272597) (lf 8707493781512778776584) (lf 6510272597) (lf 6510272597)) (node (lf 16712114357) (lf 8707908122574102265882) (lf 16712114357) (lf 16712114357)) (lf 1116999920575774750))) (node (node (node (lf 122891) (lf 16107765899) (lf 122891) (lf 122891)) (node (lf 68723839311925) (lf 1135017068535447592) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 127552744914956) (lf 6510338129) (lf 6510338129)) (node (lf 3211529) (lf 8560289170271767347292) (lf 3211529) (lf 3211529))) (node (node (lf 51131384569883) (lf 6198817661073102192664) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412670170696942895236) (lf 9150620984139798331438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 8707601871202370748430) (lf 66527500755045) (lf 66527500755045)) (lf 3195211)) (node (node (lf 125905424130181) (lf 6641539521041959993372) (lf 125905424130181) (lf 125905424130181)) (node (lf 8781650092566125265038) (lf 139654084493438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538181550126) (lf 108864268189756) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 109964250251288)) (node (node (lf 1071961176664227982) (lf 1080989265364287516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 120955406614536) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 8781541981979301953572) (lf 8523849851) (lf 8523849851)) (lf 95669055479854))))) (node (node (node (node (node (lf 548871) (lf 107215270019136) (lf 548871) (lf 548871)) (node (lf 20401618984) (lf 1117024659453181980) (lf 20401618984) (lf 20401618984)) (node (lf 14967070875) (lf 84671522357256) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 8781650068370359042084) (lf 16980599003) (lf 16980599003))) (node (node (lf 1155085) (lf 139651400097918) (lf 1155085) (lf 1155085)) (node (lf 139101174472891) (lf 9150548923247225389096) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212113) (lf 90169349013516) (lf 123710025212113) (lf 123710025212113)) (lf 3244301)) (node (node (lf 10537361549) (lf 8412426949922274918424) (lf 10537361549) (lf 10537361549)) (node (lf 127008023060679) (lf 7822257255745224917044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598311464) (lf 114358739402766) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3342673)) (node (node (lf 6641602578041397330052) (lf 9297870667660967264284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 184724396580942) (lf 1080987070099095636) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 129754989428796) (lf 140203907735727) (lf 140203907735727)) (lf 1008913529116033048))) (node (node (node (lf 1597603) (lf 131954482987054) (lf 1597603) (lf 1597603)) (node (lf 1515671) (lf 8486313008707584557086) (lf 1515671) (lf 1515671)) (node (lf 123709890977949) (lf 127552476479496) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180221) (lf 120960238452816) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1712271) (lf 1035951072684589152) (lf 1712271) (lf 1712271)) (node (lf 9298023808193998979228) (lf 109963243782196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971941) (lf 7305757406889440149516) (lf 59930430971941) (lf 59930430971941)) (lf 3490077)) (node (node (lf 10671579279) (lf 6862999526919656341528) (lf 10671579279) (lf 10671579279)) (node (lf 128107132035269) (lf 8265006138411358617658) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 8191246159524894654478) (lf 136905372803241) (lf 136905372803241)) (lf 3457383)) (node (node (lf 15503581351) (lf 6641611578635998052380) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 1135039062526099552) (lf 14698602707) (lf 14698602707)) (node (lf 132507124990184) (lf 129756331606096) (lf 132507124990184) (lf 132507124990184)) (lf 864776899690758172))) (node (node (node (lf 1543577607) (lf 1008913531397734458) (lf 1543577607) (lf 1543577607)) (node (lf 12416622761) (lf 9298167906335885885470) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 8560226073697495678984) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429659287) (lf 1135033563021803622) (lf 14429659287) (lf 14429659287)) (node (lf 17114325167) (lf 1117009267364134996) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 8560289126291302236172) (lf 134705812644005) (lf 134705812644005)) (lf 3473717)) (node (node (lf 1286297) (lf 9298023787849274884120) (lf 1286297) (lf 1286297)) (node (lf 1794243) (lf 954873085050912832) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 107762474844186) (lf 16040943843) (lf 16040943843)) (lf 3482023)) (node (node (lf 101716168319113) (lf 9150422815860589019164) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761367) (lf 5239505895649074839560) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 107762474844186) (lf 8121131093) (lf 8121131093)) (lf 1134992877333479452))) (node (node (node (lf 1188963496369373188) (lf 1135012668542779456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1126004373065261210) (lf 8486313014205142695976) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8265145767599913156766) (lf 8707502790911056789516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389402689) (lf 8191345269503022563398) (lf 8389402689) (lf 8389402689))) (node (node (lf 120409073885339) (lf 6420169582758764707864) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 130851414065166) (lf 131407277777095) (lf 131407277777095)) (lf 3195205)) (node (node (lf 10773348921001831055364) (lf 9298167903037351002136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449731087) (lf 1117009269243183188) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091565) (lf 130852890460196) (lf 139104396091565) (lf 139104396091565)) (lf 3342721)) (node (node (lf 1062952877763625100) (lf 8412679153700431380508) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120885273) (lf 7231763262812585050120) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 120957285662756) (lf 16443547829) (lf 16443547829)) (lf 878307491728326696)))) (node (node (node (node (lf 1204357) (lf 125357413204068) (lf 1204357) (lf 1204357)) (node (lf 1387172460663054372) (lf 9372062967922403770396) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1810525) (lf 6936714436824497684488) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 130854501072956) (lf 17114816699) (lf 17114816699))) (node (node (lf 1206980094170578948) (lf 131955623551060) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 139101174472885) (lf 9150593959243499175976) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095056) (lf 8191093036038052151308) (lf 123709958095056) (lf 123709958095056)) (lf 3162383)) (node (node (lf 12684861581) (lf 6641584554839210524696) (lf 12684861581) (lf 12684861581)) (node (lf 127008023044231) (lf 7822284277342989189172) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608659657) (lf 130851414065166) (lf 128108608659657) (lf 128108608659657)) (lf 3342685)) (node (node (lf 8412526040113556504708) (lf 8412471988117571960860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101206735) (lf 1144046260975550548) (lf 15101206735) (lf 15101206735)) (node (lf 140203773452463) (lf 120959433146436) (lf 140203773452463) (lf 140203773452463)) (lf 1116976279800709144))) (node (node (node (lf 2483101701) (lf 878304193998700596) (lf 2483101701) (lf 2483101701)) (node (lf 104465954029718) (lf 8264979101420431556638) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218709) (lf 8117414143935113560072) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 122060555403356) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 114358739894408) (lf 131956429316192) (lf 114358739894408) (lf 114358739894408)) (node (lf 4228341807) (lf 109963646435386) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 8560172032700990390284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457315)) (node (node (lf 14966579351) (lf 8486313005409049673752) (lf 14966579351) (lf 14966579351)) (node (lf 936859236700815496) (lf 1117002671233892410) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8855486620552901755048) (lf 8117504219226196017166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178861)) (node (node (lf 2751782949) (lf 1080959578549895196) (lf 2751782949) (lf 2751782949)) (node (lf 1744981) (lf 9372081019704308629600) (lf 1744981) (lf 1744981)) (node (lf 132506990739664) (lf 129757136912476) (lf 132506990739664) (lf 132506990739664)) (lf 954848892238331932))) (node (node (node (lf 2617368583) (lf 1135014320964337722) (lf 2617368583) (lf 2617368583)) (node (lf 16711688377) (lf 9298194927933650157598) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 8560289124092278980616) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204511707326) (lf 8781541999571487998020) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14429708439) (lf 138554572824700) (lf 14429708439) (lf 14429708439)) (node (lf 532543) (lf 1144037462198173792) (lf 532543) (lf 532543)) (node (lf 130307497435301) (lf 8781713105571002810380) (lf 130307497435301) (lf 130307497435301)) (lf 3408183)) (node (node (lf 1581209) (lf 7896161310237346398232) (lf 1581209) (lf 1581209)) (node (lf 1925259) (lf 9298113881832055013440) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 127553684439066) (lf 68726792478821) (lf 68726792478821)) (lf 3539315)) (node (node (lf 1044936279962468516) (lf 7896071240443822080028) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976631447) (lf 76974940848136) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 8560136011600552755226) (lf 8389566517) (lf 8389566517)) (lf 878307491057238046))) (node (node (node (lf 11342520455) (lf 116561655914580) (lf 11342520455) (lf 11342520455)) (node (lf 35738222026805) (lf 9150422822457658785832) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1146892) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1729450434685042752) (lf 8781650087062056714310) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 8043492070650799079562) (lf 7895909108658213191704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910645915652) (lf 1080980470479093806) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 8117261024846317568014) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)) (node (node (lf 99517413499043) (lf 9150620972045170425880) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027448463) (lf 131956429357152) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399415980) (lf 1704016) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 878288798956634136)) (node (node (lf 7449468943) (lf 8412724189696705167388) (lf 7449468943) (lf 7449468943)) (node (lf 8120967193) (lf 84671522357256) (lf 8120967193) (lf 8120967193)) (node (lf 991337) (lf 7305793448880598712356) (lf 991337) (lf 991337)) (lf 1008913530189774888)))) (node (node (node (node (lf 1204359) (lf 136352529481848) (lf 1204359) (lf 1204359)) (node (lf 103366442524836) (lf 9150341752166807830558) (lf 103366442524836) (lf 103366442524836)) (node (lf 68725987057693) (lf 8191093033839028895752) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 122058944790596) (lf 2072701) (lf 2072701))) (node (node (lf 1171471) (lf 1135023663659057236) (lf 1171471) (lf 1171471)) (node (lf 139100905971885) (lf 9298185926231953539112) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 108861046964236) (lf 15369789603) (lf 15369789603)) (lf 3293455)) (node (node (lf 990895282651873420) (lf 8486258962213521129496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 8560136005003482988558) (lf 136904835915977) (lf 136904835915977)) (lf 3514795)) (node (node (lf 6912548903) (lf 9297915703657241051164) (lf 6912548903) (lf 6912548903)) (node (lf 16174948553) (lf 9371954913417183887446) (lf 16174948553) (lf 16174948553)) (node (lf 8855513644349823500462) (lf 120959567364166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1144021517937393688))) (node (node (node (lf 4630814725) (lf 131954483036212) (lf 4630814725) (lf 4630814725)) (node (lf 3825639449) (lf 9150449838557864919070) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520916) (lf 8191237149027105013768) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1139548161054572732) (lf 130857453863016) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 12953575611) (lf 1008911881190768704) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 8707754992490189996044) (lf 128108474425509) (lf 128108474425509)) (lf 3178801)) (node (node (lf 105014032031887) (lf 900822190256504856) (lf 105014032031887) (lf 105014032031887)) (node (lf 1044949476249731208) (lf 8486511182484352008250) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 8560289127390813863950) (lf 7449976939) (lf 7449976939)) (lf 3309933)) (node (node (lf 7046766629) (lf 7084360458003596869660) (lf 7046766629) (lf 7046766629)) (node (lf 121510330785989) (lf 1135039062794535012) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056437) (lf 130856782774366) (lf 2056437) (lf 2056437)) (lf 1008892087766876188))) (node (node (node (lf 13355786375) (lf 963877535526600768) (lf 13355786375) (lf 13355786375)) (node (lf 9150449853405299277976) (lf 109962706878504) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 78074720927756) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849849) (lf 8781641078763290329156) (lf 8523849849) (lf 8523849849))) (node (node (lf 1677910025) (lf 1135043458626453624) (lf 1677910025) (lf 1677910025)) (node (lf 12953559225) (lf 1135043457082949752) (lf 12953559225) (lf 12953559225)) (node (lf 9003056068993060733092) (lf 103363622961166) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522871)) (node (node (lf 1008911880251736216) (lf 8265105198911463276568) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 6376005711) (lf 9298167925027583557696) (lf 6376005711) (lf 6376005711)) (node (lf 132507057873125) (lf 103365099356196) (lf 132507057873125) (lf 132507057873125)) (lf 3219847)) (node (node (lf 103915460010125) (lf 9298023790048298139676) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211594469526) (lf 8117197971152999383048) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980582645) (lf 8117504225823265783834) (lf 16980582645) (lf 16980582645)) (lf 1008913529518686238))) (node (node (node (lf 13490266249) (lf 123158725681248) (lf 13490266249) (lf 13490266249)) (node (lf 68723570860085) (lf 963880282695057448) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 114358605185036) (lf 6510338141) (lf 6510338141)) (node (lf 3547567) (lf 8781641085360360095824) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 1080949682676662296) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404162) (lf 9298167915131978907694) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1071984270166769830) (lf 7305649321597894688782) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3260743)) (node (node (lf 95119098552453) (lf 1144046256949018648) (lf 95119098552453) (lf 95119098552453)) (node (lf 16040845519) (lf 131956832010342) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182222) (lf 1933420) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 878304192119652376)) (node (node (lf 130854635823270) (lf 9298167905236374257692) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869851) (lf 107761266884616) (lf 6241869851) (lf 6241869851)) (node (lf 136905574121656) (lf 7674737337554715590692) (lf 136905574121656) (lf 136905574121656)) (lf 1116985075893731368)))) (node (node (node (node (lf 1335435) (lf 109964250431534) (lf 1335435) (lf 1335435)) (node (lf 134153036538020) (lf 6862999530218191224862) (lf 134153036538020) (lf 134153036538020)) (node (lf 12839492374438441861148) (lf 107761266884616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389369917) (lf 120959567364166) (lf 8389369917) (lf 8389369917))) (node (node (lf 11745353871) (lf 131955758227542) (lf 11745353871) (lf 11745353871)) (node (lf 9298023808194401697964) (lf 1135039058768003112) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 127552744914956) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408153)) (node (node (lf 52228882882575) (lf 131952939302936) (lf 52228882882575) (lf 52228882882575)) (node (lf 110514274869385) (lf 1144046258828066868) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 8191237152325639897102) (lf 132506789388457) (lf 132506789388457)) (lf 3539301)) (node (node (lf 15503532199) (lf 864785696924631068) (lf 15503532199) (lf 15503532199)) (node (lf 6107603027) (lf 1080989269927690336) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107241) (lf 130855172161606) (lf 132507192107241) (lf 132507192107241)) (lf 878297595318222876))) (node (node (node (lf 13221601413) (lf 1144021519816441908) (lf 13221601413) (lf 13221601413)) (node (lf 8120705081) (lf 8412724190796216795166) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 8191246156226359771144) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8523833439) (lf 8560172059089269456956) (lf 8523833439) (lf 8523833439))) (node (node (lf 5838675991) (lf 1135032463510175844) (lf 5838675991) (lf 5838675991)) (node (lf 12819325103) (lf 123158725492832) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 8560226075896518934540) (lf 134706081112293) (lf 134706081112293)) (lf 3326257)) (node (node (lf 12953313433) (lf 8486340027006813945880) (lf 12953313433) (lf 12953313433)) (node (lf 1695939) (lf 9150611983537613340730) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 8781713106670514438158) (lf 8255299691) (lf 8255299691)) (lf 3260783)) (node (node (lf 7046766601) (lf 9150395794262824747036) (lf 7046766601) (lf 7046766601)) (node (lf 134155184283858) (lf 9298276032309361573990) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403)) (lf 1035935127148740636))) (node (node (node (lf 13355901063) (lf 131954281373760) (lf 13355901063) (lf 13355901063)) (node (lf 138001528627387) (lf 6862972514117985091624) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 7305550241306580729868) (lf 140202699612319) (lf 140202699612319)) (node (lf 8523817025) (lf 8117504250012521594950) (lf 8523817025) (lf 8523817025))) (node (node (lf 12416393353) (lf 1144052856904466556) (lf 12416393353) (lf 12416393353)) (node (lf 1614019) (lf 7822257252446690033710) (lf 1614019) (lf 1614019)) (node (lf 13208337187768711561254) (lf 120955809267726) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3506491)) (node (node (lf 124255955353763) (lf 8412724187497681911832) (lf 124255955353763) (lf 124255955353763)) (node (lf 7449731143) (lf 1144046259633373248) (lf 7449731143) (lf 7449731143)) (node (lf 130307900350637) (lf 120957285662756) (lf 130307900350637) (lf 130307900350637)) (lf 3383707)) (node (node (lf 103365704188044) (lf 131954818383900) (lf 103365704188044) (lf 103365704188044)) (node (lf 8120885333) (lf 78074452492296) (lf 8120885333) (lf 8120885333)) (node (lf 16980549861) (lf 103365099356196) (lf 16980549861) (lf 16980549861)) (lf 1134993976845107230))) (node (node (node (lf 221195) (lf 16107765955) (lf 221195) (lf 221195)) (node (lf 68723839311901) (lf 7896161319033439420456) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 129751768203276) (lf 6510321745) (lf 6510321745)) (node (lf 3227913) (lf 8781650099156684619868) (lf 3227913) (lf 3227913))) (node (node (lf 51131384569869) (lf 6420178589958019465240) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 9298194936729743179822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 8781388847497343172622) (lf 57731273498665) (lf 57731273498665)) (lf 3178833)) (node (node (lf 99517413499013) (lf 7895918118056491204636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 1135043458961997944) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 114361826410556) (lf 140203907735787) (lf 140203907735787)) (lf 954846693215076376)) (node (node (lf 4362461225) (lf 9150611967044938924060) (lf 4362461225) (lf 4362461225)) (node (lf 16846135515) (lf 122054918258696) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 8117504231320823922724) (lf 8389615675) (lf 8389615675)) (lf 107214062059566))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561320181844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387141674337476644) (lf 1135039057962696732) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14698569883) (lf 7674539163777948139528) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 107764756545596) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206980094170578948) (lf 963886881576763476) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 139100906021037) (lf 8412724196293774934056) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321437) (lf 6936714439023520940044) (lf 15101321437) (lf 15101321437)) (lf 3260685)) (node (node (lf 12684861595) (lf 8486213926217247342616) (lf 12684861595) (lf 12684861595)) (node (lf 118210990497927) (lf 8264979113515059462196) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361843598295080) (lf 120955809267726) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3227993)) (node (node (lf 8412526040113757855906) (lf 6420223628153316507676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 184724396580942) (lf 9150593983432754987092) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 130854501072956) (lf 131407411994799) (lf 131407411994799)) (lf 1035935126880305176))) (node (node (node (lf 7158066364012550996100) (lf 1116999921649516590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564839) (lf 9150395795362336374814) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 129751499767816) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 122059750096976) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1155209) (lf 131956428505099) (lf 1155209) (lf 1155209)) (node (lf 4362592315) (lf 1008905284121002036) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 8117414146134136815628) (lf 57731139018789) (lf 57731139018789)) (lf 3359007)) (node (node (lf 12819095707) (lf 7084360455804573614104) (lf 12819095707) (lf 12819095707)) (node (lf 114912455598217) (lf 1080969476167958586) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 8560181040999756775438) (lf 132506789159081) (lf 132506789159081)) (lf 3539303)) (node (node (lf 15503515783) (lf 7895990175650529263644) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 1144046261780856928) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 130855843250256) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 878307490923020316))) (node (node (node (lf 2617319431) (lf 131954483085370) (lf 2617319431) (lf 2617319431)) (node (lf 12416622745) (lf 9371954882630858309662) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 8191345235418162102280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 8117459212916736180292) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671546515) (lf 136355549110392) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 131956429127776) (lf 17114325151) (lf 17114325151)) (node (lf 128108474179749) (lf 8707863078881247084556) (lf 128108474179749) (lf 128108474179749)) (lf 3506485)) (node (node (lf 12953297049) (lf 963880281621315608) (lf 12953297049) (lf 12953297049)) (node (lf 1925315) (lf 131954818678848) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 108861986488346) (lf 16846282987) (lf 16846282987)) (lf 3359091)) (node (node (lf 128105521160357) (lf 9297996768450533867548) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839151175) (lf 76974940848136) (lf 5839151175) (lf 5839151175)) (node (lf 8121131061) (lf 127553684439066) (lf 8121131061) (lf 8121131061)) (lf 1135014318951071772))) (node (node (node (lf 1188972292462395396) (lf 1135014321366990912) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 137451571470490) (lf 9150395800859894513704) (lf 137451571470490) (lf 137451571470490)) (node (lf 9371954918371161194654) (lf 8781289767206029213708) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8120967233) (lf 8707854103567829532742) (lf 8120967233) (lf 8120967233))) (node (node (lf 120409073901723) (lf 6641530511643681980440) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459221260487139394) (lf 1080969475362652206) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777063) (lf 84671925010446) (lf 131407277777063) (lf 131407277777063)) (lf 3227973)) (node (node (lf 95119098552483) (lf 8486529178191163850776) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027448519) (lf 1135023667752697940) (lf 14027448519) (lf 14027448519)) (node (lf 139104127590573) (lf 1540156) (lf 139104127590573) (lf 139104127590573)) (lf 702645114081869848)) (node (node (lf 1433647) (lf 8486466129995403804700) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 8190993954647226564616) (lf 8120967253) (lf 8120967253)) (node (lf 16443416757) (lf 122056797306916) (lf 16443416757) (lf 16443416757)) (lf 109964250382376)))) (node (node (node (node (lf 1335429) (lf 16107536523) (lf 1335429) (lf 1335429)) (node (lf 103916265447589) (lf 9372080982320913285148) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605853) (lf 7231862342004387381256) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 108864805060676) (lf 16846250171) (lf 16846250171))) (node (node (lf 11610988677) (lf 131955624009812) (lf 11610988677) (lf 11610988677)) (node (lf 106115557073053) (lf 9298167911833444024360) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 8707601870102859120652) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 14832345229) (lf 6862945483724127797272) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489772093634) (lf 7896071253637961613364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659625) (lf 7231970431693979353102) (lf 128108608659625) (lf 128108608659625)) (lf 3162463)) (node (node (lf 8412526040113757855876) (lf 8486258964412544385052) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16174948559) (lf 9298276022413756923988) (lf 16174948559) (lf 16174948559)) (node (lf 140203773255855) (lf 127556503011396) (lf 140203773255855) (lf 140203773255855)) (lf 1116999920173121560))) (node (node (node (lf 4630585349) (lf 878307492533633076) (lf 4630585349) (lf 4630585349)) (node (lf 1515577) (lf 8412553054010376405022) (lf 1515577) (lf 1515577)) (node (lf 123709890928797) (lf 8560136001704948105224) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 127558113624156) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1234031379621265427) (lf 1117015862219309152) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 4228341791) (lf 1008908582655885370) (lf 4228341791) (lf 4228341791)) (node (lf 107598678058756990325784612) (lf 7674737324360576057356) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195173)) (node (node (lf 12819095695) (lf 9150395792063801491480) (lf 12819095695) (lf 12819095695)) (node (lf 8560226109437932765320) (lf 8486457139288823463994) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 8191345238716696985614) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195245)) (node (node (lf 2751782921) (lf 9150368772665060474908) (lf 2751782921) (lf 2751782921)) (node (lf 5704933445) (lf 1080990369707769956) (lf 5704933445) (lf 5704933445)) (node (lf 1007733) (lf 130856648556636) (lf 1007733) (lf 1007733)) (lf 954870333855924252))) (node (node (node (lf 4764852231) (lf 1144021520219095098) (lf 4764852231) (lf 4764852231)) (node (lf 12416524441) (lf 1117024659587399710) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 8781650052977196253192) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204511576254) (lf 8560226106682844512324) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14429642887) (lf 139654083993726) (lf 14429642887) (lf 14429642887)) (node (lf 532541) (lf 136355549380728) (lf 532541) (lf 532541)) (node (lf 134705543946405) (lf 84671925010446) (lf 134705543946405) (lf 134705543946405)) (lf 3424567)) (node (node (lf 1843353) (lf 8265096191712208519192) (lf 1843353) (lf 1843353)) (node (lf 1053962173398139018) (lf 9298122889031309770816) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 200118431989860) (lf 129752707727386) (lf 200118431989860) (lf 200118431989860)) (lf 3252619)) (node (node (lf 1044928033423917192) (lf 8265006121918684200988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122609976533143) (lf 7231754255613330292744) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 8781496940485470027802) (lf 7852564565) (lf 7852564565)) (lf 109964250300446))) (node (node (node (lf 13490004103) (lf 117661167083606) (lf 13490004103) (lf 13490004103)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 103363488743436) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8707908146763358076998) (lf 3195139) (lf 3195139))) (node (node (lf 8043618172539944263818) (lf 8264843990133075312664) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125908377215173) (lf 8486511175887282241582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1071984270166999238) (lf 90169483231246) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162439)) (node (node (lf 125905692565667) (lf 9298194924635115274264) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972615) (lf 1117015866312949856) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930598572) (lf 1802332) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107213927677976)) (node (node (lf 131403384938639) (lf 8486511165991677591580) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956272724) (lf 90169080578056) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712106216) (lf 8117450188125295378468) (lf 16712106216) (lf 16712106216)) (lf 131952669949963)))) (node (node (node (node (lf 1335431) (lf 139651064365182) (lf 1335431) (lf 1335431)) (node (lf 1098981675520925860) (lf 9297915704756752678942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718556701) (lf 8707601867903835865096) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615725) (lf 127556503011396) (lf 8389615725) (lf 8389615725))) (node (node (lf 9961593097067773902854) (lf 1135023667417153620) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 139100905971869) (lf 1080990365681238056) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 114358605185036) (lf 15772475619) (lf 15772475619)) (lf 3326223)) (node (node (lf 1302559) (lf 9150341748868272947224) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 8781496933888400261134) (lf 136904835915945) (lf 136904835915945)) (lf 3375461)) (node (node (lf 6912598055) (lf 9371702679952213475356) (lf 6912598055) (lf 6912598055)) (node (lf 16175079633) (lf 1117024663345496150) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762365821102) (lf 122059079008326) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 711654512359882780))) (node (node (node (lf 11074084997) (lf 1116991672963498036) (lf 11074084997) (lf 11074084997)) (node (lf 8120639541) (lf 8265096195010743402526) (lf 8120639541) (lf 8120639541)) (node (lf 1008927827197329564) (lf 8560172030501967134728) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1139548160517701820) (lf 130857722298476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 115459056910483) (lf 1144037459983581280) (lf 115459056910483) (lf 115459056910483)) (node (lf 12953575599) (lf 1116998272247857216) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681093) (lf 8781541968785162420236) (lf 130307497681093) (lf 130307497681093)) (lf 3211569)) (node (node (lf 122608365592719) (lf 7896044216647034552344) (lf 122608365592719) (lf 122608365592719)) (node (lf 876623) (lf 1080987068354265146) (lf 876623) (lf 876623)) (node (lf 7315742819) (lf 8781650056275731136526) (lf 7315742819) (lf 7315742819)) (lf 3342701)) (node (node (lf 31338833158153) (lf 7896017197248293535772) (lf 31338833158153) (lf 31338833158153)) (node (lf 134705007206597) (lf 9298276031209849946212) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007267) (lf 129757942218856) (lf 2007267) (lf 2007267)) (lf 1008913529384468508))) (node (node (node (lf 10134610055) (lf 1008911878976176192) (lf 10134610055) (lf 10134610055)) (node (lf 1414197357364871227) (lf 1008900885806055464) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 140202833862815) (lf 6051171644292049518604) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849825) (lf 8560289157077627813956) (lf 8523849825) (lf 8523849825))) (node (node (lf 3825410057) (lf 1144050654123114616) (lf 3825410057) (lf 3825410057)) (node (lf 106115624304824) (lf 1144050656337707128) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 1306097770557636643) (lf 1080981568514342936) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 7449747535) (lf 9371954901322555981888) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091627) (lf 107763145932836) (lf 139104396091627) (lf 139104396091627)) (lf 3375485)) (node (node (lf 130304812884133) (lf 9371810766343270563868) (lf 130304812884133) (lf 130304812884133)) (node (lf 122060220711062) (lf 8190984947447971807240) (lf 122060220711062) (lf 122060220711062)) (node (lf 16712114405) (lf 8191291202118238208026) (lf 16712114405) (lf 16712114405)) (lf 131954482855966))) (node (node (node (lf 7379454317793297612932) (lf 125357748936804) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 68723570860061) (lf 1008916278968844328) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 120955675049996) (lf 6510338129) (lf 6510338129)) (node (lf 3383707) (lf 8560289163674697580624) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 9150287705672744402968) (lf 33537051025421) (lf 33537051025421)) (node (lf 954873085387358340) (lf 9371954891426951331886) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 8117306060842591354894) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3342663)) (node (node (lf 125905692598437) (lf 9298275989428408090648) (lf 125905692598437) (lf 125905692598437)) (node (lf 14966972559) (lf 136355549610104) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 1949806) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 864774700667502616)) (node (node (lf 130853629116558) (lf 9371954881531346681884) (lf 130853629116558) (lf 130853629116558)) (node (lf 6376087579) (lf 108860778528776) (lf 6376087579) (lf 6376087579)) (node (lf 16712007864) (lf 8117459195324550135844) (lf 16712007864) (lf 16712007864)) (lf 1116999921246863400)))) (node (node (node (node (lf 1597579) (lf 1008913530592428078) (lf 1597579) (lf 1597579)) (node (lf 1396149973103722518) (lf 7896017198347805163550) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492374438441811996) (lf 108860778528776) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 122059079008326) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7600842271574514024582) (lf 1135024766928781398) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9298023808194401697948) (lf 1144046258022760488) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 10551960982613777399830) (lf 1116987275789402136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 9298276004821570879540) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 8560172033800502018062) (lf 136904835899593) (lf 136904835899593)) (lf 3359079)) (node (node (lf 11745419427) (lf 954857689472204828) (lf 11745419427) (lf 11745419427)) (node (lf 14430150867) (lf 1080990369439334496) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107217) (lf 120960238452816) (lf 132507192107217) (lf 132507192107217)) (lf 810733704162213916))) (node (node (node (lf 13221798021) (lf 878307492936286266) (lf 13221798021) (lf 13221798021)) (node (lf 3825541145) (lf 8486511167091189219358) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 8707754990291166740488) (lf 1826911) (lf 1826911)) (node (lf 8523735135) (lf 8560181066288524214332) (lf 8523735135) (lf 8523735135))) (node (node (lf 2080563207) (lf 131956831969382) (lf 2080563207) (lf 2080563207)) (node (lf 12819325087) (lf 16107765932) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132933) (lf 8191345237617185357836) (lf 130307766132933) (lf 130307766132933)) (lf 3375413)) (node (node (lf 1581215) (lf 9150422813661565763608) (lf 1581215) (lf 1581215)) (node (lf 1794255) (lf 9150620990736868098106) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 90170288537626) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 89464347826474012186542088) (lf 9297969746852769595420) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 134154714497220) (lf 1135043461646352504) (lf 134154714497220) (lf 134154714497220)) (node (lf 1859795) (lf 7231862351899992031258) (lf 1859795) (lf 1859795)) (lf 131951865454620))) (node (node (node (lf 13356032135) (lf 131954483134528) (lf 13356032135) (lf 13356032135)) (node (lf 138001528610971) (lf 8264925063722461151272) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699579599) (lf 7674485122781442850828) (lf 140202699579599) (lf 140202699579599)) (node (lf 8523620417) (lf 8191291226307494019142) (lf 8523620417) (lf 8523620417))) (node (node (lf 101165338640520) (lf 5829873772398985314328) (lf 101165338640520) (lf 101165338640520)) (node (lf 1630403) (lf 8264979110216524578862) (lf 1630403) (lf 1630403)) (node (lf 13208364209916567142438) (lf 122055320911886) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3350935)) (node (node (lf 1351717) (lf 8486511163792654336024) (lf 1351717) (lf 1351717)) (node (lf 5302181903) (lf 9298276011418640646208) (lf 5302181903) (lf 5302181903)) (node (lf 139104127639725) (lf 122056797306916) (lf 139104127639725) (lf 139104127639725)) (lf 3473791)) (node (node (lf 129754989961380) (lf 1080980469271134236) (lf 129754989961380) (lf 129754989961380)) (node (lf 5839167513) (lf 6051171642093026263048) (lf 5839167513) (lf 5839167513)) (node (lf 16980549845) (lf 107763145932836) (lf 16980549845) (lf 16980549845)) (lf 1144021518340046878))) (node (node (node (lf 1155211) (lf 136352864755832) (lf 1155211) (lf 1155211)) (node (lf 68723570810909) (lf 8265096200508301541416) (lf 68723570810909) (lf 68723570810909)) (node (lf 794717) (lf 130851279847436) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 8707908158857985982556) (lf 3326217) (lf 3326217))) (node (node (lf 1279072875734867994) (lf 6641539518842936737816) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1630279) (lf 1117024660661141550) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 103363622961166) (lf 66527500754985) (lf 66527500754985)) (lf 3211601)) (node (node (lf 125906229502117) (lf 8264852999531353325596) (lf 125906229502117) (lf 125906229502117)) (node (lf 184724396580942) (lf 8265105231896812109908) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 120958896275516) (lf 140203907735783) (lf 140203907735783)) (lf 954870333587488792)) (node (node (lf 20401471528) (lf 9298185919634883772444) (lf 20401471528) (lf 20401471528)) (node (lf 14832853147) (lf 127552476479496) (lf 14832853147) (lf 14832853147)) (node (lf 8523833435) (lf 8191345250811324891172) (lf 8523833435) (lf 8523833435)) (lf 107214464712756))))))
set_option maxRecDepth 524288 in
private def p25728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e7e15f82648ffb07f43fe4e239c463f4c711835f06a6336c0508f9e8e471d443914f9f9c460d4c0518f9f17f13f6663a80fd1b3d3e7e6d2861b1f3e31d235ec6df0d793f5e1cf85c09fab06f47514fd386a635f23a4c7490b653f4600b81889f9f005c0c246ab8e2a1aaa4e6c3e513993f3620d8fcb8e121bfa711ce231af51cbe39787550dfd3f26019806b9f360222034c06b000201a27e2c2dd1f8a10d27e3c3b7076a3e927e2c3b7076a3ef27e1c5a107313f0623180cd07a93efe0cd81f49ee30fe47b84fbd869e3e962a385450b81388e711861b1b35398e7368e6306c2397a736c35706aa39b2711cfa50152388a74ece9d0e5d3e967d28d929f7708941ea4fb98c9211a2711cfa51b2602ac7118c951f3e307a7dbc60704c53ed617185c09f6711d420e4fb184960b5a7d7c6df0d151c263aa87089f5b0fe42344fab89020e227d4c487021e0fe423484370872191c2ef86329f4f0b7401e84c705f13e9619b8d9b1f47154439787551f431bfc7ce4f9f80563e427cec48307113e6e34586df0e0a0e227ccc02b01113e5e1c48f95840a3e4e35d87029f230cdc7c245038a060baa7c7c02b00cd3e3602a831d06253e2e0f9859a9f1306d47634f8782be07827c2c0891f073a4c2a84f81837a29e239ac7130e6a15427bcc02b1ef13dfe272831b06253df630a85509ef700ac0f38f79837a3b1235dc7130d753dde23c848308fe39c20ccc2df033a08b4189831503320d0c1b78027074e0f4a7bac19502e93dce389873488d700fc17d446788d60cfc2334f2986820d242324f0d8b0615f41a74f0181920f4a46dc2c11e01235e123821890d3020c36b486591ae236c432865510d1236e32e866311b5247e79488c68d1b1a343a9867890c32184786891f115d3dc624384389edf010c7b6c0890d061d5433d80649ed71b9437f4f6980663d9e04483811ecb1a2c36f87048daf0afc13046a18dae1d7435080fe8cfb1d3c33e4f279e4e1f027b1c24d1ec3148c2fb4f5f8eaa1cba3ecc2531d411dae3b583ed0fb11f263da86570f913d7629289509eb7038412c48619e1a21827accf4d01113d5e34786e58eaa1b927aac6ef0e593d4e2948eda9ea30e7c1ea4f4f85b202241748f4d8d161b7c3764f4b8de61d3c34846c38ea21b0a7a4c75d0dad3d1e0cd81f3044207327a2c2c303e53d0e07c8d449e831a741054f39856e3ce279fc4b10b813cf61288efa9dbb0abc070824101763b7279dc5dd0ac218c279cc19b03e53cde12885d50a4a17c279ac5bd0c693cce16285949e6322a4463866710b93c3e2ee8f0e9e3b092c76cc2bb05ad215e42b8ed8919f22a432d88ce9dbb047c10f8edd0d51215e42b8f1c9b0703f46c14f278f6a19843e246c985823c9a33ac6750d913cbe300864a9e5b0a341218f2b8bc20862794c8cb0cc62172359c7450d653c9e0418f258c1a09a2791c07f03c601fc00e800b0ac6062c0ee4f2188263c7e0708d4a9e3b21a433388b69e2b020478a4f1b8bba18d242bc65b0cba215a78cc51b1e2f0e542d64f158b0a07da789c6010c653c4612182189e1f15843194f0d9e1a22cc33188569e1b198433388649a87350c07c8d7e9e17178431a4f098c0218d2783c2b504c11c963a287249e0b175c78182230be11d1e2ed82490be119de33b87470b651a76360869c9e07124c27946c18eb21b02780c60d0c9d3bfe74d820c8d9719dc365821e8e3f1d7438f4efd9aba12046ad4efb8baa17c277cc5e504351a7e068822c8ce719cc34f4ef78c1a170246bc8d311ae19644304ef58bfa095a48fc66511a507e6300864c83ef07dc11381f89233247c1f389189de7031406f41a982b206a2778c39f077d18e61ff80ec8c6f18e42da86369ddf0314776c39f07a51fd62eb89508fd31fac3fa83e70fd13bae0d0849909e13ba62da85bd07793b9e1d88cdc8beb09442ec85f48e572d645df86591781093e12781d08a071bac28186718ce21caa398c7310dcf1d3c3734ee584960744771c22705ad3b8612685f69dbf00f417c4edd8ea21b3a189c2df06253b6e12885f69db3235c457865f10c1074e0e982290ca11ca639787550e513b5e2be834f074a116430583c387a608a432743bb877616e41e14ed58b6a16f41dc4959818e06720e9c3d30b7a192a0e7c1cf0446074a4a8c2510be9253e4a7895112b20f6c4b14a8584a617da540c2530be929f653e8a85151a0f6c5404a7d94fa2a0c1ee8a7e94fb0f841f38a7c929f25344aa83dd129d25361f083e712993b4e244846a9da30694767c49309e13b362eb85ee9d97033423082c71d930f4c2de864e9d8f00c4762c08903fe3b0e34187550d6d3b0616c84a3005e0baa75fc6871d7b1cfc3854ebb85b212ac01a82ea9d7300b40dc80669d6f009400e836b1d6b14fc1a746b18e261ac2759c4010b813ac631485c09d5f167c29f856a9d5b013c755c1ed01313aa6202834e811301e40444ea7806a3a960d98ea38092019a750c5d50be5026603d80989d3f1d643a446ef8ea61bba74ec7550cf53a6e10f86bf0eba1b2a74cc04f01313a5e3a9868c9d2b036c1164e938e6a1c4c3444e9188ae193a0cec19d04593a3e16082689d1b0de404f4e8b82d605ec0134e898b1a3a1e0d284f697732ee427e8a9a9d0b06742784e83818a0f4a0bac48f09b5059e0b38175004d24be118823b125d) (q (ReplayFast.packedGroup 6 0x15b2871c6010c9d43862d183989f670fcc7d950df87f243761ba834ea1b700c404450d986ae0e0a86bc35d21ab42f43a250d389020dfa868c3ab20b5433e1a08f2908c60b1c32646b38d661b1283bd07701d943361a4856aa19704241ff8436a03b407433c50c99d7a106282dc5710ad6180c82d50c7897e40a2862c5430a820edc861c3b50b811c1634b8704a183045c234467f8cfe1c12751cea3060542fe7db80f2a17b1bcc38050bb9ee61c0c1c150b98056153c7498088a16f00ac85ac74521673d9404450b187ea0cea751c4fd1d451ad674b86b4892b0b7c24a8493004e0c54189836f1e01427e16f909ea15f0dbc1895007805e401a856c53f0b2d1ac617586eb0dda1ac433f81650006019a7d3c31b1f4d42ae1998edea15319fc03350a78806100484a50a5892a067e0cf815ca14700d425582eca143013c1af8096a0d30ca4834509f86e23ef204dc1ed013541d6078907501d93aae1b28eaaa13b08ac0fa509b887210dc2ef86030b810b0630682c10c9942661cf83bca12f10242039095896e13242e050938aee1d0434a509187b60c02847c1a109320572846c0cd07ad422e29a854ea1130d843665087874e0f52842c377069d420e1fc8434a1030f2c1d544d982e2009a02cc6bf0411015e02b805904590d761ae84d8a0ff41741a7507d802e062a836c2df20d941ee02f822ca0f314fc754c0831d5141de21d80f120eb0afc7db50739e9a02323a8c3710ea141c6272852ca0df076401d8092a0db14fc7fb506b8bb60922834c4bf1ff141868308e98a0cf0d8c08d809aa0cb00cc253906381123d367a682eaa0c31a3c82fc683011141762a1905b8a82170282cc6150831415e3388506a0ab0f241804eb1869e10e42a18eb0a0a7398c2e08543069d411e2ce853f0982411a828c2dd069d413e2d5856a9da714fc1b8859d1da540de1b19036849309242f9504d8042062281cc4cd1fc13a7e81c8e9ea097092410c504986063d2c74c5047896a40f27f2cf991fca3e3a822c125013d410e25b84c905de398c21d90418ab60d3a81fc4070b8140f62b48fe38c52188c7318fe30b8140ee15e8fb69fab3f5481ccfe51f3140de08d8096a06b0c742668ff8a06700fc26682fca06304e404f4653858218343294f3f897a3cfa817c4ad0e321b3a816c7250d5940ae0f381fea01b0d9480650298a7e16742b55027837a019c7fd82e89d2b037474a40d1879e0342812cfaf0119408e25382ea888f111c38886f4a04313242b785df05f9407e2ef86349f3f18447cf40cb818e032c013501d9d2e025a80dc12701e2098c7db85bd0b6a0efc21d50198bc60f0280bc6190aa54056272830e9d530dd475450138bc6134a808c49f075a0bf2807c6190aa13ea61ba8fa8a01b010c75544b582b612d2805c7130e41402636f831b00120bea803c3b105d140160ac8026a0070ce420e50018976133c2e044d989b20c0a7dcc04300c93dfe01982e89daf0f243a64ed389ca1652736c043012d25361b88310896b12d4270849c8ec70dcc02d809e8ec3022400080988ebb183416082628eb307b474c47558a6a07b42bc4753890e0fe41ba84688ea31394189474f80b61b7a3a6c04f06011d2e02186811d2e0262281c2d90a051d262c18ed68e8b0d4c1c1473f86ea3ee239cc5e7077d1c6e1b48ed28e2b0fb44a642e985b20ba2176c2d905d90b9e16c82e685d70b64175430385b60c0a04dc07b0135025e03d809686030b6c180408b80f2022a046c07901191b8637083531cd91b7e1b88f7e8d331d4434c46978dbe1a5a19dc7550675001e3aa80068d5f1d5435746a58e2a1a920abc74502ad1c663a2871a8e271d643a440af8eb202ba387c7590e311b663ac86d88d471d6435146a78eba1a9a383c7130ec51bee39f87608df31d3c38346f38e9e1bca366c7530d991b4e3a987388da31d4c38745b38e9a16ca367c74b0b650cee37d833a8d9b1be419d421f8da6087a356c6d1043d1a66367821e8cdf1b3410f41578d5a055a057c699015d001e33780069d330d7c03d8e989ff300e417c4f01874e3c02235c2dd08d53c162858f048c73020c31c40ef810603ba075c08301d503c604180f081e7020c079431785be0c5a187c2df061d3a360408e8c813f020404f492f847a24ba076c08301d90eae17083aa812701fc049431585be0c52188c2df06211276171849c85eb0b7417a42fd85ba0bf217dc2dd05f50be616e82f88feb0b747fc45218a421fd276fc2dd1dbd3ffe1d684368e7b1cf4388c73f0e213ff62f685069ff71b9433d4ff9807e0edc26782fc9fef0dc41a74e6387fa398a7fac3c906760c0437d87550de11d0638987409fe712cc26185c09fe318fc2bc405380a2014c1164fef86ea0fe424384649fdb1cc42a74feb87be0192043c033010d19fe36f867e9fd317b45b74087810e1a2e34586df0e0a0e0a74fc0491f1d063e10f85b31d3e1b320c3c1c70459003e0c7800f030d39e61d0840a9cc70fec2e046e19cc60d6c1ae8e788dab087c37086d49fcf00dc0e4818e85ef0b7417b4fe58cf61a0e3aa868282ef05dc0e74fe385c20d3a7f0c2dd007e0be27eac02b1fa93f7e42c886b0cb6218a385c70b0e7e1ba26ecc3f9086d320e6ec8cbf01f6320a6ecc0f701fa37627eec60b0c9d3f6e30f85509d8700ac0de80891d8608127e9c1e315a1) (ReplayFast.packedGroup 6 0x85a8dbc24d1d4146d62ea85ee8d871b0c10551b3858a19428d8c2bd0b2d46be7749138a35b0074005906b1db6062a8c2c365230946ae2438154919f233c46348198bce3bc23cdc81902921e6a8d4c64f0b21469e2f38f10912b2254459841711114696317856c912b46942098415112946963d684110f89468e16f82e122953b661268ed8a3433d2c1ae519f84520f4a39ec57b0e7a11128cec2cf0c3a19aa8cdc1ff047208028ccc1132315465e07e808aa2f30d6402181bd22f1465604486830dfe4362316c62d0b8146461fc83692321464e0d981fea3231214234518fa01a07b435a513b86c644ea35ac6b503fd462e01d918aa31b0d1c2cd518b83aa024a8bdc67f071145ce024917b0e8915d602d870322e61d0419c8574a30b461404c5189809e0d727e5cfcb0839461e15d83770ca13f460048fd0a30b1a543a08578a307005c7758312a3030154189517f892613ba8bec35900860e0c8bdc67f00cd45e61c1867f1f1d048e058812301d908561228214a2ef07040ac81849d7f107475f808aa2eb132c25c85c0a2e70dcc38186fd0e821b442248445022e0f1404f831703ce135c2bd51718282027a1c3c473070d45be1ab83551cb10bee01c82faa2db08dc106516b866a0d9c1985169855e1b528b3c19522cb123c26e5161852218da751c02f0dfe1bf438086e50dde19f475182eaa2bb0d5c1c2512d829641ba04bc35f012d14f629a853d205d4456890912ca04b13040ec90289f0700bc1744dbb86523fe23a6c31905e9025e3778e97009e1d3404b83c522292d861a4855708750c0e024830286430c848ae8da7014a02ac0548b6119ca300c63f868500860d7c33e8d9d1f1e0c7c0de8db8864340946c8832122ba369c1a88b610d0a1b9c33e80a519ca0d8c6da83f90156300c0548c7f0056010c245833705d23e3c1d681bd086e10d46dc80f50c2a43847c18dbaa04b45746d38b610d0a19f40528ce50156300c0548c7f0056010c812803f1aca457e0d98066a04b45746d38b610d0a19f40528ce506be36740558c03015231fc015804322be019a5b0d15d1b4e02ac5b08c029fff03d47ff4321a2ba369c1908d9d06be0294672470b85d21c2c20c4813819a0f4a190c321102636d25a2c4c10ae1204e1b18ce522ba02946d3455586320bda190cdaf064215544098b4518fe40945c482f71b2140968ae8da7063236445c4c3b11e9d2d9e20e870da04a1c32409cdbb10262d168ae80a91b4d15561908dbb1b5e45746d3835107760c642aa831107960ef42f182f91dbe204e0148c7f0c323e422aad15d1b4e0eec18c83510012017c17c85e3077a16fc1e5830f09e2142440943218aaa36448ae8da71b5e0eec1d88b450642300c01782e90dda3ebc5b0d15d1b4e02a47cc8c7e968b0ec48ae8da706a22d1424490e0968b36e48b0915516c217bc7708edb0bee16d42db85d5168a29cc111822116ce13f4278864d0cb22e228b0cdb91d9a45522aad15d1b4e0d4418c8555102712241cc4555a2ba369c18c90391aca168c6dc81b51b5e0d4423f85ed22c2204c2aa8ff9039e2952409d16520a2002c40990210bdd459620090a705ea15bc8b1c5df077945868ae8da7063240e46b285a31b7206d416f83510ab2158c7fc82f9039e00240058311069e113453b515f837a06cc6dc8d650636131c17c515da2ba31fc1ac80a119c945768ac8c0306b2456e0518ce4a2b300ac8abc0891f431a0c7d0507b80ba41ea8aac5ed16c9454e1fc836f08c5454601e82fca29f1c141c24ac195920fac56049cb93960fac4e94ff785be3fda0c7c48f031d453602d8373062140561b89014a29703141ea5149801241f27b6c04300563db28a3c0210315451629381cea28700e417e5141878a44fe1af874ca27b0d641c0513b823639b289cc42d0bbe18c289bc457058e194289ac113012542be1ea90af07a540761e98714954700fc17e4aa195422a8c4cc826d13392a8e550826f04e62a8a555c043203a019a550c99b154209e45554ab182220a82554d13515722aa41368ab0a26b44d45558275154544d6138827b154101960178064a26700cc044513186b20262897c1b5152544b625182eaa25706d40d98bfea25312c473151278086013c5e85073806641ca5b5c0c9004d25262758316928f251c5b5894907c2252a5b5c3e507c62dba4a3cb69128e0fb45b5512588ee0e1e1aa8386a2470d641c151219ed60e0a88fc27513e9447633a875a9e9f00cc7a75027805a2e4e0218066970701741894b7f8086439a4a7c02f204d1c564a7871516fe0f8c1ef8b8696ff2e0c1f48b928e2b0fac38a83e516fd446e2868f02a233014c03b4b7394f22dcc2808b76a22f14d41ab86cc8897045c1e2844aa22b045c232511387e60d5419d5111860a166a887c04f06053e0e7c1808c8c73042431c510d880a04a4232510b85d21c2c20d501ba03603b2884c0490601441e23e83b1070244167b582e8a20700cc0465101830a062428c8746a1ff194432582210b6a17ca87ec1a509e143ee11584f2a1f3101407746038c0618141a750f789f605d287ac009002e06323a8c32300aa1d42879c10f086d17d629085f505f543c6162858503f10f0e2da85b908a60f0a877c57f0ca143b6786864ca1d7178446b46a78d4e1a6a874c3370e020e0a873c35907061c1404c50e58a7e))) (q (q (ReplayFast.packedGroup 6 0x4c5e16e90dea62b3aac989c705071141f601b907d00ed4c46266803f03114c3e07c808ca61b0e9c06480b6a61717642f950d5a1aa47b2984c05b06e60c4a983c10d20dd4c16317853ca60706f48be5301a1b24bfe382900c9d8f06cc76352fd8a7e437a97dc03122454be625f831b05f14bde1be80aca5eb1bfc37e86831d2e1d82979d0e70002448a978cf9307114bbe25f85689fcf075c2608fe6a12342441c052ed84f609c458452eb86364b7a4e0c9d504ea2702974c1db01254a1e3818f9ca47f12f4829518380b60dcc16f8081250e460c91f52e78c7e3232972c31b23ad125e24b84f0a5c70b1c3b150b5806242d28cac02b232944a625e9128a5c30cfc21d521da2264872935d26b23a54b7e25f82f4a5bb1bd43888444a5b73cbc5bd52d981ee00c404652d78bda2e8a96ac483174149ae379926aa5a71ffc0b0880ca5a316f431952cf8062355a397c72f21152e6e31f8b9aa59b0ec463b52cb86ae0d5466452c984360a6a79ac5b91e69350e6a180f701fa352a963c0f301da041c13142bf857e09a2316c6270c594b164e789f50cb227da5bacb7716ea13fc53c50c18c764302961c3b11b594b061d88daa96c30bac174849f075a2d8295fc35307014af605a80f0a4030ec46cf516ba2d64804198529386d2121494952bb8baa18d27d9c48108f6311a386c03301fa1c3430e8fb2972b0f2423c863f17294ae61a4843aa54b0d5c69b4f6f9e9e00cc7b7835925494ade1f589a09bb312146ec52b5880211b2868d0cd21a14ace1918310a447488c17552b18c5e15ba1e6c3cd08c94abe3178b60a55b0aec2cb52ab87b644fa954cea10be6176421d52a7863e0e62952c3e91ed1375607e80f71ba94a8e205834ea54313cc2dd864ea53f49cc3a0870321b10dfe23d837e9d93139480a8b830b223ccc764529d8c32153246bc5e511ad0c5602a8314a53741ec1e78316a533122c21c4d839b0636aa94bc3f30831445e88b90d8a52b0ce420c5071863e41c2949c3f9012d418e24f9062a5230c1438a4337866e1542947d03f01e5402e2ff900aa20b44141c1528d8d221bcc76b528b8d061b947ff52898446037a943c05b06213fae0248feaa10712148415271a4e235b26d9c3551b6549c693891578066455a942c35508ee3da2941c10924714a0615a82851f6d49fe1488154a4fb0b8c0ad802693f714044fd527386ae49ca93dc353245514f6088843c8a7714ec29e5279837a36da93bc48707f21cfa93ac3770262027a2d9c6170b6549ce29a8576a4e30284636526f8c3e154a936c7011f3949ae3809124a4d30adc16b52678d861b6a932c6ef23a5498e15d86509efb042c1ff8f7d087549863078266a4bf13b418b525d876211f491240658e8a1bfc3728f830e0219f437e86ef06a644241ef8064a4b71b948035259805e0d4c883525782b6127292ac61f0a9b14d42a842e785ce153420c52538c8e184a928c58d062d493e010818c8e271c4c3908f74a49b18ec2cd524b87ae1c5284ec229213949260588026a48f00d488350e987063fb67c981fe9ed73dac9044ebb838a070411644ab9d7600d425586e721d23fb2922c2bd03e9490e0108184a48307c43b1523f9e02009a91ed23d0aa5445e88b86fc830f070c0c341a989ce06a291ec2051ebe1ada91dc6d90cdd48e61ff80eea46f12ac2a75235806e0782919c6d30e5913660c184d8a09b0034826441d87ea03e420e5231869215b2917c12501dd2d862b88b610add48b61ab83551cf930f61a98355187948ae01990b3a1660e0a1aec04906b90c861ab8320a453168c2b452278bc60efa81fc409207d489617492239ed60e22910c355220d487e1a4856ea43b1bfc1c3521b866a0c4a90cc011004a061290bc3410add085e2f28216a42b16d42dd84d4a427033411652118c5e04447b84ff186c23fc2907c2eb241b3dac1c351c99e5e47223b0c3590ec1482e1ab90d2912b03d444a51ad9d9a46b276bc35f1dad482601a902281a301740685177806e45da887c35f221d459e27e9166a2db171c8b6494986e225227bac4fd1ee93fb67f682ea826f0ddc09b82c5013d481e01e82f6a40b03147a844b58a8a12d2901d1fd0705480616f834ea3ff0ffc7fb51fd9ed60baa8fdc2b703f547e62dc85f2a3ef00cc8ca51f58066448e85991229e673ccc2c851f387f2121c21b510386b2441a235c4c708d53ffe7bf8fff220547c601e8092a3df0c747fc4327864e3fe2032c04900c947b61a98302a34304a4202810701d93ab6027835f23423ab28f5c1ed1d8d47a612985f2a3cf0d6486951e586de0d3a7f5cfeb0601478e211834e9f870d3c7dac2e11f693b061b58fc28ddb06f43768ec0a3c300bc88351df83b215ba8b9c02d036645ca8eec5d90bdd476e00181649f7b0b741da84211f79476619291d7898e3f822c9c5950b260b1c2a38e90a3ab19f438090d2a3a7012482a50e1864a43828e8c325097e0be28e7c039063a0bda8e6c1b91f3f00b48be40e781ce3e7a854c1b322f91bb685486eca3970e7c1e8508987e6422281dc287207516661b7837509dd164e2cc83410b25401616f805f200941561ad9054a393194446d82bb0541163e2c4858f069d471e2e8820aa38b3d2477a51c39e921afa8e0c0bb1e833d0406c51bf82920a8a7c3cf87041146f62e6820aa377149476d51b98bc2) (ReplayFast.packedGroup 6 0x15a2409c45b102509661578259023e1aac36e457b8c7e3fc42bd833909ae11141e28314a83314fc2cf939aa82f01541918076a82b06cc8c7512186b24482a09c3a508b2102aa08c5fd1eb5503e1b4834ea81b3ba48a8540b87960c5aa04c36908020d3aa03c3a522e92ba657491b316f550161b181ed0c7e15ea376c0430dd9500e2f68a9a89db017c2768312a803167c2cb53ff8bbe4ff61d083bc8d1b010c5c9868d1d551cce1f990170c3211d48648732a3af0ca48eb50bba17615327e2c42f085210cc7e24fbd876e3ef282bd0570dd54fee2aa800906214fe619282f8a21700cc07c83f522154fde19a914ca7eb01a41f2850485570aac74d93f0a7e70aec7ee53f18b9a09ec10453ef8bb247a2825c2971e152dae2ed904a819f033c5b550af873e42ba9f6d3971e5e15b299dc3ad26754fae00680eca5b715cc31f92daa7d310b41dc538f9d2e44ea94ec14916b548ce2f88a92a437016c1b9921a9f5b0ddc24381311f593ebe27e938e8e971d2c7cc4af39fe248cc94e47378a6a153c39687371d2e3ebc755800101111ad60f683650d691c3e32a865715e512be24787210e1e12ba9f3c2cf04013d967b28f98a7cb118416380cd0c9e16f41ec53e38dbe002418d90150a8e0bdc17c839f1fe541fe15880bb0d952e3e264907e970f4f7c5c78417170d4f8622c8fdca7bf2e9432a8ba6a7bb2ce40708a42a7b70bbc1dd4f5980663d6417643c185c20b7421c83c0a77b27c49de8a04a7b3184c7da53d785ee13529eac2bb0c9d4f4e4ef89f10822281a9e8c60b1d654ee601b93b8971f2ea42098b8ea79f0dbc1974fb986b23ee29e6c34b068a009a9e5c3ff07f602da9dcc1c127714f262f68d4ca78f00cc92e53c5869a15ba9e1c3470add485e90b921f08d13d6e1578f5aa7831ea43d58026a31b0cf48c64a0d8cc2195c50649f393e627b4280898a9907320c6c053bf9b0211ec6be4bb9848e2ee23dac7b50f81283e32d8a0e93ef27cc4fa865513ed497e02f837124bd4ef63308a068f6b1eb41f387b4a7771c8c26d47b18f5a1f041ee87b0a77305640c453b1868a10da6a1cd43276231ba9dbc31506220dc477553b5898214c29d9d00509e14ec66a18c6901f631da5dcc2190b7202da4e4c9c3138a196c4e44a9395262ee45d953af882e105444553ad856a098a9d5c55f0c6d4ea62a3834ea74f00c47b353a5806a440a9d1c47f0c3210729d0c5810ec51cbe39790d8a73f42f46c0539d9e66438a7a6c02f1e9a3e62824c04f06be41229cdc5ef1d9a17542b451b982e646e29ccc42d077542368468f0107a20e9407951c784e6471a9cbc6090c950fbe1e4847907dd4e562cf83989d6b02041bc8eb4a67f4e4c99f8c12a72706d40d98c4896ab2c541368b5488ab115484652a38b7e16ec2054baf849a17c224dc02502ba16fc2dd849b25452a5e16f939295272ebc54984fb152d2ebe28084ff175d4e4e1b3834ea7233c04013830d019e0f5a9c7c1611ac14e36113822103952aae08d8aaa8ddb00bc376507f85ba429c83f4fc3a14e157482845578c46155c3148fc2a71714fc1ba9050a713165c2c881a509e54e1e06f8154a2bb1cbc8ae5385890a4e0e1b48398a703177c778537f83e23a328dcc245237113d618284f504563d429bec24504594dee1578ef4a6f30db41cc533d89160e62437c87f07ca21ba1c6c38d09190aa615482a714b92f0e32e8a9a8e574cf43958bc316b9404e01c9012a6ef043c837537580b649d2752c02d1d494dce01c831d00aa01da606cc0d26c706cc99fc1bd1ac1303661781b518194cf631d933ea0e3197499e41c38b4241c20d4c1c3035147fe04191fe8eab0d943aa50f3890e43ca992c4b926c54c7e1269324a59f174c98f527780664b3a843c13324ed03260649086a0870b748214199a0f6066239ec3610e7915d61b08574a1370d2484d53718c120d3a9b7c1f715d14db62f183bca6d71d7423350f387f243ca955c6ef255511062208d80a093165c2c881e709ae412285ec35921794da634186ff1f553dae7b58382a6cf00d42539222a2bf00b48af523f896248fa9b2c03d25f14d8e0ad84eb2635409e0d99026a6c307b48734fb9870619fc7dc535f805642ca9aec6df00124be2269c5bf09a54d6e79981f2a6b3139483693578b223ccc7ee525ba01a496c347535583da3e221a0c3410ad14d4e2df85b707793b061928ec0a6a30c7c760409b86ca026a9a7c30f269b2e0c776534b86b2445400090e6a69308840f953478bda2dda7a5ce991e9644fa9a2c0f91a8d4d0e31d8444888f046c22353418b0a0b143264f439e863632966d2cd18e14cfe395933f178719745e1533f8caa2d6a5e1c66317854cf632a865b16a91ad635a80988b0f161c0d28496a02747bc18e8055092a404a85ec477070242f476b533b893e454299cd1510ad20eb482c533786ea16b42ca5335a4e202b2999c4050106479616f91e4a663076c89a532fa18a4142996c00900be3b3c17c532b825218e27e3cfc7262d404e8f79013239d494622c92508933068424c84f2888f0d8c1e48447227d4ca62ec9098a64f082c07f86a50d8d4c9628c85f0a64709342eb85f2a643082435981bea63f08d4106531d8a323b32389c48f0e250c9e2668326999f03dc667531b8a821272944c22b25113a8e02483531d460e0a98cd09523dd)) (q (ReplayFast.packedGroup 6 0x7ee1f684c480c72c2c49f8a6d167228cc4e28b43032a02ec20a827f237a1afc363907f0ce61a9410080d902061adc031905e817f1ae404286010c12182c15d82891e3a0524791814d027e1d7416b822f02a63b6405f81fb24c6160c1a7843911621b047bb41fb8c1603bc30086090bf210fc32381fb253202a4a078d430f8507ee07785a90b56152c2b184f9087207ec4c9898313fa26f447b819502c2123c2e889050e3a12b20fdc6fb03f6290c9ee89630eeb02ec12c46fb84ee09cc58f41fb9afa243c24080e11492289c52985d1238e447431040bf8d720aec78e82891e460b5c11180850c16182430085f90b7a05240a6813f044a054c76c86fb24c610fc3ae80ef08721dd41c7845f06ee07ec3c38901122602fc48189158cc2242a05fcd7d01c209646e78ce9121e02fc98a491384ee09cc498490f9afa12046e5490191da0f8447747878f0e0fb4480490d832a065c4c34905817645a2480c3e513c51e1e3c38edd07da0f9451c4787832a065c1f68a5e8eeb11941a782df07a91bee30086090c1616d42de85830c8e0d3c1e0901c8d83167c05481e28d730aec78e82891e460b5c11180850b76182c304808f029a054c76c86b90b061b041a746b985760a2476c8f1d0292054c0a6813f05ae3c8c3ae8223010a16ec3058609011e24f43009263087e1bec360834f06ee07ec3c386b90eea4b546be4787944a24b453247758eea257c330896e8eeb0fb451f8a8915de50f44f746fba81e1b0646088a507da1e1a297c5a90b4a0e54297408f8afe43bc8f284f6810b0aec1448f1d0292053409f875d05ae08bc0a98ed90596193c9a0864d087e43e42bf8085127a245424f85631e1e3dc404786c117422c5c5008a4b177a105435c85cd01c24c9a360c6c10df609dc13a89ba8df7361430c86611b9628fc07089ee8d83280c5268afd287a25ba35cc27304ea280a047ca8914ca2a644b38904810b0aec1448f1d1e46053409f875d2682193432782d7045e054c76c8085011e158c7878f19165a0cdc334c939098b19844a0433787da2ca2106ca33145a0fb4480408f8ae6023c1068a1d146628bc7ba81610e421b048b6420d832a15cc1068b3d127e2b947ba80bb066d08360ca8573041a02ec1f68b3315be3dd419bc2b1205908360ca8573127624843ba8f7505623c3439384590daa030449b408f921e29a41f68a6c810b0aec1448f1d02923c8c0a6813f0eba4d0432685730c9e43e421f82d7045e08940a98ed90c760b2c0428337011e15942b184c51f6a3c3422c820c898b193c32685650ac615cc042843f0bd215cc10693e1098908360ca820d055e1ae405d821f0d56047c07089e507c627b2262d06d1ea1023e165863b05760a2476c8f1d0292054c0a682d7045e4d04326864f087e3c8c09f875d21f215cc042833703c6077c054808f1f5216b48b084b50cd23c340128fb5098a508a334c15f032a0abc21f845927a208342e184c50cd21ae405d8efe8d7325ac4ae866112d119a649582af0176087c355811f01c213ee4db83e3137108360ca8f750e4e45a405d80c112523dd439086c102c217441064337855e1ae433483371326298448b8197287d0cde27d833711c20fb44c5433784e603846e682050b3a168435b86bb1b0a35f47af870307120e0c33083368d7326244868a6712da296a334c967040a1ae448986fb13262a3433480e1082a50ea489c9051316244c52f896d832e3b724b3c27304ea2654787898c920b198410286b71ebe154c6c285650ac62a52042c085142a284c1f688fa810b259c4b68905148629244c185631e1e09cc5298415010a46f2482c5c7120a25fc51e82730ac63c3c6c28a4504161864042c6c70d4a040c04281e2920b19841f689051e1e242a4b6ca271442288c78786611451259e7ba87210d82259c47f8a2707da28824b3c5d102c20824139897f13060fb446f49158c9a15fc32790f9087e4d0449e89151496241c1f68a3e922b259c5448a9907da24524b3c92d12da2ec44b38af9287a27e24b6c2af15b62bec500896d032650fe8e380bb1d352b6e2808adb12be23cc13980e11b9a120c2d08d7c95b72b6c1f689ee95b73b740c983ed15dd24b656d8b17137624b4a1ec1931db924f649e8b3f07da2cd2144c24305120b5aa1dc5cd04fe4c9aa1cc3910a360caaa1bc591034a165aa1ac4cd0ad52cae5a38b7904e22caaa19c49909e60b8c0134ff38c3212047f954318a7e16742c85093a01a07b41b29092957707b470c499984ea266255bcab7157550be91f8eb4a85b3c0438a470b88ea0ec4385542b83ae15c282bd05705d950a61fe86030875509e7cd90daa54f0d647b34ff39f223d9a7d2cba3174a198c5a84495a39e0ed41db91ef00aa0c7401c834b07fa12542e04bad9d9a477417e46cd9d2e14d436680051d55140e253850287df17b41f74bab8c2a15325abc5a309c70d9c953449d87f60ff47f982f5076e0cfc1a48e6309c6127400b831295b32eac5d6866316ad2b5e73183b51f4a414256ac2ef1de12ae62099326956f2b5455c8655156d2b5632e865915a92aee56c8abb0cc62b5a91fc3fb06960cfc91f50a7a14e4e2aa12c40722e9508e121824b031550860179202a78750740eb93c2a83f177c1dc541d8c4a18ac7da46b1805e1ac2957c113255d506e113822103a1418e019862f20c6) (ReplayFast.packedGroup 6 0xa241f68931079a117c2da864d0b06168402b80ac879b03849e441a980b208bc15d828900c609ac141828f0522021409f820d01de054c0a680ab035216ac2bf84391e1a3b843b580e11a96105423a88c31052065c0708d4b082a234c76e87908353029c15d806305aa02ac02c822f051209ac141828f0522021409f820d02a6053436083cd0b9a17cc135845f00c206a40708559082a1a84a08455992ee2edc11a85d10ab117362b1851d1e3248d488c45598ab247044bb455981c2105499341a984d6117c52989090bfa10542e68235041619d43ad86210a9606a222fc3ed122a08dc1f685c701c22ae422f94111eb6254c2fc864f0c9a160c2ce87731fae119222fc5c7046e499a1e6c2bb051209ac14882d50d820a3c16a829105760a242f981a90ab21674834843924c6193476a871508be0d3c41b83ed0ee106a602985a90b061dcc1e6822d035207821e6c3cd0c8e3ddc37d853c879b193c1e685c08d8313e403085b90b8616d4327864d087e15cc2bf85830b3a1d44232923507aa02e436087570eda0fb447f871f12611db658f871f144d1d5e8dd852322311b0636082351e811b063ab876d055a1b040cb823704661e5c070871d023e16c49dd86a88f2f24248dd88fa8edb23f438f892284b317f412c475792de241c38fc5fd0e3b038412c46c1855a065c365871c80b308bc15d828900c609ac141828f0522021409f820d05aa053416586c100b216d4327879d0e3e1d9c786471f8b0a160c02b85c30eea15f42bf82350eda1d5c056859f281e1e6c3cb871f0f751d5e2be85850afe02ac99b854b1e1a1f143cd87970f7617f42f5875708fe18823b6c2350b0a15fc2b984f90eda0fb450089af1306065c482872707d205d44f085e313f9015e02b809e8edb17643b6479d8f3e3c323c3c241047e26f48dd898880b30aec144806304d60a0c1478291010a04fc10686c10eea16142bf81530f0e0164786476591f2239446f88f726f60ab40cb82372475016609f82bb029a018c148828f04d60a2416587670f3e1e6c3cb87bb03c208d43b2815f0bd601623c3c59d1e1a2ebc793477580fe3c323b6c76d1e191dce25a81e08edb1d9c1f487ac8d8308bc15d828900c609ac141828f0522021409f820d029a498c32685bd0b6a18243608767281e16a42d581db24220d3c22f837711da02b483483b907b623aa3b2c5d10b9a171c4ff931f14151b0615d864d0c1216d4931822f0512018c1358283051e0a44042813f041a0b540a986c107d21bec3d646c1869e117c1f683e30be627aa117c2bb0512018c135828f0522021409f8153029a08bc477897f13ea1b044dc471f8bd61c7635f8f868df710e477446c18d7a1afc7a4937a8d7b08d48de422f810a08bc070806305060a3c09f80ef1a8108be11782bb0512018c1358283051e0a44042813f041a054c51b84390fa63ba4876433785760a24031826b05060a3c1488085027e083419b422f85760a24031826b05060a3c1488085027e08340778153029a18ec16583ad087a08bc3e989031442291411a91bd0d7e3d2435e8a1b066f4d0430483368d7b0ab477a422f81c208bc4b284171a9508be6a58417162a19ac11a85d30eca082c35e86bf040a08bc100420d81de054c15d814d08720834931864d0b6a17e41e086c10faa1edc45a80e1275e352a360c43f087203bc26286c11e420fa43b646c18fa21dfc334c0e10ee913163b483e90f5d083621c80ef0ae615fc2c2820d098a19a41f487688cd3104c6b744c5841a13143b687d107820fb42ec87da898b13143de87690f421e743d78197046a0f0448285d90bc61c9c3e190f70f7113160708d40841b1e1445287d5106622d440f80bb032e0abc11a81fb9d3646f205fc193131d023e2e881612641021609f806305220a0c13582bb051202140fd80bf1616212c5198b43109208d405d91bd0d7e1b1c33980d900c208342dd860b0c120cdc57285eb167e15fc877808f281e069c2d4927503b602b219bc58524c642140fb420da6821934572857f0bd62cfa05fc1fb0576018c141828902a6083419b85c30b6a17642eb93410c9a15cc26280bf160e0fa458240bf82a6018c141826b017e19a435c86bf0e3e05d40cb8adf07d22b7235cc235041519a627c8ee0817f08d4570820b032e02fa262c5d9145a0fa45154337849a17ca106c24d057617cc2da85d90c9a15fc59a83e9165d07ee0318283029a021449f8f631269021615d814d00c60a441418289010a4d04326857f02a619a4135824103f6131419b41fb841a07ec583420d8b8e082c35f820d14d6284452e85eb832e41fa106c5c704161afc1068a3115c608be0c9907e841b171c10586bf0bd608340ca907f07da2b7a042c06305060aec1448085046e0904492408582a6018c1418291045e02140fd8b29098b01d4293914503ae3c5a117c84307da1dca042c6090c1616ec0318291050609ac15d8289010a07ec59a8b07145a24e404785c7032206941058adf017f41fc35f40858bd6018c1488283041a07ec304860b00c60a44141826b05760a245838a69108a24e459d8195237a0f9435f8b3120fe2b7c2c2926308be0d3a031c2bb05120b2c16b8ed91e3a05240a9814d027e08bc3ae80850c021ae405f8063041a07ec58389c314d224e459d819504fe46f459486bf072a41fc6be92f10401)))) (q (q (ReplayFast.packedGroup 6 0x13042ad85990d3504de33a83030c4204dc01b803b00521334260855b0ac2127c63a8c71178e0bac22f86e318e60e34377835d18fd0c0e33a84cd0606362c2b0817b0c4204dc25c84c10ab6117c1c684ef0d350c0e33a8621061604dc01b817b005213042ad8561093e0bac37186ef06da1a6c26b86a70afa1a841c6835118820c0c72e46a78cea0c2c25c84c109de117c712469ba7362dd21c6c36b0d410db624f907301f203f407a85610ab61304185836d026e1a6c2be838d0d4350dc78185908d3700dc2b0869b0d424b6c5fe46a18c4205ec2b08f808d370db40068d871aa20504312942501d919d61b6830b06fa1232326d40906d2180c8ba4621861600ec26684c10bd636aa22fc00b0012156c54b836708bd17ae63d8b891b1d0db601b803b099a130424f836d17fe31ec7a68d8e8b5f363c175920d1b6115f6005855b0afa3fdc302917489f711d45b3436d8982156c2b0939b06d90eae9008d8a86db133418583bb02f613042b08b7509ae0db41d58b6309f616ba2ccc011001612e4260855b0b320d3c30185d1880245d222fc45f062116be6c6847d16d913ee01b830b0052002c24f82eb0dc61b9c377870107622fec86c91ed224a36bc6ca8da90afa41b4211c40322e90eae1dd8d8b24022d8a1b6c39906ce0dac8bf430b89f60c2c09b85670ac2160a185c4c10ab615849cd8561098212e40bd85af0022002c2ad91e306da174421684230c462dd400684b909820c2c1d5917486170c2c87d83d68ba316647668b7486db122c1b68037007613342608c9d17fe368c6c78f6f19c10db62d780110016156c2b085d126f20db48f145d189823b342d7803702f615842e8837906ee0dcc8bf8b751b4636645ff926b1b611746008800b0972156c2ee8e63069d16be2ee855b0982133400580370972398c8b54583959e2b4c32d8ac689f713042ad8561273504de09b8601030600dc008800b09721334260855b0ace17748ba84fb1e5e160c22f83a11fba4fcc73188db044218d477d85af0535173601b803b09822f542ac8cc08b5f052c0a287148b070d3c7fb836b065d13ee9e89409279e0d3a09bc1370c0212e4260855b0bba15842c19174826f180425c855b0bba04dc32484fa826f156c008800b0c0200dc01d800903f204dc8ba94090159160e7978037007615f42c185ae8b63350c4ee45af8c02002427d82c726fe02b22c1c01100160dac1a78fdd044e13cc799457d801600241b88311074a41b22acc5670ac205ec0de8a5889f7438c008800b0c9a4f4486e445f8c0a501a209d0a705f10f367758ecf03150e3e14c8258855f1ad40f680011d890ab618d901485133d7c38484810c324a5480742598866407a0eac1d523e1095e1378279161108de48c83e907da2b12117c82b0cc6209a028c08300a2492210ac5e315a906fe11f81bf0d664b3a04ec09d03e508361d183a120e907ee05381e483530a548dc419182e6085205fc5d7263d02161fc843880c71a2c04540598576018c02c93f308b2182c326857f027e4d0421f828f05223dc42028153010a05341358289041a02fc0308191035207ec481890b082a120c6cf41fb81c2352c0fd8955082a256a0fdc0e101821c742fe822f12c906a60d481fb045e03841f18a1e845f352c2408d4883f7288458a80e1017609620d4c235035207ec156822f1472291451f80bd0d7a065c74d422f855a0f8c51d86bd238a1afa0fdca1b07c628620d4c235055e038405d811f0d4e03620c8c0590c164d049f9845902a60534031828f03220aec02c860b0c9a15fc9f9845902a60534031828f035227bc47983e313cd06a604282ad00c60a3c02c93f308b20aec0a9813f029a0a441358289032e06a41c788f911ce23b406081fb05760534031828f0512239c11b8257045d0e3e27d80bb046a0cde2f5869b01b102fe10682bb00c60b5402c833f27e61164305864d0afe0cdc2b9813f2682117c1478291080a0d240a98085029a09ac14480ad03b6075499b8d41071e02fa12bc237046623dc29288e0832326a447283e3134d02fe1e682af017e269447289b1135608d405d937b0db61a640c881cb121902fe1e684f9017e23e447388f311da4dec0cb80c10db61d94391851902ea23c205fc4f9017e26ec3c38256817f08d405d82af09f2095c50189ef07da4dec50086db0a4a02fc34c425781760abc0cb89050cde1c9c36c84db0b62095a1e6c97d11be26044bd8979130a02f411a8197055a48ec77a438f9ada03846b587450dfa3a5c8508cd2866f41ec18b420d85760164305864d27e611640a9814d072a1684106422f9dc223da106cee1128d06a64bf897d07c6237a02cc0591e2a0cda02cc06305760a241358283051e0a44042813f041a104c02c822f05aa06a422f80ad071e156494c83cd0fba10546b74559a6e243b222fc2bb00ae160c8c3441383b602a43ba85a8879b016404280e1035208bc15d828900c609ac141828f052204fc10680ef05aa054c0a68d4b0826105423a83cd08be17e438e80bb2616254a22fc64f0c9a15f42c1805708ca02b49948895281d0f3609f8063051e0a0c077822f00b202140708d4b08ea105415782bb029a0a441358289079a25dc58f80bb046a1c7408f85af0d861aa21e6c22f00b204fc031828f050603bc04280e11a9610540d482d502a60aec0a6829104d6) (q (ReplayFast.packedGroup 6 0x5840a8887107aa468c22a80b90ef61f3c96782b31d35054632b887507be05443bd41038c7602f4479885f1052214205ec2cb017a18ec32c88f30f361b6c4148882817b02f446e82390f0e0b2c38e86fb07220b7416f81030b0a08bc19585270945040e05e88dd04721e1c16588d5047a0a9c45e871d0ee2227c37d839105ba0b8416f82c1109a0f74196832b112e018428985270e721c7c391810310750a9e16582390e3a08e43c382cb0df60b7416f9438847302f411c851911ce220c28f88ea847302f411c88cc84fb0b7417083be847302f411c8523110508e605e88dd047223143a388831ea620ec45e802500221fe40c58fae84731444277418f8a464772081c4fd032a09b404740bd8cca040c2e6827d017a1eec47393410b6a3d7421740bd84fa040c2e683b90556164c41487bd110a1dc49a085b50bf218348f48f5d0fce21b443b877b10e2210443c8239032a172c05e839b054e063a2c9c2ab05c60b7c36d888f11761dc474485cb10fa227445f8f5307361db424787f320d620d40b087650d7e1b1433b87190c2e12b2155c5d723d2146436d888f0f161dc440f427d82061734155875707721eac13e86db1052221213ec347067a0b7c3b8913704fa17e42c987131e0a14642ca4593867a23ac41485150b251c4e2b9887d0fce21b443b88710afe172c1cd871310f11eae7a9888504fa16d47ae887c8eaf19943d5442f8eae10ba155c1030b9a199415587ab8f76239c8dd87ab085f10bc4518519918614623d5c8e70eaf148c43a442f893e1fb401280110e8e13bc0c588331f5e22921dcc2dd05c2176421787c707710aae08187ab0555146629085190ead0aae2e686db104a1f5c3b8889d01820aac45d852103fa1fca155c87d1ea61fcc8358239032620d40b082aa8f57040c2e6882902961eaa461c563118510be16e82e1085e209a2e6c66311921f0a251c1fd0e4509f61638e908207128c47d86630b9a040c4728838820709f411891bd0d8e1a942e6840d075a234c7a7810291f703d433183450876224c20b8d6e91f349ec6cf48eb85ba0b7c48044a3a0d603d447585cd04fa199416582dd05be23e447d8d7f1b560a7c47f84a312030e4c19544a391a60b8c17087bb1dee175c45184a3094e36b49e18d5c91ff199443a886d110a2a143b8877b11fb0f7c43848fba75e105c447882910d923e607a88eb0b9a23e420b888f0a4621b247cc0f511d635ba472c0f5068a0b7417088e491ef0eec44948f38f7621ac433865710b1210e421885e91e335e46a280f718e123be0538bf491db17543b548eb868a0b7417083bf0875239e4668665115921264248fde88af0d1401180f108ae03b23cdc79b0cc6197446e48e58e7210ea470c5df05ba0b841dc48dfa342236a469c2dd1ad123260a5878691870b8c16e85d70a321342460c8ad0cce232242dc88b11620fac1ee87852346226a424c8491172197445848498cce197c46c484391a2197c456483785c60b84316482b914621dc414c2dd05be148c1c8832a8a5314a40c5477185c20b7c3b847fd902a1f8c32e8817102243c43fe48278bb20ee23e3c34505ba0b843e3843b0cc61f0c1dfc5d9077d207e1ef889c9037196c46443c1868a17641e047f782a610e2360c0250022177436047e5856e4ab23eec14d00ed115e22b88da89df0b8c16f84ee8fab3d0c63847d38bbe0efa3e8c1530f6f1edc3e888b90caa22d23e8c65b0cc223723dbc8d511b2195c45846698faa1edc42286690f091ef617182df0b023a1a3ddc7bb11ba197c45a47bb8cca196445c47878f0e235433388b48f730f7444d479f804a0044260818a8f3b177c9f4479b91b2196446a41f9858e07e23cbcabb1a011e1e331866511611dd609f809e89df15fc277477384463b8a3b8c45307a11db627e87f28ed718047da476584624fc23add1bf1e3908be117881a8e471c8c3fc475785c60b7401280112202175c26a471f8e3e2312391c7e50cc61fda38fc8c10cc6216a38ec8511102198c441470b91a2232432e885e8e0b1fcc0b088348df72334464866310bd1b8e45688cd0cc2232236dc8d10cb2233236cc64722e90f861f088708d871dec1f688808d8317840c546b3900a09b43ff46a785be0b74195469b837a1a3233ac87123461dea326c88b1126188617082df07da0f843bf914b110d173616e83ba8b5f0ec488543778f4e20fc13b886682fb0ddc0408403275105b60b6817d004d036605d80d88b330154959457d938209b413d89c68ab3020c1ff906c89f716e4968445f820e04a487c438d8a7e0daca00438b8a4244021b6c02f241d0d763ac870521b10d46111821922ed0c2e1e9933307a90c0e021894e82f7130463d4137807613040bd8c7b02f60c2c26083511b5613041858137099a0044014800b001a156c24f80f91b0635348d083030b5e0db46d14351898213340bd849f20e6363a0bdc49f0ab604dc1a8835d02f600dc008800b071641cc1a78559071a03e41818bec871b0c2c01b8bfa86a305ec09b838b0022002c2ad834f060605ec005855b00220d3c1f8835d06a20c2c01b8029099a18547a18559186613ec61a435d82f60d44266803b18e20c2c1ae85cc86db0e2c1a7435d807600a430a8c7907e61c2a1a8c0110016156c32643038c0a50920bdc137006e13342608334826f15840bd8621026e) (ReplayFast.packedGroup 6 0x181c2fc815300f220a40ef80930282008a049c09310c620bc41f87790b8a09cc7ad91c30d71024e137892f012619741f58794812720e442585d30411008e3ed87cd0cba1f7a00fc847106a217c12b888f0ba608c410586bf1e923d6c0a087d68033054416e82df065a054c03c80e10e1610bc00c8023068a004400f833d013e1594049829b0aae350a04fc0e1003244e403c815303be054438582dd05be0ec4a1c809f014e20dc11c41df9132224c32e8852813f00940a880750022062c0fd80250022062c04780ff1aa9006603c80e102a61c2c011815100220afc0ef80930032079c15e8265283a00440498151004a3c649389335031a01d407f8cd11ab64bcc635401981c2006419e809f015a01d43fe880483bf40ec2b284410b52144c8c64023868a008c0a080ec81c317547da408f8d66200203cc1df1022077c1c084a30c020f840a883450a4e146c2918377243203fc04780e10c6e1d7421b814900f21acc1e0884a80f303d416f8deb1afa01e40878c8681c3023c0ef860107c2054425185270a3603fc90c83770a460b8c170862d1dfa216a047c1df0c020f840a884a30a4e146c07f92190c2a023c0a5846f0c76115c6ad83890e061c1c33582cb1d1e0a6a047d0f103be18041f081510946149c28d8513070213e400886370eba10c404993350fc61ffc406880100c2054c07086b3011d09be26287a104de20b2262c27904da1e8a0efc3810c020544262807503be20dc31886c1014e07820efc6010c661b040ef425784ae217a1c0c15105ba0b7c1c08075065913160a884ad85be0b7419643bf85ba0b7c0814381877e0e0430083e101fe159438288ba870318041f084a30f3e18ec30a834705c6007c19e941d1fc6356c16f8d551ab23bf4167835307021c0c383866a89471a9c0a844418aca16b2217c7cb0f8619743d3441783da0ee6019906084670ee4468408f8466023a20ac15301790f8617182e107b50f768518731246d0efe2ee876a82a30efc0a883e107ba23b405e43dd82a20f7443a43e190a221d432f888487bb2204361887505be0f9c436920507c10efe0a8841707ba05341df876a87bb105c0a88875110a196c8db888082a321f40a887e72376220405c888302a6214432e88850ed6177c1ee415182a2220405c8883082a19740fe888521e2207220bc0b9110510560a9885087bb21b41ee83eb0ce9054617082df02a202e444187d91d421dec11283d511f90f8e2b0851b09a10f6e2f085c08557180495d40cd819a238415543d99182217a1e0c2a70c9a468c1f387b8877f177c2ea82a68773206c456439b85ba0b843ce43778bbe1daa160c1ed1a090ae6112822b03a10a9e32682a707d60fa445842a78f0a0a9c3c742ab85721e04155877e85730ae415583e311150ae644d83e9110d03361a282e1067a0b7c1e883d5019a11a2155c3df07b61e1205ec0bd0172219a043c349219d01e603c8086854f0f9c310428f83b64aba145c2e128110a0e02a93b6850300cc175425384a63bca061c0c3177109f61b59394847b0e94409419386e213b205cc6150171063e1b88ec8828f089494d408786a6021a09ec37d1eed040e039832c81ff4b4c3f140e18326065441040b9817a038407f80b910b2217c08182531ec22142081c85f0ef2040c1f488528207063c42840b981fe02f4070827d017221ac3b88855029e214c1ef877881ff054c07080b9068a0b8419e82df01fe08a415d82b9056a040c16988b9109e1f7c23485db07b220f44508275088103fe070824d05ae051c07f813d01c202e47b18059110908e66ca88f918ed051e1a28111087104f6070813d028e202c3b7823907d2201a11cc2dd05c2209a09ec0b901c204f483582a2827b008c40b88df047103fe40880e1049a0b5c14783c1068a10e414180b911a209ac09f814d0be616d49ea843f01fe21142fe866881ff008c1a280f1098a211c4478f210fad038609e8661017202f411e886b10b2038446d845310aa0f940a7877881c304f433080bd047a21640a080bd047a04f43308859029602f43e6883f0bfa0b743d383771eb6038436e86a501fe103420b83bb10a508f609e866102a61edc3718059101508be15a824305020b5a09ec0b9017a218c46c82bb027a090c16b828b0f86008c1a2828101e2212c0a9813f116210e43ed84151e3d04f641c80bd10c604f413f823c827b02f4431883902a608bc09e86bd0f1d08f60a487c2827b22c405e8863017223641a28023027a051c3ed80ed0f8610e420a82391e3e212a11cc2bb1e4908be05e88630172236415d834500461afc7a4822f0f1e04f40a387db01da1f0ca088f25109508be05e886302a622c41a282dd029210e41f488f6837f089416b40b9817a18ec05c87b7037e19540a988628413499c7ad41bf8c7602e405e87d110cd040e1a38345056a4f6205cc0250022040c05c827d111e41ac104883b0ba63b8499184f9037e220a104c0b904fa223c2e58103004a0044770932309f221f40dfcf530a2a062c466863b067a0d1c2c885fb106a22ec3f988bf046605842478195037e468c44e839b0cee1afc38b82090c3612b20dfc83504661e2c96781bf1aca1afc32080d50d9502e60818f631106146432b882b02063d8c05c815184fa21b205cc65702060b8416f88751dc2144429288790fce065483588310466))) (q (q (ReplayFast.packedGroup 6 0x2542894239841a029c0279361185108362688239041a35d211cc23906ba1364709435d80c2111a11cc239014e3004106c049020a029c01e82a7041a36ac2a38d60841b14fc2ce803d097e4bbc17e85df041a0ef211cc095014e08e45fd41d59f8e43ca08cc1bd0b9901260508cd306ba0d4c1c186fd0dde44241e280491d2e07549b090a1022e04647f78d7686bb07540538c050142029c5f0835307061bf43778e97009e4d84850913f206e14bc61442e7a0de35d216dc35d1aed07560498d6e821b04340ea42a7821a4ba2060c0a319a5024e049829b0e8a13e47568d410dfa1bbc88784d71d2e3a640f3804f0dfe030401d82e700fe0d4c1be82db085e14cc6b48d7702324cdc83781d9099a477c08690210a49024e06080930537028466940939a820b9c02793611ad201ec03f835305b60fd415380930706439c37f86fd03ce07a419d8e970dde14cc29b8539206e443c89f8d7109ae136c6b98d7706ea166c39284b505c20f1c2e193d0812736dc2638aa3075a0a6c07a918b01250a9e6b4906f206603d415345cd836a2fba060c0c10b97029c3a287010cfa02846688ea517b913b68348d7281830304268c0a717e211068e68d528183029c06041199a8240dc6b840c1809e03045f89361009e0d4c16d91730e8a34fc37f87030dfa439c86a842f0e0e3a5c0f581e9092214e4850913b09b6046439387250daa1d7c168864509d90306173844106a6030497f838281830d4c86980c11aa511060278bf517fe2fb460083f5097e11f48f393150dfe300c384853f0b3a4ce2173cd6f1a82110416d83f506a61d1437f87090dca0b9c21744418882172c2e68dad1d4602846d584d1204a36ba2e6c5cb014e2fea2e5d2590882172c0538c008b9741bc07a810d0142029c5f683f517ba09bc5f944418b96110426cc04906a613646ae45cba4b2110605384408b8b3dac6d5444188822fea2c9c47b08ad14be08b8c23078a3fba26ccea70cf619e433e86e50dde1c048488f82888f028411c444186a6110211cc44709b20d4c5f2823919e5111e2238ddf183a5054297444797e2354c1ae80c1088e4afa2c7c33314f115761f882e08a8f013c24084571849111e89084468a5f479c0608dde8a4f03ec14d452589de18d2291c3ad0a3711f428c44ed890213b2173c47d07620b9a144cf5f202e404414445198c3e4a547ed44ef86ea13ba28bc40305c1144e6f483531d4a19f4380851323ce38c2289d0d31a650f1e1e386ce8a2300bc8be44ef8806151c17044ed8c3219aa26cd25917b913461ae8cdc84af14fc2ce825707b11056040839a84af095c8948414898b0df4256d27119c501f603e8ce689471574862915088bb34848348d3a88af45ec8af44558c5e076c998811300522d82223cf831d4a4aac33c4441a48e2fba218c3751d660b82217c07d2161107e7cd808a882b18bc2b4416d88fa4e9a008c01102d90146008805082fb00440be43f7802241021f1c01128510f8600891e28197004406540cf8022033a1ecc0111d690f060089390877f004483c439b80224bf21c0c01109b10dde0089052869f00442c743478022180a1a2c01121bd0cf60088eb0861f004475442fb80221d22171c0111d150b86008834e82cf00440b340278022009a16fc45d01710b760eb8b4484af00442ce8eb5247e095a15fc47d083d02d608580b520ed0af61fb8446856311ec9f38f9307090a9e1d6829b88fa3f348f3426f8c3a12047e5913c8417184413341b7875245d20cbc0110a7e3ad42ce837900fe4bf4105923f09c215a408fd39d2861030603d802d00920d4c16d86ff0dfa1c0474b86ef0cfa3a6485091ed2212019c0cb82b1018206dc34c86d50d521c9c26d84910676444c1fa811e84cb0aec871425783ba4332124c2cf040908e68ea8ea484670d5455542318cfe0e1a105c0110a7e0de4040942f207907ee2dc840a83bf3eac1678f948353020c204909e834f0e941d3906d276506862f18fd682a30eb417d41038a6a424a07fc77323f5038628b8950819b0ed421b40bd802206840d38026817300447ee93710c9d023e5b98f0316e901e616d83f31fe9009662981b51831008e1b3831906224cb418740118022234a00cc02f1f71004600880bd0022054c00c834505ba052421c83ba8033004405c8897082a053400c401f8336165200cc79307d222d2008c011003205441c9839504661dac00f8011003205441ca839307b2177c0a493b0803f004400c815107260e541ec88e1029a0a9a00cd1b70baa1dac0088019072a054200cc01110860e4c0a84011804a00440a880790032007c42488431e6e148c28c80230e8e11040c580ff011e16b4a0e8d548047181c070401f8292006416e82e1003e1f4c9d8401f82a20b7416f8103003201e40664019803241ac01182951e5600640a8906b004606a42f08079068e0cf4111822104861c2c220801f0aca144c9388f8b0a5d027e6be8f6918dd008e0a880790032008c04f8f2d0e15027e41488170cba2052011c01902a20efc1cd8f2d0bc21de4429824907d6218a00fc2e305ba0f8a00cc14b02a20efc16e82df02a6006400f860727321ebc3d087a70ed2174c26282310d721b1c33984ad00c203641ef879908aa1eca00fc2dd2732006430385f902a6008c00f40939a9e361407d8dac80470b740a893990032) (ReplayFast.packedGroup 6 0x1b3c36e826b24221c1437c8d1f250a144a37cc6f919e63474385c355078d1c166318c5718b6318437dc035094e47f489246dd8d9e0a0436285590a4a1b748ab8cf31a1e33ac7d092d88dbb1b3c14087510a4a318c62b8c5b094e48243758671036a3ff2367c2810ea2149436791f5193a0d641c186ff0dca482463546cf99264bec6ef46cb825a0342362c2810a4a1b1436587510dba1b3c5c486dc8df3419466846dd9a361b0c67946cb8d8a47d4362852506b21b2c17f8dde8d9f33dc8328d308d970f1c6f746c58a4a0a043a88c7118aa31ac01a861322063302282c4d70a090a0636286cf0c2e149464a8e0f0b3a14fc83191330d0a1b9c0ee828120511b1630b85250d96185c29286c51c1e00cc30b86dd224633d236ed0db00661a14373902325f6349a367c6170a4a1b3c36e8e448dc707742b846dd8c2e32bc5c48e5c8d9f185c29286cf0dba00cc30b8b892246348a36ecd191bda0bfc72346cf98ba32ac65893a519151b2e6fa8caf1cc2419472246c598ba32ac6598c8b0c270d647b54525a0d21494365831d00aa0dc48e78f8d092a25340c98559076a41b436292112632188c29f81dd21ca15fc309886904c21d4c8cf46cb8a4a185c70d8c730d9e48443658d588db711dc95346cf98e63564365839b090e077424188088d9700c435e90b28a4b149418e8055239e47bc4a684c921311b167779373039a1b0611283d28a4b149430b8d928a4b185c70e86170d8232541df86c519ea37041ac85248d8b3254361d36921b51b0635f86171bc2185c35e816c8d7f185c64a41098a7e414485381088d7b0d541ac8d248b971bfc38485ca8baf48541a9864f0d4102ce02980b3004d042620085d705f9019608480648d730d1c78546b38ae2433485f46a981f63202270c4e10bc11a9e2778f3f20511a960ed91a481ef03dc6a4469f9ab6368c0da82488c8b013c32246999dae389a345c33f27e6165a33bd1ad10fd19d6750822121c519a606783d68c9b04cc39f443189de10c2322d28d206d1906640811b197518863ae90ac89a314fc81084d10add187e01e82a68c2f018c6b6460f9712362a2fed2150bf9067e0cf93cc8937102c24d83a9004d0b6e16d901f2065180e14c927e8bfb4a8c20585b909a917ee0da8bca8bf301cc38a45e1a6b616522edc091131513b620384ed22a2175e8b1856883f70d1c0fd86348ba3129c0dc86b089db020c84b82e089b34d8c26c8c4489b7062c24c8a9287df0fbc8a844d9a6c606d460844d1868e18d225ac027026b0ea405b4015877e193c09a937f002a03aa1f7d3ff0ad105f61ec817d0ba10d4e1138f031e650b6e29f81d728690afe246815480c7136c85b806284732fcc07e8bfa821713342eb40c181f22fb2031cbf10bb6018c8eb84d080c71d1402484db01821bfc37e92f51ebe3a5c37781e72142045c89f910f078a135c03182db1ade3fbc11c40638a960df416d8239266e14cc80740499aea176c02484db06a613b425a90d68093176c6ba80631aee0afc02484db0216136407b83ef1a8113663a286fd1d2e1bbc850913f022e0f147f7939e80930afc024810b1a860fbe1df8238857f14fc26884cd006e075c2e9856f20421d1437e8e972142045c268861520660eb426d83bd07420e8c15f80f501da350407c8d6e857f1d1437f8709057e35ba031c4d100c61334819906922b60eb4268853f0ba6028c26d87450e021be408585e1199e0efc26c83ef19bd018e8ad85f90146018a085c10b09b5018e26d835300c61d1485986fd00021bbc82a8cd501fa03dc69783bf19d917e605184d1207214fc0eb87450dfe1c24819803720420ef41d080750a7e13340eb856f0c2a40cc1d69311003a4e2c66e85cb19bd176e2ed8d688bc3028c66a45dba4f6136a2ebc62f2855174e0eb92b08b9b1fd401f82fd24ae430a2e5c473252d170e1da90328a8f3ab462a4539801a451a28bc5430a2d14de2a09256817b02f4a19452f874a0f42268c4d109b5149607c80628503127c14045239d2a1a7a289cd15242234d226dc04918d913660518ce082eb136c0ba85370a9d134685a8d52896b000485944a3878a4d0a223c02b1ecd0f1e34590da85ff00c424092a685cf078455f4151893e0542106c0950159042e1a9806280cb0ffc80d4049814e012417380a100c9024e153814127d501260508093009208341be82ff088e029c04980490216083417383ff00fe0d4c1be82ff094646641e3837b05c2338c29983ff06fa0e0c37f8f5f0aa2185421c8153028203bc2d493970c1e098c11092a90e55019666b806517b9083605382e70126012403f82ff0142083466f80a124d62f72251c2e717ba45cc668444787fe042c01e933123e201fc25182e1078e0dea217c5331ef90b9e17382da878f4cac243812921f203249b542e78126012403f82ff041a08e685e8d70841b4cac1a284870252032479440939ade029c0498d6924b22fc2049c239041a0b9c0494239814e08340868239012602843a286fd0dde1bfc7af8cd32312359c30f855117e235dc299830f23a635c21aec3f308e63f2c1c342398472083402482e7820a0b9a11cc20d021a00ec3a28d731ace1bfc26387091ebe148c17e420d8b9608348b98d52841b08e4053820d184200f41a9838305130a2437f4239841a354c25588ee841b083411c804f26c2)) (q (ReplayFast.packedGroup 6 0x82c60d8c25036a3ecc0fd848d14d2295c54782770bb5042603f906d06e214fc769859d0345019e022808d00fe41b41f882810196019c27687190ac645441d68fb307121bfc3848c1b1842187420c40cb80fe41b4034c3710a7e1674272935680cf14f40228281008e0a0419a8c211f66123455e861d16e215945b6405f8eba46c4131404797c630ac3098c2e802b01fc836840708120dc4769859d09ca3cfc0f890cd2862098c0488014808b023403f906d02c214f402f840106e20a0429f83ef007a4d948538413039e45442688109077a4d4c2ec804724be05749b1925f0aca01fc836820b080200b41b8853f008a115c0f9806708ce166c0658309016e4f32033c3710afe0c5c02080670cfa49b2023c371060e0c1422c930d033e166a022c43f005a01fc836837108de114422683890dfe1c04357867d00ce01a45c98003008201140238163062e08d42c08f970552087c3558121142e198c50a43ef811a14f402f828107de16740e7936307760cd4539841114f6159452a441180fe41b424d8a7708221714389449b889a053c53a83df1221115e099864908cd0fbe0b0853d011a01fc8368371050214fc38281cf066a1c8a02fc281011a115c9b2936302c201fc83681cf00be017424693650936102c1e985b51dd20fba24dc5b9074a0e841f7c5ef14f90f0636e8a6e80bf0a04046816108ae00f402f9365039e01fc836849b0b6a50342b191f102963ddc2f7837103f6126c305936315222a3c32a8a8c80bf0a0404681610a7a115c01e853f00fe41b41b883ef09924d940e783c100be178418493fd240d0f061b8849b0c161644a1b8597211e07cc1e08221129a17c4177848d036629f222bc53d050217f42ce936308ae1c4a2fec53d02c2023403f906d06e214fc38283710a7e14f40b0808d00fe41b414081cf0bfa15a41a3840b074a497c2f0871f09360c24391d36314f11c7e004871d866a2532382ced30347139413f81a30bc1126e1b8849a8d3f160490d427f86e21394a1883170c16504a0b0c2810d3e16740e7808d00fe41b42038405005a1c1429e87190aca158c0b0915126c63ddc24683bd07122a3c2f3870114c619f413f8b9319a91c6608291f082c3158c8a88f77091a0ef42f38091131627b40b089b88e0b1a7c2ce808d00fe41b4140853d0e0919c668d8e510b27010c2c94457805a115c2538671005a06cc8be81df1a291c5e1678f968e0b1c146c791cd19ad1c4e70b8e13239a077c6874705880a00b430793930df745f469886fb1a5d183e01686c3094e183a361c481244519c69c986708d6308ac1e9925e8d3f023427683710a7e01fc83684050a7a4d6434f93631af2077c6c6469f805a115c25381b30c1e19c68be8d308c1f33841188db08a7b028404644ed86e214fc03f84ed20d9115e9b186b0822f0b1c871408d811a045c6ad408d822e185c0468d9284af401c7fd915e811b045c64b8281015a02349ae811704ae115a26cd03f20d9115e3078d9e811b045c63a8281015a00c40448281022e115c04684d90ce21a2435d83d907f60ff402d862f03fe079c3b18141047a14f44a483b70b8102360188457022e35f42ac80f7011a1a2435d869e88af115c36146dd951e196454846c3822e31d222bc281015a0a040e7811709b2115c6228c410dba301c07c8f8903ce1d8c9ba814102721b0c62146dd8502045c22b870518891b0e23a898a88af115c08b8d9e88af1c4c22b80810502073c08b84d906e21b0c7c48ec303ce1d8c9ba812f028204e405c871708ea295c54885650db91c5e6eb80f91316197c4cb46c380b60dc438b86c308ea3e2454581e722e11c5e7bd93748d87375c07c86c28e271c1422b470b80b64112382c05b06e21c1482246c39ef226440f390308ce319c408b8d8a8d7f1a1433e8b928ce3045c1408671197a17445e94671a0ca115e6d18117822e31ac08b828122b22fba20ac35506b2305420a8bde88930c1479991a886f30b3c23d8f96822f045c2248281015a0de4140811701020e6c3858bfc822f045c30b915918e5045e1bc8281022e095c05641178d7e456408b847b08ae010c62a41178502456435f83d926c631ec0e783f100b60d5429f912508f61c0c37e86bb0ce21b440ff81e7022d1afe35f915906f202041cd8c7886f30a041bc8bef06f235741bc8c6b00d700ac23e806a86f30de4282c483284d1186230831689470ce4222437998ee14141f9847306aa1b0c1bc86bf00b60dc41c386fd0da231ec27284a3286114161bc86c30a0a0de435f86c3089200b402d83710e261394a188317193611641ec4713a4ba32b2251c4a3062d1c361e284448dbb196454746c388fa1afc040853f06f20dc4140844909f2073c36e8c9320a206e41b883890e061c0435d86710cfa40ac02d876322e208f418b8a8309ae4fd235fc281015914169ae8c7a88930a045e3437986f2185c6ca43798d861afa08bc43f06f202047469171022e04bc09f8449017229bc2cd865d0a091c160f38f888cff0d64869867f204d08c611890268a0700d4281428181460a0237cc5ed19791b3e31d86ce8dbb00d492e46c5806a1b12367c1e721591b1690690228503029c14045c59a0e0d642e2449b8936102c1d2925e8a4b39cc3868e7685031b141408525192e356c3a890651b4514962928d8b0d8b0a043a885250d8a) (ReplayFast.packedGroup 6 0x1649d6853901d6350c21f4503815a14f402d83710b96176c28185d08bb7090c09f92690ec517465b580ad0a7a15f400a805b02aa04940958d430ba2020400885d9826a0f622e8c9a31342198c4ce45cb815a14f402d83710a0602b429e857d06e2163c2e2c13f0d3e1d8a2c7c08102aa04c409781251a861b5c13893bf01724b122bec05b01020dc429f91710b024c2418b8335091a1134828453d8a7e15a2138c57d136626fc13889b48a4f02b409d9240861b0c344a3452595962b243318ab48a27222445783eb0f05140e34f903089db2bd43878af688e70154239449b8dae04cc09683ef045a17041e5925e88eb3ddc09f82a908e70dc42bf8ecb062d11b647192b7133d11861b883cb08020c5c2bf846c88a33ddc13d443f93ee10565068a0f1415104e88f89b8882335f424182a888073ddc15443ef8806494a1b6c47b09023ecc65f8f791cf50c1e1b8857f27c20c5a161c0d109190ad61b8857f08c10aa656c9071175219645a9427585020aa413a8b4d128a0f7c5a742a9924e2c341ef8b0e85032c8449983df164509fe6be8e3d1f9232a213dc27b16aa2cea13dc27f04f609d4592427f960e09c4588426f84be017a124d43703e6165a0efc1df1af908ce65e85251c9d08c69768b1b04da2d020efc1df1b01068e0d18d7c803f0ae400f81d0843f49a415d90ac83e30b1c1618596803f067400f41df88f63e920dcc57d137a26d433189be834737543548cb8833f32e423a8cba832f40fc0764163826e3c6c1a3801d030905864d189991335048619a89dc82132e9c5d1865d16a103ee4c889fb1409023619a831080d3484c83d894c808f011c134804704420ad477c82a4808f0a8c15082431df1011605b8026802b35b430b80451bc20a04022861717ee185c0228015011a011c0cb807f073614fc70f81b3005a1674352917d06f23442023c617008a3564022808d00fe00541cd82810c2e14fc02381db226a4ac4014803d093e01a461e9203186101a629f81db2562127c89a803d005201fc1cd80a10d7a387c90185931a31011e02282810c2e2fdc1408617011a005402281cf00fe0e6c29e86bd1c4206e47b58e1f008e42ac08791f10ac6163a023c61706f238e2022c08d00fe00541cd906d00d2023400a853f23fe01fc1cd8281008a011c0ed9135256200a401e849f01f602849b1810906aa480c6df8aab19e503ee20a9203181d011e14080451816023403f853f002a47fc29e8045073603ec9b1810906aa011c1c141099be2144467c40458502023400a80450242076c89a803d00fe0e6c5ff810917e90486046807f002a0a04022839b1836309407d81b502120de461a41099ed60d546114045811a005403f853f23fe0dc41cd804504d6076c89a92b1001200f424f80a1021206e409081b9005a38541aa8dc515563402090d3670a0611bc26b93050626085418b4109805a14fc8ff807f073606cc0848d1f1cae08cc6e84109a2fa480c1aa8512808b14f402281b9011a01fc29f801523fe00b41cd80fb0ba2381c0848b930cf237149c78e1482130de468e40fb811a01fc836853f002a0dc41fd83fd073600f484a82fd076e3f147de84271cc615a4275931b002e2524741823d07a60bec0aa822524d2166a022c08d00fe14fc00a91ff0a7a00b41cd81b31a16371c1198e32802b185c0228d59011a00540ed807f20da03ec0b0806881f701141408bef0a7a01146b0808d002a0a9c01480fa819718ac2b74015808a185c6ac808d01960efc0908015021104860228281181601146ae804526c6077c6ee40cb81960a040228bee819702340658120802b01fc836805b002a09fa090c0451bca0484046816323e2011414081cf02964d8c52b84731abd058e0228de5011a14f414081cf024201149b1816300fe41b427690970aca45448ee8f77091a3e5c54786631519058e7d580478e061bf435d8e971bce011c89d8dbc82bb00bc92e41218a7a01146b08d57005e03ee9818cd0808f33c49b18248808b0a0430b80fb17ee03ec046804503b6011c0b082810c2e028409091cd19b103ee07d828117f60a04046804503b6011c0b0815d01f60a9c0148bff17ea129c36140fb808a011c0ae808d03b603ec0b0c53f00fe0dd417084010d4d057630f808c81f703ec6d58e13005a129c241922281f700b414080fb024206e48be8cd7005a4972090c02d19c244ac8be40fb8502023402280470a7e01fc1ba82e1080213bc0ed805b243613ac2e0862b0ada16043b1845b0e39011e1408617008e2fdc140804717f60a040468045008e187c03f906d00d23ecc07d8bff0d8a307207dcc4d26ce30d2023c61701f6365407d808d008a076c30b8047218e40a424f8e1f06da383a023c08d008a187c07d802d011a185c05080470c1e08c468c40fb811a011430f808d00fe41b4034828101f64e4c0508671005a1bea07dc08d00fe41b4034802d0142183c66b93031c2d011602280fb0c2e0a045fb4067875a019a07dc0450c2e387402286171c1206cc0ef40678b960e1a023cd25260639aa022c53d011a019c0228281008e0efc084807f20da0fc48538c2122a20eb460d812117d2149c60440478502023403383bf0a7a04240228047077e01fc83683f1184203ec090c1b503bd03ee5f48c0901f609ba033c281011a14f40338109039e011403f906d06e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c622881de8043005402c84cb264a008407481151a8602c478880bf002a4c9426580e90ac2158c0568153027e016c1ec817d26fe0c1c1308161277e27da058c059002a132c058821902e2060c11280ad0102016c25a83d881630164010856106e202b4058857d0b1d008602c8015264a132c01080ed81d2045202fc00d2485007ea0d824b003d008600a805901e602b40108d43099a0482010c08106e214fc2659325207e049491783f7024603b43ae805f001a008407a8b6b1e221caa07ac18504a2092c39540f3802a4c9402c84cb099a03a40c0816f015a020402d8027261a1c72074c08309b1039602a83710afe0bec18b40e39fb235f2070c5650d72003a02fc05f0c1a097ca1b822c818b03b4077822f0a7102760f8895880d3064c0344059802a016404e80b100e203142b290eb001d031602c809d01620154039894d150a053c1b891810afe16040c98015206a05140a6813b01ba3a541dd82c9018a350c10589f70e7e3dda062c0c50a7e038410c85b9061502c60a28371002a14fc0568527029a053c09d805b0ec616042c29309062e0cd41298ef32066091c7778ee9061e407c1318d4304e2104204ec059016201c400a853d028a00dc04e8d4300e62772058c53d06e201640a28015264a02b4293813b01023edc3b181ef049e02c46a189dd066a0d1c16d405986e2005429f80590c2a03a407a81150292052c04180e30aca0efc7fb834701ca412c12c800f206606ac07980a3043e3ddc07d40f386e202b438581e701e603ec1b68233033e3de45fc40fb955e2a9c1368ab481e74efc0b440e381d20454041814b0272016400a853f01e600dc02a80a301f6038c0e290cd1e560634010860e81f7015400a8037206a0454041837100ee1ae41dd8015022a020c1b8853f0a7240149cd92910bc103ce1b8853f01d204e408a80f500b20054056870b00b6176c0f78fb701e60ae49be80e30d66003492740e3810614fc071816681e70dc404186b9002a0dc429f8083264a14e494780f3077e0d1c2ea935705b602341828b731eee0aec13f40e980b20dc400a80fb02b2159479b8131006e0714795818d004200741a3901f01d24a0409f80eb1a8611b2074c53f00b205642b2801501f604c401b81c51e56063400e8ff700aa01d44a6837101d207ec22d844d02a903a60ac8059002a03ec09881c500ea07041df80e9057d087e6be8d8106ba344c71d91f5194d04c61b880ad1dca02042be83d902aa04c409281fa82b303ec02c8371002a05640e28075014609bc10f82d684df01544a683c5002a071479581c106e206ac4ee8d43010609bc07483f1080a055423782c30e2e3f6216fcd8318f50b0e6be8d8106aa0e1438186fd0d761b440ff86cf0889056602c80fb002a14fc05682b900b60564a0d8fb71dca48bc0928405057d0aee119841f18f505a67f6819082b3350c0ac94350241056604085d902cd03ee02c8371002a03ec2b2800f1e160d1c005801d031103ee02c91b500b205a41b8853f01f63cac78582230442180415d859681f700540b4903500aa00dc03b8059013a350c07d83bb06e214fc0c5815901461784182871508de054c13f82cf08250aee05181f2813b0dc404186b901060dc429f853920ea40141a3805f01d607c416f809d0b2d06461c48d7c82d302b402c808106e20d1c29f8015264a176c7db80b10b620b6c19a40b1824a48bc07584070c0a0f6c29c405986e20054281853d00b204540a48139029605a40e28075230216042bf80b1242e17dc2014169822a03d402a8015206a05a45b585f70bde08842da82630c3e0efc22841698776045400a80e102d2487c82680f30eba485c2014169810614fc00880e381c63fda070c083264a14fc2f4903f1fed01662818055002a00dc1b8853f00b22dac0708d4302d201dc20a8153027e090c16b92690576166c16189f682d3015401b819102d201d49e2894d261a009a20ac015206a0eec6a1861f059e272c474441391d227344e940e180b22dac0708153027e469c1218f11045e0b5c2dc90f904524072073c9d713aa19544e940e180b22dac29e850301c2055423982a902523dda070c53f061e123202cc50300aa00540738d4301c2054c09f805900ea3c74783894d261a104c0b3921702c24efc4ed44138f921f1202cc0e102a6039c6a180150a0614f481a853f001e3c8c02c8ff71dc2082c4e48415082627cc13f42c39eee0c1423340e181ce350c28180150a7a0dc402a8671038a01d40e09181129a16042bf930d0d3e05541618ebb0592099c2da80e110ca059c55b469f82821b5c034827102664efc96246719a86005401b818b003a41b4105862184e2187e6be848307121bfc341808b18dd039e073850281d3049c03440b1810601540b3906d01d202c41648eba81cf020c00a9035264a41b41df83bb1eee40fc24685e91dc20554073827b1afa36041aa809f1c0d183e1b8900501e61d7402f859704be07ca2fec8f513be0f7c4f4426f86e200dc29f812301e214e475d81f104de03ba078c37101da03c48028f450c41176e1b881f1248117464e8899103fa26b22e5c75d23620982281c01506e202b402d853d0afa140c81991dd0b9604540a49031077e161420145cb802a140c819853d015a0dc429f808120a20e849928ee90b82179c8ee803f09a215f42c7813f1dca) (q (ReplayFast.packedGroup 6 0x4efc0c883550dfe027c3418ca311e2022a034c021002a40d400b93250a7e075c2e9862f234a132c731906d06e2015408882a5087605e477883170b02017e40187e103fa1fea010c017004201c41cd405d8fca0922010c05d002e008400a82290162076402f85b901a1017600a80210162076400b932500d20ae402e83fb1cc603461e987f5066a4534056405d802a076402e4069802a008405880170a7e07641b8805f0c521fd42b4833501a241ec03480ad27420c4a068c5b9044a08441e991490621017e00a81d9002e4c9402f40b1802a005c29f932506e215bc7f18071810201c202fce6300bb0f640564021802a132c00b93251cc602c200bc015002e00840eb805f206a4c9407083bb00ba03d409080d106e2192409981250b820f2c95a41258a7e189412e83ee81a3075c9dc837100aa3a54116812d079e034418880752099038624680e08243084c31585e881c33ddc00b80150042075c0708075157903c6560891a81c3005400b903500be008401b83bb091a075c0c4801d001e1d1c109837100aa4c9429f856f20da18942e083a50bf20c42065ca47148a1954521405f802a005c2658021024217c402f80cb06e240d429f808d1fee0eec0a9813f0036420436c84688197005481a853f011a3fdc00d83bb210245d4312864710c9017e00a80210996005c09085f10196123400a837101460b4c070856103ae017c0bc80f101ca1b243ad40f1802a075c7bb816b02f20dc416980a301c215848df80f1116622bc32a88b680bf0b4c00a803706e2015405181d7206a14fc0a68f770776052409f80e10ac2017c2898171285a009a02fc03702460dc402a80a322ee017c151852303e6236c88840e183ae14fc070856c8197123409280ca81e341b430880f0824b158400a802103ae005c7bb84cb024217c440480e50551048e02a81931d2a01da065c02101960052090cecd01eb071410782d501ba0952076c14d01d903ce9ef8ba281db0eec5d18b8507d62582065cf77013b075c56340178042005c04e853f002a075c2b786250c564c942e084010161027600b80150042027406540e986e20f2c20084651fee118c00982b4819705f4056409da60e0052046c401084501763a38edb001d007e0178033178d005e00a8021260e017400a802103ae0dc429f80170ade189414693d5013a003a00bc015004201740eb932506e214fc26684cb0196189409b8561051a4f5400f81850b22170400b801d034e0232065c015099a008402e81d721ca1714056409d8496027202ec48d00b902c629f8ff707b201c603f80ac80bb017400a802103ae4c9429f808320da101c204903f22ea032a02ec0150042075c29f80710ade18ac31280b101d241b420583a5074240cc19a894d001243d402e8fd1041e506c0cc40e98016007442b81892836438a038c0150042133403886250ac203a48ba906d074a4fdc00a8137054e02b2070d0e3049101c600a802103ae4394070906d099603b40388ab70e8e17c414e82210c2209a2076c015260e02b2074d1ad1e610386005801d0716218205fc9f1140a199c4e840b18e8e2544007409da8360ae40e8819d0336166a02ccf771f4900ee5d38ba50cb22d42010c021014e008403f906d002a016401d8401016100ee02c8015099a0cd402c803b0ac2005401081d900fe41b48378105041644b40a4809d16d62aa49df8abc813b064c02c803b0ac2005429f802103b201fc836906f020a082c0a280a1225a05242658371017e08641128221013a07cc7ee830d0b3502fe55493bf0a4900ee00a853f0042076403f906d20de02841b8803b00b2132c2b6834722ea0ea480283a1074a051489687150556165c0f982210be101c62c292e31fb90166010807f002a00ec0ec906f06e214fc8ef856b09a20d1c07081491e16506c7db912d066a01645598aa504da2ab202ccd7d09062af2010c015004200dc02c84cb264a01c478880ed0ac6158405f814901d205340a98d4301e601d40c2801d01ca41b410581611afa120c4fb40f3802a4c94265803701d201544a68077261a05ac9e040ed80e2005402c84cb175e005402c802100e2028c0768d4302a60524266877301e614fc1b887e509964c940f984310d1641b2079c3bb0f6903c602a8037004e06dc83640ed89964c9407440718042015400a803700b2132c992807116d608640bc88d7044a01dc9ed80e9022a350c04e80cf8f821eb41f58766813b0e0409a906c80e3008402a8015006e0164265932500e2158c2b080e9022a4c7404e8185019e00740a7906d01e6082c550409d86e200dc98e9325099603a42b0805502d601d48c0894d0afe4c3404e40cf8ac2158c00a84cb264a14fc12a818501ea007424d8461016313bc8ba409d90ca009a038c3710042005402c84cb264a14fc04e8145150201c4039814f0276064c067805f02c63a540cb92310e7e172c05840cf89964c942b380e91a864ef204ec0210146005402c84cb264a03b400a84cd07760dc402a853f0246048407881c500ea0b8c8c0894d019e0e9c04e8f01261a45d4202825f01dd03c600a917700aa00dc1b8853f00ee017c0b185e124620c140788d430bf9048e00a84cb264a0dc429f856701d2350c2e586208243020c07dcd430f7d033e02a803700ee25340b580cf1d7503d6246847502a903ce43080e50821) (ReplayFast.packedGroup 6 0x54c00b9281015a039c79a91b701623ec403a82292072507c80e40b19e5a46dc7bb80e9016227c2074c0151e5e159c2c140e7802a005c797805f02a6075c16a8f2d015a3f9c77d858280bf005400b8f2f00be02b401b8017002a175407384c10392003c0eb93ab16d618d40c58605003a0b8406ec0dd06f5039e8da801681bb1f64a0b40d1a512093a062c107257901de08380ee80cb2d1c5bb865d16f5017e7bb848d02110116240847b1ca1005e00b8b4503b2056400a80170982017c2b4939706922d140ec834105ba02b40e480450166027c167872b0ad22d6c5ae865716a2052c83580590a720194930405f802e2d140ec8159002e2d1400a81d905ba01dc02f80b30dc207dc0a98149018a38ac1608f7715e10316031812d070a27c45d286ff018a03a203bc017168a076416e801500ee02cc37081f7059e034471582c115cd034616781f700c604b41c28ae716b61bfc3cb80c58c3a1a0c8998cb0816735f404ec0631c1101de00b805f968a07642608341015a011619180550b3200dc0e48077276a03748fc8e82802f005c9bb8017008a133481983b50fea41742b44045808a005c04f804986920ff41fd91750ad1011600b801500921cac48f864b0b7a16d42dd837706f6005439593ed272e15a40b781810ca2192c2de8653058e4a0c114891f015a01540224059846203d2028c27f0bda2d6454d81fd15fd01260248ecd023e02b2024c01500b202b200bc017026a005c04e8049002a498c0a980ad027e05247708051099a40e42b48075069203140594051802a498c21f80e300c6039a00bc09d00920054028906f225a029c0ec93ed0ada04142b8854304ce1334265832f002e017a028c09d002a014432893970c9608842da860b0be200541bd80cb923e0b82028c72b015a02740288ecd023d027604e912d03b23ddc5634017802e4efc068409d813a02b481a8ee101d902ce21f81a3190611ec079409d802a02b402c8f77091a3e9202ccecd06823b6c3a3803700aa062c77585ef0bee0c5c2dc86c080a7194432582210b6a17c2028d1dd2065012604e930703ae15c426584cd002a01248d2811125724fb41a6905d23ba0cac39582d3015a02cc065404980b20b4c0eb9307013a02b40298ebb002a07dc01b857102d601440bc84cb175e1334169801524c615c40a482a304d216f480c81530091014e02c82d503ae4c1c04e80ad05a6014c2b88037099a0492024c0150a964ef40a38f77170e01242768d2d03da39d202cc1d7002a15c42658143044217c439591c9029601620a1c0150ca21cac0eb8571099617ba04ed30703ae15c42659231013a469408892b9069a41742a184390746066416a82d302864b1c83d826907020a8a0ccc2a50702015405640ed9eee1234076409d9eee123404e4147828e36520cbcf77091a2db20c8c33f26ad024e0828092811f13e404740b587f602d2012d3630049036611d80d8831b506400a4187880242020c1c4b90a6d05f61b0857a82e301ec3664169802a413a0b1c31b093905869ea805c82b341a4056400fa0d63a840e3800e828f4d146394135829241ba065c14d019504ce2db85bb0c6904c67b28388825b120423d8e64824b0cac3ee412182b6062a059c037038a05ac0598eba823f1d1c1958edb150a41f200ac01501ef185c6b540b18a7202c2073c0e7087d03d65ad89d104ee2c9a074ccab01fa391a073cd8901c61af49158c7281a32b3455a86591595032e01b911900ee090c7e740c387521702058c0eb1a85017e59581de80430d4c05c86a0802f1d1c5d78aa8802b005400b802106e21394a1886010b3a14fc79984c1264a017c0a381870a5641ac2ea91492816170202fc59d06e214fc272811e8043005c2ce853f002a13042b440178a7e0dc402f80170042188c3148015264a17041e583f90736006c840842d01d211948d68069827e3cc2010c017002a017c1cd801d0036008481a8559264a14fc908908704c20fbc1fc8487086a3dc48438037028a04e43658fef1d76030c0d0818a80bf0dc40108015002e4c9429f805f00d218a43118fe31cc6170400e8055006e05240a98437073e3cb418880750316159c0c24069802e017c034809f82921fda034c53f002e00541fe802107f645d402f85590ba64fcc05180a7206a05240a9813f087a0eb48ee8071087e02c4065806901ee190462f4069890627dc4788f4f18d9017e010805f002a027c00e8069006e03442b08565031a06241228f2a81a3005c02f8015013e46b406840e584461782070c567101d0346798842d029e223446383eb0f11030e40c843480bf027c00a8017004240d429f805f0ad246b41b8805510ca15fc18b8015235a218443283c30696052c778843a80bf0054265809f0bde017c2b1891e80bf005426585ef004243941b8805f00ea46042bf886480bf21942c2805e813f005401083710146005c29f93251fc63fdc1fe83fb22ea15a40728e6300d215641fe805507f645d42b7820b23be40d404f807101a2179c00893cb01864c3406380e108de1c52070c2a9084a0b3c07388f101c203dc37c8c5f190232ec08d8a3481c30e2437f868322660a0413b8c7b0bda2d7a068c5e9085210840dc827b0163120c07b84791975027e1fe83fb22ea082c8ef903507f617dc11283d3150a47743a38071059e09d2038cd7d1b02))) (q (q (ReplayFast.packedGroup 6 0x137a048c62b0bde01661358ba301620a4c1468285027e05344f88b13166e29044b082350b8e082201dc00f00b24bbc00a80ef097e00ec24690c52066454495c81110dc500ee03192ef0a6611ec00a88a7115600ec0798ba7243a18fc12692ef0692027c734930b25d5016600a847b01e218fc029806302160424007801500b204142464059a25a04043288653272e498c9f68227044215a4048811d039a029c02c8c0d14e22a6c3318a9c8213003c00a848d020a04043288653272e498c3258227044215a448f860b1d9e0474266814b012610ec03881cd00b20dcc1778b751c7d03c600a800f08f6042c078810900fe00f4896848d021e029c5d68153039e04043288653272e192c04982270ad216d4970821d1d9e0bbc02c8b751c85042600a800f08f6042c0788063021204043288653272e498c1108569123e047426680930296016403883731c81042e090800f021611ec00a80f10222042408086510ca64e5c93182210ad23be414f412188f6005424680f1974a014c07886551dc22e8a08fc4c90ad1047626682168213003c00a91dd1d9a4e6c2fb85ef175a450c1a082f5044a088c2dc800906660f4c24b831680a72e9c9318f2f00a5041e314842d0bde2e341f58bc0820b47749cd814b257104060a9872a81ff17b422e40f18076014e0298fa481df4e5c79792ee81274e5c325860b05c101161b9805b0c7e0d5423d86fd01de15d436881e709ae1d8c2258316801f01146d08045001e028463c8015008a36d48fb8e14808b35b40078015008a19449318f2f2366028c097876321fe0cb45bb8b790cc62d1a022c04508f618fc0078ba701e2028c04940f188f6016c1b9917103ce0e24077c37300b611ec1b0863f0e061bf42ba87410da2135c7f8831706721c32049c32d16f5011602280e8808f03f41ae4045801e02841aa847b002a36447b48c7e801f01147138045001e011c31f82c1002a024c6be82cf01de46cc07f8b5c81df2c0c9318ae681270054077400f808a341402280470126003c64b80ed83da0d8431f8f8921b647ac1dc86890d0206c40d686bb0e823a5c10094050af2026c166849109ba0474816400f801e378a049c0451c21011e0748045802a003c022809301da029c0238d8102020b3c0788cf917ce06cc1028f9321b1040672c8e051a6e313c01a90a881db024c6848015001e011404980ed014e03c686c86fd1d2e403461140ed9cb2381473e93a51a6d024e022800f08f60d5407680f1014e011c0498cff059e0e1438186bb19de08140d98be08127011c1aa847b03da024c1c287030d764f9c0538c1a8127453c8064047821e18bc0ed86a5246215c42a184390126011a078c0ed0c7e011400a80f101de18fc1aa847b070a1c0c3838cff233a341a078c63f06aa11ec0f680ef01e20e1437e8e97201a3aac00082b12442029c61640f183da0d541588e3b070e1bf40538e97201a30aa077c1db27da2b4a076c35508f60114007801501de029c0768d2119fa2fac01a81b3244a480c1d6849f051e0de468b40ed802a03b2077c045001e00540768d331a4200541aa924719f903b66b280a70b26300a022c0ed1936003c02280ed002a03bc6848357002a07b46f390db274e1a2435d93e704024efc332862f03ee2c02077ce0519924bec69b40ed808a003c00a847b06aa03b407880ef08f60d549d3840d03da018c082861305620e1438186fd0e823a5c36894051fe24034755906709222f3402684dd0e421a8c080810719523294191817c820f04440fb89ac820b11ec1aa93a7192503c600a800f01da31ac677835508f60e1437e8e970dfe1a0c0f6876081db0d5423d80ed01e211ec65080f580624a9a076cc911be633f401992a6808b003c00a804501da0d5c6f380f518c205b469740f599360bfc71640ed9c0a332473e82ff1a6d011623d835501da0114077d3a718b101160768045006a11ec9539221193103b60078cef001e0114076835508f60e1437e8e971d56000436d8c8481db0d5423d801501da03bc078d3a718cd03be01a801501de440c66140ef806a1b6a076cc91278e380a022c045002a003c8b783850dfe1a0c6ef90db192503a600a8da6816729c45e18a9e80e30054395891f015a19449cb864b044e08842b485bd0c163b3c0e6905106f60c749b98e830629005e11b80f0801f003c983801720de00540878f35029207648968f2f0162175482d84c11d9901b65d38a4108862e4202fd0c5084e0dec828405191ea28141f589de801f005c02f862f015a0054797800f00a201d403680652502054c0a4813f1f6248e446782290b06059c9e580b7074610da028c05f001e005c314862f015a00dc00a8f2f00a213049da852b06460dec038855f01660b3c07387731e5a048427b40e7816221741f0407186a215ac2a084f680a3017c00780170c5218bc31180ad006e005479780512502054c0a4813f0ee63cb491c83cd030617042e185830ace2a4c03880dd0906368a06ec9f1166e09cc589405180be003c00a80171e5e02c40a78015002e3cbc02f800f016210b4819846f0c5e07dc02882cf16b2250c1f58b4a8163042405886670cbe2f02058c10916ba196c5ac400f802e18bc0568b6b001e072479e400f815a00dc00b801501621304007818b0abe00740ad80dd207902c631485ee80bf017c0a6813f0292) (ReplayFast.packedGroup 6 0x1cc167848302d901ce2f68e3e8023066402880390096475c5d680730c2a186c6be81111ee2038c079814102a6040448f88db15620a7c941817f02e63fe48a1806f076a004405b8229017219442c58a931c5103ce21c8fa527e603ca071c61508de1984332865708722d649f98bc080e7066402880390096475c5d687f500e647bc8e784bb076a038c0a886270b81038e8f7849f092a35f4167923d03564dcc0a2814f029a10e478980b080e7386c0cc804b00a2475c01c8bad0146038c0858073090e042421682fd093e154c39686ef0d32336a084c109177d01ce0398ba482171fd46be82cf02da13ec319860701ba121c0a7842d021503765a88f2d029203720b6c1951749038e0cc80510072012c8eb8bad02da11bc01c91d7175a038c039d1d70212044401c91d7175a2b3c1488295016238a45bb807300ea180c26d811705de47ca071cbbf0cce038a0b6cd7d059e11bc3fa80e30c6618040f1858281c72efc5ad83ed029a25ca028c04b0332038c02886190c2a06740318e1d00aa0c74241816d01b32a1406c416d96da1234080836f08a60c4206cc0ff26e501460b6826b0332012c071815f00c2014406c91cf0bbe3ba431840d989060362028c0e300c605b41358199009606740af80610906036471091b50bda01440398b76833b0ca40784051890601840af826b00c6036471085ed159e0a1c14c92d7091a117c0a3819d075a014206ccba5091a05040a9814f14a22d6c4b982d1034641ac58d82070d3a03620d1cbbf0202114c1f28b9882db18dc7e940e38096057c0cc806101c609ac0b681a3065201cc03a8e25236a04244b88a9b159e08fc8b0829516b22c6410386c70ce6036423f8a4f02822e8a0d1c199009605b40788109236a2dda0b6c04b0332054430c8e2482a300e45bc831d065201d40848a9d177e41ac766818b176a12646d184fd177504262f68e2881e30724263846b0a6241ac9f7907c81c718dc6be861b059e038a025c0a7033203c4025810923de127c08390130ea2120c8ae8ca08213012c09380f0809703c40cc81070a0a05b4051831d009504161ac835518c103c6173807303320b9c194803902a20c740828bad0346044408481a71ac217b40784109975a0bf408491f302170f4408585ed12e22e2c1ef8b968217042c73b41a7865200e45d682ef1b4617b42528bb2834735f40f2861b123a2b3c56883ed07d62b1c2168ac2820b37f473985ed00ea04120cfc4a5202d06764ef89f1235e281a0a8c1991ab611fc0a883291b4606d42f6819c82a3054463a419d894a141c3949016820b06d40828ecd153503fe01c80fe82a3186401890db1f0a1a2434383391ee63af420c8151202d0666053819882b30d6424181588337120c1ab93a6833335a463691571ad906560a98b5a81c7038c94e8a0683070ec45c2417d85aa0b4c11640ff81fe17d20bcc0631b3905b60318de0823700e4834831d239e47bc02a84c9077a0e7c08d8343062105ae1ac92a482cf07b49b74123853e0a840eb821a808f1aec3a08e97008d00de01b8ebb0245059629a83dc82c74c4c806415b8086095a05ad1ff0a8a0dc41ff807f23321fd484f8ad7016905669d38d6281df473c8f7831d01dd050e33f8d02826b45746bb412f99ee1294698412da4de4cec28c412780c631ca092c1b5094a0592090c0631ad5012e809875119a2012c6b2411d894a476c75c411b80aa0e8c1cf8283004d042e73083c912ae2e5c1f58b80821316e42694077824e096c03b410783c2203a082c4a5225d03fe2908dba81e3078456740efa00201542f1894d0352039e02a8eef261a0b8c9b94091a20600049b0406d863613941b8934d0559019e77481a080bf0e7c02bc3d3044a08a40958053a13a015a025c2af035607b439b849f0a5a135c939873b0e861a0c34b8760808f14d40f683650e6e0abc75587550eb2026c8cd8577032a459c02582b3205900ee0fb8af0804b003c01d8047004a0054797806300a618fc0a5815314122d74246862f0c5210b481992eb043a2c7413c8d7a80a7018c007803b008e014c012835508f6005402f842d20664bac036405f891a011e23d801500763cbc5d3863f1152003c01284bf008e019c9b291510142017a033c06320d200540568d9d00b3058c9758373265d011e031847b174e18fc25f8615002a011c9b2915100ce39a2023c01508f62e9c31f80630c7a185402c8f35012232dc72080471cd102468b192ea80b301648db8ea116a2088c1108251151607f40fa8af080db37ec9d38cb680a7014c2b3814b23e1014e01e82fd085a1232012c053002a00ec79780250c7e053c4ba810709190096036805300c6005401d8f2f001e054c01280a3012218a421685ef2286473c2ad8e4106f60b3c0734091891a014a012c05302a6005401d8f2f001e1234314842d0bde40cc0e78025016501b6029803b0c5e1232029c01508f6014c31f86430c7a018c01d8f2f001e0b9404880f10c5203bc05185ef174602c407f813f00da2904780811b0c723542077d1b501de2e8c05884b71dca2e7454585011b7103c600a847b00763cbc03180530c7a18fc0488643026603bc03080a3236a2e8c058813f029a1dcc8fd8a4112c213c457880bb04820cdc5cf40efa36a2e8c058813f029a1dcc7728a4112c213c454580bb04822e7c27f8195205a)) (q (ReplayFast.packedGroup 6 0x31e017925d1add01f61be927100c6336403880d9005e0df493880dd009a0df4938807d0956031c06c8ce506e2038c2728cdf06aa0e0c37f87031ebe1aec383847719a2466466a80778c360b3c2a882010cd614cc03b40e386fa49c48ac8c5481b3031c03e837d24e2013467280d9090e0fe403f810f21e60d1421c83ad0a6618547c187350dd503661be9334818f0df4938815d19b901f603884c4809b01341be927100fa2f72026c04d00fa01c4600407d818e01c40178357220a0eb486c86ff1ebe0df49389301095a036407183f107fe01f2071c10f175610ea03ec2d900fa445a06cc02f06ae44149808ee6818f031c038837d24e247dc5ed8bc5009b07b49a5807b00c60d5c16c90d926c2445c94f8703000201343a09203220a1d5425484a122ca0e7480540c786ae0df4980927118aa00bc859408789ae1cf2038cbf1010e4564063812706fa0054087906f00c603646fd81b30a961444050807081b3043c8378063005e0d5ca109105093e0eb414790f31c12378470f81b306f1031e063808700c6028406c930119b10366043806306fa00546ce40c780c6021c8ac8cb106fa005406c8cb6810f0df400a80e301ee03c4043811308aa18bc3738f710e0201bc1c1408786fa005407b808700de03c407780e3021e41bc1c187030e021aec33e8de9204e03d2043c0f101c60df400a807f06de0fe417085410a2e043c24380c7010d03de05080f186fa0054077915918fd03be071802f06fa0d5ca109105093e0eb407880ef051e02b2077c0e301de4ddc07890d90e061aec9808cef01eb06cc079c205059e3352078c0a101df456463640e381c603646b740e381c60df400a8dae81c700bc1be801501c503a629d833b0af215dc2ff848f205d039e879933481c70c8488340dd99be0d54670911519c5036e1ac83571a6503661ab91e0818f0f2c84d405386e6016c3fa803f010240cc2e190c506ee414493e93cb044a08a40638052817b016c1b9937501020fe48288587062e0f2c5c7905d0c5248442d586e2813f0dcc38587630256050409c809f086d02de36f831b0012004c17b8fc700d9028e0168d64813f016c04083b5016e0f4c01382f1229900961be802519890276a0d8fbe81233a5c3688099088a01de0f3924c80eb0c6c97584bf265214c2038cd2b002a34a202ac31b1dbe12cc903807f055a01b427781a0808f018c70e400f9ada011c090819920d21d440cc800f0b4e01c49b980db00aa14248f74055863a015418a90af239d01c628e91ee80df0d540b54051814e31b2025c0631c1d011e01b800e807700440444039a4be3c0480240378b5a00542d540118d12011c340400f81ee004400780a7206a473c8f78039076a00dc1b79211171e07744074037801e03dc0089069007201d48e783b5092a40d405180a7006e188c98c4039801e03dc08d8010806f027c038400f81ee004400a800f014600dc01c80a7090e07dc01d879709062bc201dc3f9090e00ec02590d90dfe1a0c3728fff18b1012e8ab8c6680770dbc1fc8487007607b44118af10a2e0b842a0808707960cf482e81490c522b9c3328b008077120c89e86ff2516328201cc0a7006e004405180150072012c649803b18a9012e6b49157006d00ee0488c768073028c01d80391a4100ee63f91f51b2100e663393c71a6500de07b8011001e0dbc0518015006e00e4908848707f235f40fb82c1059e208c573851705c2150404383cb02920cf201cc0370022028c00a81f705820eec1d58aec806f03a4008c011033200e4028831d009600dc01d92e5175a4d1c6db403b8146029c08390130ea201bc6668c6503da120c03b8487007501de3a88ccd063a331c039c63f15d101be3a8815919f6066c69e40378096066402880a70022028c18e806f01e201d40398037268e332a039d3471a7100de008819900a20c7402580a700de03c403a8077006e01ca03bd3471cfd01d618e80d8806f029c2418359070a1bfc3848683063a01bc05191971b0a00dc0b38e36806f0c74078805506de0c441e78193006e05f411086490bee02c4395844d0c2a01dc20e8dc880e70664028831d032d01be051848300ea1d4464f806f00e633ea03ac31d00ea323c66581b5268e03fc53c4075814605642828cfa80e74e9c1ab8d3c80df03d46b140518022066401c804b014e01448eb8bad0146018c6948cb51cde120c2f68f9d268e2e8c97a807502a62a6c0fe8b5880a3029c02580110146018c6948cb525f637e2025cda50023029c03986150332014401c804b23ae2eb43fa8011063a12548f791cf013e12ec1da872b123e427c2e0860920a20dbc32881d3044e13c418a40118022018c039861b0c2a066402880390096475c5d6809d02223dc407180f30282054c080891f11b62ac414f928302fe05cc7108ff922862a4c03783b5017a02dc114822b254101ce008819900a2012c039812123de473c25d83b50c5a473c1da91d723de12540888039175a232c7b8809f01de1cac46d91c902fe0a7a039c19900a200e402591d7175a1fd4039831d092a47bc8e784bb076a3f4c319842d0c0e180405888cf0ee604fc84f8347250613c41b780e7062901ce008819900a200e402591d7175a1fd471180730c66181c24191d700722eb40398063070a1bfc7af8553093e450c2168d7b059e0372039c063177e) (ReplayFast.packedGroup 6 0x3584016917d1a15014e380867d0dfe1abc0de802d0239013603180191b31012e00380a1009601341ab879700fa001c00c8e16809b0154025c0a10096014c8cc8d77009a06f486c87030dfa1aec74b900d01e501366bb83570142001c029815f004a006403180a321b21cbc874929f0dfe06bc7af804c80a70df4012854b0032169c0e7936300a6436439786ff0e06127c7af86bb22a2153410291dd0cc62a6a029c01926c6073c01e80a106fa00942a585a700d600649b18d611f3e34ea025c0a100a6012a02ac0071c31014e050805301b60e0c37e8e971c62403468340538142014c02a810d06ae11f40b180e719a901560508053021a009423e8fab0dfe1c247af812d1c19014e00c802500a6037486c86ff0dfa3d7c74b900d025e422a029c37d003200942a585a726c6073c06c80250fde1fc423e8fab222e2a2c37f814b1ebe2644207854c808f073c3914019a2b2011c0638053003202dc0934019a2b2011c0318c73004a00648ac804700aa0414029813d070a1c0433e86ff1ebe1bf4063831b09ca0dc436f82ad00da11ac02083c520124f8c24f806f00e2024419c854e80e3457c62b406f98c2323433f8cbe80ab018c8ac804700a6031c3a78c7280a7011c97b9159008e018c6398047018e4b940238052809b15342e480bc808f011c026404b800e01c402193611c31011e09080a100320c6c7d38edf240e127c036804708f604d4012404780de00941c186ff0e023d7c33e908b1a6e409c702401980320df405680470032031c18d930909ae4dd40f3874f22b2009494f8c7e803301fc00c83f9008e0dbc1708533021e3dc430a8fa30049006600c80471f4e013200cc0a1008e006402a804b036600b48be8071800e3402025c0071bbd0066050804b000e038c00c81b300e10066003801881c7001c6908e550cfe37ca06ece0301ba34ca06ccde90cfe3432025c047004a152c01e831b05f2130c25982f700fe0dbc77483bd0a920e841704047a2b2018c02380d9009631749808cb68097012c023802502f20d5c0878f710c2a42ea06ec02d2151012e06c8047000e018c0258d1926023932025c0d9008e012c0bc806301ba348ca0a8df681bb018c681847d02c5012e03180250a960df42638aa3075a043471183830dfe1bf43848f5f1d2e012c8068d2324aa3442025c0251cd2146c7204047a2b2018c64a8047000e02ec0254047a2b2049c00380470096037407140e7804a0e1437f87091ebe04b2071c0d900c6050c6f040dd80c600942a5837d098e04348a88e23075a0e0c37f87091ebe009428d8e0881b302848ac8126818f001c8ac8c92817b12bc8b2404586ae01141bf401180223e62012c121004a2fc205dc07f03a900966ba837d002a00946698b7f03da35da051cd0b03da38d2012c0a10049015e928834e804b009402b8c7d1b664d7a035cbad2805017e8b88775016101660f09363039e296202bc05726ea020402680591f5a162498b4059804a013402d80570dbe4dd40f38059199601ac73f40599ef231f202bc02526ea079c026805725ca017c1ab805900fb06f4874405f999a3de47404059a32a332a02bc37d26ea00940f08053013a169c9b18a5880a700940f0837d009a0c6c2d48abe804b028402c804d004a0df400a803f25ca40cc266805300b60dcc9a9805700be0c5a02bceeb1d0a13c40c581890446179c0eb8218804b0164026805700fa0df400a83730102028c05d8321004902ee916935f1985028e1be801506e602041ab80bd004b009486283b720a2398c21384b70b5615a204fc23d02a900960e7936300b60dcc040809f26120c5c0128763206245c411e8436804b3c041be8015213a0f4c2dc83fb20a2028c17980bb08de111c2d585ef1526009205dc4350aae157c52c40a385fa4294013409f86e602041be801500b6423c051800d01761d8c8189171013e0f8c21e930507f608f42d5862903ba425486840bb802a161c87e8ed1034a16dc0b481f5248a077411082b70c5e044409140a380b60dcc040918305fa410c768903080fb01f41be8015014611f41c486ff0d0602ea03ec35718da0f1c6a9405780b20134975831b229a0e7c1be801506e6015a02cc0a1009a0df400a937503ce0164972807c817b0d5c9af8c9880fb01f463f8f791b7101f68ca8c6c80b30df49ba81e7002a013402c807d017a330c7638e02817b013403e937503ce3eac37f87030d061aec05e936303fd02f61be801525f200a405dc08918fd01f602c937503ce01f405d405986fa00540408059017902ee64c8ec71bc901f6905937503ce1c0c35d86ff0d063e648c98c8480ef4d7c7bc916f03ce4dd2038d18f1a0101360038d68803333cc9808df2800f2fc403e8071009a036406380dd024200641ac83830dfa3a5c73680bb0a22010c89887030e0e1aec37f8f5f037606bc0d991211f060eb401782eb260635dc6ba84a1000e46640718077015f38cc89d8dc680ef0dc427280af227601da071c42f23fd01de03b8dc2815f360403bc3e900ed001e0f5804300f600bc16c8de70d5a19bc89d83af02ae02bc00340dd80fa01c41ac83830dfa3a5c2888043226207f40f581bb035e44847c1802f05d6173c06e84a100320d641c186fd1d2e39b405d87030e0e0ebc1f483eb0cda1b542d940dd9ede31f206cc07d22423e0c1d6837d01ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac0148031171200cc6f29415082e036c5ab8c3a806307b41b28d570062436c3a5868101763a5c5ab8759186100d60378dee805300b401483b124b62f2c01a816517b62d5c89382e91eae3aaa014c0051911008e0008053000702ac001807f004650548328c24804707b41b293550e9630da001c02d0006001401a941507622f642f6804a800732241d88002800b50545e74003991235841818bca8003014c026836500f60004011802903da02ac6a98037008e0fcc23890db0e961a043438e9702e23af47558005211214cc60080030b460eb482c92ee808f02aca0a8c20806f07b41b2874b184500a60268053000202d4011c02d0052008c19280ab008e474400185a3001200dc1b38313062213a47768075044a072a01bc02d008e000c77485a30ae600dc8e5864b282a2f441e48b9a808f07b401b941517b614d45794037a82a2f5a011c029005a02aca0a857317ae2f641f9847103da18fc06c8bd10632008c04e83c5010d00a60168365191a0fcc23880ab1796403434886930de61c448e98c8b06ce0c64014803723a2002418892e70e1900de18c803709ae0272014c1cf26c629dc008c397008d0006029804d091202ac1b4800121c20044014941500620c941b281ed21b61a2434087411d2e3aac3ac8041017a0c4c26b85770a6a3002014c48906d243840558365005207b43a540298166305c01480930e6d00460088369091243840558c85282a026a06ec39910e62dc41a38f3b0c62177c17a409b86ca2f6c29a900f0e5a3a5c369817101361d541f890c0802312241b490e1015600b40088031282a036a000c0530156037400080b5816a50540559355184902d6055807f816a302a000c0ab039e1224000807f282a0da4055848917b207b40da80e317a20c641cc847f0bda2a343f58a5f236a3b8428b93410781038e7568bd880ff073c5e5936300fe0c6423f8a76800331aca0a80ab17b600045ec40dd809a00b406e941526aa312206ec0b51825036e01d8c4a802338040088c1281b30d948c483c925b903360078018818f0ebc1d980e8817b00ec61f40bb807630e2026c04d017602b402980bd018e50546a940c7a4ee2fd4245803b03da30041dc85a309c62fda05ec053015a02ec02680c7282a00ac19280bd201a122c2d190e10d224e141b386f31abe474c6ac40c7864a15cc5f78031091600ec60085a3097e000c8708341270a0ed41b38f2f17fa0f445ca8bf680a702b40298018817b00ec6b140bb815a02ec6b0941517fd02ee056804d016a4d545f740b580564d8c34640b38076305a056c0ab001d028e1b58014814300fc01183190aaa0f2c9b68fe0813b0d9c189934f00121552049c49f27f102061b383191fc200fc011855509760e7c1e9822b09e22e0a03fcd611d5a322a001c32525bd00060da800300021ad2001c1b503da000a03ec485010901bea0a8c3280a35054623402d809a0144054802c80a331dc026c05118da02a40268019201a07b4029869523321aec9f3806e80a75054029403d807a119203bd28d0eb101c629a81ed009e1d648c286910c761bcc8a08462800f001c160406f800e35f2035c0071ce1019e0038c4280c7001c6b6405f800e38a202dc0071cbd01660038e6080af001c6204055800e3042029c0071ab501360038cda8033001c5fc40038d6a07fc00180190d6d012e0da84a720ad01169a98066807b07e42314037991e315c0818bca805b001c6cf4025800e31d200cc6af0249001e1be800f17e2001c0318019005a00dc0128cab1c9606f49af91791ef23f941aa8d1903ce010493a8e48804b009402c802b008a001c02c803d006e006468f802b224500f601280590056011400380591f321a0c37f8037003200f48928e56807b012c012800700b200ac01b8019007a3fcc729404b800e016401b8019009601dc72d404ba32a016201ec03700320df49ba921b0b1a3eb201bc025007a00ac01b80459d864d7c09886651f2100de01b804c807b00dc0168126806f0df401680ad00d600f402a8045006e1fd402581e7037a07fc35d928680970dcc02d80810ec605040958139009625247318ad7086d011602a837300b6020401e81bd005a0064012854b06fa169c0498045007e2eb402f81e700a6080c35b86bb0d061c0c7cc92cb0705014e02d837300be0b2c04e80b2808b0df4012854b0032169c1b9805b037a073c02b81e71ef2009401692cb0706014c64680451921015e54f877522e229c432f8a8a80ab01ac1b9805b010200f40168019004a0df49ba805500ae3eb202ac37300b64dd404083f920a2161c18b83cb0a96169c02a87f5013a3eb4162860903ea4004111923280ab152c02a406b807a0df402c8f790262079c9ba8f7680b300b46364037805a0064012854b06fa00dc02c40558b4e016201ed1590079012e1e9823d019900f60168019193900b609080071ad2012c016803d05360d641c186fd016a3a5c6a0913b017635c201ec0a1005a00f4220801926c63e7c6b0403d8096009401e8cef00a602ec8928d08807b0064670402d9ade00f41ac8055005a359a01ec0a119ba028401680251f5611f437f87091ebe04b467f402d805a00f40508025021a01ac1ac91cd07060a246f2406b804a341c67780531f5500b60508019005a382c7178d0b06b2015623e80e6805b028400c810d26c6) (ReplayFast.packedGroup 6 0xbc001831901c635cc008c4890bda004443f8b6f07d23f1c5b240118bda252c43f81451f8e3762007c48906ea020c0948405221a13bc32692c70052003401d80c8800735d401780030022003c27c8019004a010c01191d91f321a1433e915f1bcd008e000805b06be3e647b6874b0d121a0406b80d503d607a47b986ef0d5a443c39281748033004400180191f321a0437791d31ad5006600380cc801f000c0078037004a003e0088003001e3e6406386810dde474c710400f805e000c008800f06c6006401180ab183e013c1e483010de21a0c86d8c0a804702ac60f83c9009e00fc23883f306d60d8c03d8ed700621bc437a86f70a661a0c38886970116111404c80c10c76079c04190490b360b8424c8407081219a401183910079006601780030022003c00c80ab184100660558029003100f65b48f171721006660f86451809003e00780191f32031c340926500b100a61b5848b015d0046001802f015a004401480b700da402424f803d00ce01ac7cc86891ee6405a01ec06d2012127c156837106364f8c23586df00820f1427280b7005202b41b1803d1f321d2c34081e70da2166c31d90b91eee128a01ec05700aa0fcc23890db00ee1a02008c0030022009401bc0c71b6100960568bfc802300bc05680030022009401b80c71ae500de01b8bef21b62ffc749819e804b00bc0088003004a3e643408e972276031c7178371091602bc6e3402581c602b46128479063202b41b885ed004a00f40e7805f267e0e5c546405f89160464546403d9842122c0694025a67a3082008c003015a0064063805e800700940178011064a0dac2d08399007a103430c80028053139403a40119936327401e80110112449c01480bd18d6067c74e915e817b2f445e58ed71eaa067a014c02f007a0224238840d004a0dac5e681bd0c3217b4014839507260112044c0ab0049004601e8471081a00bc012836b063202ac5e38619006e004406e4037863200fc7f08555093e0eb4399402980523f8433b8b7d099e00da01ec02f004a0dac01e85a1064a4cf464c403d98f200bc012803d193200bc012836b091602bc23c80bc807b02ac06d8319007a0224071d1dd1d9a1d32044ccc1268e0e5c044403d89160c6401e81cf26c611e453b403d86320dac01f8fe10976155401e847910e5036e1b58bd5091602bc5e480db0c8a2f4206dc48b17b20dac18c933d08f217b40698bcb039e12940da8a8d263a2a1a069c31906d600fc7f0802909761554457803c817b31cc15e8c68815f020c86580bd0a8a00f2044c4791fd100be0178d68808b2a2c76d8ba2805f01840698c6d008a02bc01780891e9e3db434083df0dde44fc6b540af815e036c244802f07f24d44945867b24f22e4a057c02f0dda02247a68685093e19f45c981ab038635ca022c0d318da0184057802f01123d3c7b683df0d021bbc89f8e97075a011424590cb1b2e44ec6a340af81a631b4057806081b74b0c7a740af9aea00bc37680891e9e3d343408685075a127c74b867d172606ac0e192c10916432c05740d381a62fc206ccbc701a702ac030c0cd00c20832063c02b1f3206f435f4035810600d41fb40c581a60eb41f48512817b020c1ff82e0817716441829152816b011c29f8051053215a2059c01506d6011c29f809b0bae075c872409187420242053c5dd09261352051c44f08b21c52050c4bd1e0a03942f9409d83ba439204dc6a106a6438a049c31f031d02468b1811f0779021e2e88397139e26a40fe898a81032bac0fe8a7e80ff2d241cb8b4a80fb37649c0807c80f312141fc8fc1232101165c48d6e80770c642aa804505f100d6203840922ea4332011d0011fc1001e0558bf080030004002c0a900c5000600380950002008c0af8005006a152c5f8803305b207b41b2807b201a1a6c34786950dca1d0417580c71efd00d604a8023000a07b400383650e9600cc01d8c26800b025401181ed000a001c1b28034800f0254053800680ef0d8c048407586320272039c349032101c620380c480df028ca184053871a0052028ceaf0029013613e801480973adc00a40478b3e005201ec3b715ad00c61ad8078805b028c8234023800a00b4056803118e1001e00280ab033100160008005000e47642b980230102011c193803d1b6201dc6cc4047815615cc8ec8081007a011c015803b1b6d011e01e8bf700ee313201ecead17ee00ac34d4023a3b215cc055803d081a008c0258c251d5a307a01ec0471ade47648199039099a0da424485730fea0fe42e1905d072a15a4311803d09ea1732023d1d90ae612241b485a507320c640558047009700ac34681bd1ae5011e61083f917ee3ab40388c50806f0d1c3184029a3ba3b345514007800a0d940078019000e1d2a002c001004a4764016840d0ae60014014808118e500a62b98c730047476405040058a8e31ea001cb7910f60d1c318913909860bd2000c053009a01ec000802300060014014803705b20ec492d80ab008e436c0b28f590d021a1c24f8ebd18460fcc2389089083214cc30a9229184d011e01b925b181500de0f68365015600d63a58c1c805300a401a80ab01da014201ac0ab006900a60f685731bfe37bc019803b1c02168c03b8df7063e01ca002c02d005202ac0028031a4b62f32014cc8924b602ac5e540238002014c02684890046)) (q (ReplayFast.packedGroup 6 0xdac00c801f009a054c237814b003a01442b485310c2a438c0d5938d03ae009401480fd04723a7c6bd402987764b345b14025881a1ea417083f11d7e00a200ec8db002a14fc023836b098212f4258801d004a159c8718f0904424b22012c8db01963f74110903f0246350a00ec01d0b1a143c2e8401f8032236c0018015002202ac29f80470126001420683bb012a007c012801506d6011c29f8023028a178438a911b211a009e05a8114804b02540018005002200640a5801f802a14fc0238093081a0eec1b5801f27aa1f942de80b907a2020c3d887d50762223200fc015015614fc023809307760dac1c980230bc2446c2b490e3022e08a41109386803b01cc79982e121c61f143e086630f49006600180150a7e011c1b5809500ba000c023806500060054023839301610046002840d000600541b580470a7e0634008801900a215a400e90e3044e088479984f30266075c0e680ab0662023c2f5401d8006011c00a853f000a10340c68011003215a4028836b012a014ca1b93890266075c7a380ab0662023c8248d98803300541b580470a7e02cc3508353003a02e2008c003031a001420683bb002a011c29f80ab003200442b490e30452088406f801f016a3cd4013401f800614fc023801506d60064008856921c63ccc27582290156088406f941b04ca045c300861500a2236c0c68005081a0554237839316e600ac5ff82df0086075c3158d610b8201c412b87d4802300640018015008e02ac0c68005081a0eec29f836b0022439430a860121c6045c13285dd04520884799941b01be13ac05385c1026e00d400f904b0049007e24f840d02aa11bc1c989dd0faa203c00f83b105da0b8437483f12191004600c8003002a02ac0c68005081a0eec1b5853f012a05dc01780110062045404182e10172101c0164031812a000c002840d0032005402380ab02ee0634017801107760dac29f81d7242a193c11482211e66037c27584d50b72009a017c01506d6011c29f93d50fca485405c81d7003900460c6802f03ba159c023853f002a0dac99284cb02de060400e82e101720044162804d207e11bc6a18086805f159c46d81d7053e48542f2821b0442193a016c2290442037c013c14b2039006600c8005081a00b479a8003004e0144023853f002a0daca1b8053015606341dd809503ba07cc114822128360f4c06f8f2b22921c541c98310805b00640018053004e014481d8615008e14fc00a836b0b2213aca1b80ab031a0014206809503ae02d43158625039e3d140f982290442170406f80710c0611bc1c98b731ac200ac3ea815b17fd00ae20683bb019e157401540278032000c023853f002a0dac2c8943700a602ac0c68005081a02542b380a7006a00b408a805d004d00b600c8003000a00541b580470a7e0254312802f02c200b2017c003008e14fc00a836b003216440538567015604dc3129175286e014c0c68005081a0eec04a829703e608a4110941b01be00960c2804b074a0092016c0470a7e00541b58591014e159c0558035286e014c0c68026805710340148b67005600cc5fa402987764b344ec4027881a0eec7a281f30452088406f815508de0e4c4ee87d507622e2c8aa93c90b5e05ea00cc003012a063400c402582961c5200cc047002a14fc1b58018804708ac944924a800b00146b7401d8106045407d401185c20044305801980ba1caa008c2e10072178418480c3004d0016001801506d6011c29f8095267a001c00280110032188c0ee80510a1a00740374019808e0272008c53f002a011c003836b01564cf419880110c5200541b580470a7e077402880a709aa17842df86b080230054023853f000e0272002c0030a7e0054023836b267a122c04a8005028a004418f84c10ad2188c219842b005a012c00580190e2a0f5c114822b0c9e07cc02940118006011c00a836b000a0514055933d091614fc198818d0022188c21984490e290076799864e8023000c0c68015000a05242458861008e005429f836b00210016001801506d614fc023933d09160254002862302c2008c260802d0016007400c8f3080470254001801506d614fc02380050c460584055933d0916003a002c48b253215a4002843c803341ac294400f808e14fc00a836b031a003c798801180920b82007c0470a7e00541b58331031a4c947988fe2800f122c982862f02224a642b4800587f6489a001c005005e000c0308489001e3b0400380110032008c0158025006239bc6ed8e7f06be03e41fa930f0d021a1401486868063009400c80230056010c01780610006122476080070022003c0de8f8f0cf61a0c7ea8dd3261e399a014c6ef0cfa3af423f8feb083500960118019005e018400184891d82001c0088db7008606f47c786792526366a011c02f00c2000c2448ec1000e31f2008c02f000601842448ec1000e36dc017800300c2122476080070632038c00885ed16de11fc6d64019805e000c03080ab09123b046008007805e000c030800f000e008c01280190046031c012c0610006001c01780ab001e008c61080c10c3211fc04586890d0e3dcc75e9003201d008e64e802f00060dd40308489000e03640de85ed1932186423f80dd1e2e011200ccf990d0e3af46d593a31b8d001e001806109120dd41fc801918da001c7cc80c70d02025c6cc401980c2) (ReplayFast.packedGroup 5 0x14fc00a804706d60014245848920a215a4977802102a60c642b480910aaa002418883a5212a182c39540058006005405480048037144c00d889107da1df200dc0c507ce1e3200cc26500b9005e8e5886f0f1a1ddc3318790802340ec46d8052801f027c38a4007912a4f4a002c003002a0dac023853f012a00142449383000e063428a851f0ad203947504007800600540028489008e4e0c1df836b0a7e003c00881450292001c1dd8115016a143403780a31e620b82003c015008e04e40a28489270614fc1a280071fde005c2b484330a261e241f4888c802f130410a81dd002d00460018005001e00542448b57008e4e0c1b5853f00221f9409f814d00320eec38a801b09ce446c028856905220b5c79a8fba8037000c00a84890e2a0f145ab8047077e0dac29f806f0b2a028c0f382e1019e3d2c0a3401980fa3fba008c0950006001400780150912011c05583bf06d614fc00c856900220eec00d8d430c5602c4798801d25121384218401b8006001400a8047091202fa00cc015008e02ac244938306d614fc286806f0b2a3ccc00883bb003a4a240f94011802a1224023853f1e620d12007c003000a0efc0078019004e000c02380150a7e00642b48051001e0eec0028489270602ac1988011077e006c0a682910146350c067906c8037000c00783bb000a14fc00a804709124e0c05583310022192404a83bf0036007494480d1017e1f5423f83b103e6020403f401d82aa3b2c38a401b80060064028800f000a005402380ab09120efc6d580bf1a86075c2f681cf267e2a6a00cc00f07760014001853f002a011c244938301560cc40088019028a05240518f3120d9006600783bb000a000c29f8015008e12249c180ab06620044323809506d600640a680a30e2a41b41e583050a26165479c847f0fd245d499f4019801e0eec0028003002a011c24483bf003202fc3ea847f030500660078005000614fc00a804709124e0c055833100220eec324836b1e620b8405193e1011a4a24127933f14f9003e00280030a7e00540238489270602ac19880110c8e0d14003801b001e01442b481dd0c524c9400c8433030e170200cc0030a7e00540238345091201f40348fee801f000c00a8047000a12249c1800f028a04e47f782152106159c00b400f8006005429f8005068a004c0238489270602ac198808500fa18a47f7894909aa04fc007401189120dac2c880bb060a0eec38a813b0e35001600180470a7e025400880050032007433a8568803b005429f804701260dac0504019802a0dac023853f00a601bca1b850b0ad24d2475040058006005400880ab0a7e011c0498005081a))) (q (q (ReplayFast.packedGroup 4 0x2440268015214e014429f931705160dac82883bf063243840239033001e04cc6a193890146053405f400f802a02ac0e783bf008e0a4400792892296115c53e81f3267e4d8c2e88bff018217ea006c0030a7e011c00a836b000e001400990e1009a0c6400b809b001a00440288145071e006a00bc5bb0c024e22008c003002600340a28015000a013418c836b008e14fc828801d002d0036001801506d6011c00980070a7e025400680191e6100360018007002a0dac02380050026013418c90e10a7e026c028801101564144039852f003a024417e87150046003409d84f301d64a8a00ec003002a0dac002801321c2013418c80470a7e4144003809b00a218bc213903303b9005e29780910e29004e00380050006011c004800b003e038417c4009802a1224245836b008e14fc8288347003a0024009809105e9004e00a836b008e14fc25f80208013011c039853f002a0dac275800901221d32004c4c9207e425473c83a527f5001e0028003008e14fc00a836b21ca15a497784cd00120134055831905de05dc350835300260d2c00d87e9086a0514003933e802741443058fc30c9d00260028003008e005429f8569096e132426692ef09161224004800b003e4f5c0a9814f002e002c009836b00760c4200fc003003b0e4c00a40098006) (ReplayFast.packedGroup 2 0x2540038013009a438418c8017001a003c00580e100a20bf41c7800b008e00541b5804d21c2038417e80510a7e0c6400b8011203e0a4479840118696193400a804d06320dac023921123e60ed403c8011240a4f941ea81bf235500461a5806908c9003e1df853f262e429c01380150a7e4c5c1b59051008e)) (q (ReplayFast.packedGroup 1 0x334c00180011aed000e00180150152000c003801506d6001400490e10319002600a80470a7e4e6c8e892ef00160022003c005000600541b580470a7e) (ReplayFast.packedGroup 0 0x63014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25728 : (runProg 6 (evenMask 217) (s25728,get4 s25728 0) p25728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have good : Claims4 f s25728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4324 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5184,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2313 101),(R (R Z6761 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z7554,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4580 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1527,Z5387,Z1527,Z1527⟩,⟨(R u64 Z2449 64),Z6924,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3372,Z7849,Z3372,Z3372⟩⟩,⟨⟨(R Z695 u16 16),Z4925,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1787 u36 36),(R Z5582 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,(R (R Z7097 u21 21) u85 85),Z2662,Z2662⟩,Z3691⟩,⟨⟨Z928,Z5068,Z928,Z928⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5792 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2839,(R (R Z7243 u10 10) u74 74),Z2839,Z2839⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1379 91),Z5240,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,(R (R Z6812 u21 21) u85 85),Z2356,Z2356⟩,⟨Z3183,(R (R Z7601 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4648,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1550,(R Z5431 u22 22),Z1550,Z1550⟩,⟨Z2547,(R (R Z6969 u21 21) u85 85),Z2547,Z2547⟩,Z3451⟩,⟨⟨(R Z749 u16 16),Z4967,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1851,Z5654,Z1851,Z1851⟩,⟨Z2688,Z7135,Z2688,Z2688⟩,Z3786⟩,⟨⟨(R u91 Z977 91),(R Z5099 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),Z5844,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2891,(R (R Z7267 u10 10) u74 74),Z2891,Z2891⟩,Z4140⟩⟩,⟨⟨⟨Z88,(R Z4476 u36 36),Z88,Z88⟩,⟨(R u27 Z1404 27),(R Z5294 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z6857,Z2389,Z2389⟩,⟨(R u64 Z3220 64),Z7703,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4700,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1592 91),(R Z5474 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2580,Z7023,Z2580,Z2580⟩,Z3564⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5000,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1896 101),(R Z5703 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3824⟩,⟨⟨Z1018,Z5127,Z1018,Z1018⟩,⟨(R Z2168 u74 74),(R Z5870 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7311,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,Z4178⟩⟩,⟨⟨⟨Z141,Z4542,Z141,Z141⟩,⟨(R (R Z1494 u85 85) u89 89),Z5337,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2427,Z6896,Z2427,Z2427⟩,⟨(R u64 Z3276 64),Z7772,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z621,Z4905,Z621,Z621⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5526,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,(R (R Z7049 u10 10) u74 74),Z2621,Z2621⟩,Z3620⟩,⟨⟨Z898,(R Z5038 u56 56),Z898,Z898⟩,⟨(R u37 Z1972 37),(R Z5755 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2790,(R (R Z7211 u10 10) u74 74),Z2790,Z2790⟩,Z3890⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5162,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u44 Z2229 44),(R (R Z6735 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2979 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4254 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4342 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1329 u25 25),(R Z5189 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2322 101),Z6775,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),(R (R Z7579 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4594,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1537,Z5398,Z1537,Z1537⟩,⟨(R u80 Z2470 80),Z6949,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3378⟩,⟨⟨(R u80 Z701 80),Z4934,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1801,(R Z5594 u56 56),Z1801,Z1801⟩,⟨Z2674,(R (R Z7102 u21 21) u85 85),Z2674,Z2674⟩,Z3743⟩,⟨⟨Z932,Z5075,Z932,Z932⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5810,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2847,(R (R Z7248 u10 10) u74 74),Z2847,Z2847⟩,(R Z4106 u56 56)⟩⟩,⟨⟨⟨Z35,Z4414,Z35,Z35⟩,⟨(R u91 Z1388 91),Z5245,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,(R (R Z6816 u21 21) u85 85),Z2362,Z2362⟩,⟨Z3201,(R (R Z7608 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4658 u56 56),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1558 27),(R Z5441 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,Z6988,Z2558,Z2558⟩,Z3463⟩,⟨⟨(R u80 Z754 80),Z4983,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1860,(R Z5665 u36 36),Z1860,Z1860⟩,⟨Z2693,Z7142,Z2693,Z2693⟩,Z3794⟩,⟨⟨Z985,Z5108,Z985,Z985⟩,⟨(R u121 Z2109 121),Z5850,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z7278 u10 10) u74 74),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4502,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1424 91),Z5300,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z6870,Z2406,Z2406⟩,⟨Z3257,Z7736,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z554 91),(R Z4712 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1603,(R Z5491 u22 22),Z1603,Z1603⟩,⟨Z2584,Z7029,Z2584,Z2584⟩,Z3570⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5014 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1901 101),Z5718,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),(R (R Z7180 u10 10) u74 74),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3835⟩,⟨⟨Z1031,Z5137,Z1031,Z1031⟩,⟨(R u44 Z2175 44),Z6715,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2951 57),(R (R Z7329 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4186⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4550,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5356,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2432,(R (R Z6901 u10 10) u74 74),Z2432,Z2432⟩,⟨(R u64 (R Z3286 u56 56) 64),Z7785,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨Z663,Z4910,Z663,Z663⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5547 u36 36) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2630,Z7057,Z2630,Z2630⟩,Z3637⟩,⟨⟨Z911,Z5044,Z911,Z911⟩,⟨(R u101 Z1986 101),(R Z5761 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z4052⟩,⟨⟨(R u24 Z1154 24),(R Z5168 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 Z2236 44),Z6744,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2998,(R (R Z7499 u21 21) u85 85),Z2998,Z2998⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4356 u22 22) u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1348,Z5196,Z1348,Z1348⟩,⟨Z2341,Z6798,Z2341,Z2341⟩,⟨(R u121 Z3150 121),(R (R Z7589 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4610,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1541,Z5402,Z1541,Z1541⟩,⟨(R u57 Z2499 57),Z6957,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3385⟩,⟨⟨(R u80 Z713 80),(R Z4942 u36 36),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1813,Z5601,Z1813,Z1813⟩,⟨Z2678,Z7119,Z2678,Z2678⟩,Z3754⟩,⟨⟨Z936,(R Z5084 u56 56),Z936,Z936⟩,⟨Z2054,(R Z5819 u56 56),Z2054,Z2054⟩,⟨Z2853,(R (R Z7255 u10 10) u74 74),Z2853,Z2853⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4432 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1395 27),Z5253,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,Z6839,Z2371,Z2371⟩,⟨(R Z3205 u128 128),(R (R Z7621 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4664,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1570 27),(R Z5452 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,Z7003,Z2568,Z2568⟩,Z3495⟩,⟨⟨(R u80 Z759 80),Z4989,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1868 u108 108),Z5680,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2699,Z7159,Z2699,Z2699⟩,Z3813⟩,⟨⟨(R u24 Z1000 24),Z5113,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 Z2128 44),Z5854,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2923 57),(R (R Z7283 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4516 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1429 91),(R Z5308 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2412,Z6878,Z2412,Z2412⟩,⟨(R (R Z3262 u123 123) u128 128),Z7754,(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨Z560,(R Z4720 u56 56),Z560,Z560⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R Z5504 u22 22) u56 56),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨Z2588,(R (R Z7039 u10 10) u74 74),Z2588,Z2588⟩,Z3577⟩,⟨⟨(R u80 Z822 80),Z5026,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1958,(R Z5734 u56 56),Z1958,Z1958⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7186 u10 10) u74 74),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3861⟩,⟨⟨(R Z1040 u88 88),(R Z5144 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6722,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2955 57),Z7358,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4560 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1504,(R Z5369 u56 56),Z1504,Z1504⟩,⟨(R u44 Z2436 44),(R (R Z6907 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3326,Z7803,Z3326,Z3326⟩⟩,⟨⟨Z669,Z4915,Z669,Z669⟩,⟨Z1753,(R Z5568 u56 56),Z1753,Z1753⟩,⟨(R Z2642 u123 123),Z7084,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3644⟩,⟨⟨Z918,(R Z5051 u56 56),Z918,Z918⟩,⟨(R u101 Z1996 101),(R Z5772 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2805 u102 102),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z4070⟩,⟨⟨Z1194,(R Z5174 u56 56),Z1194,Z1194⟩,⟨Z2276,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z2276,Z2276⟩,⟨(R (R Z3100 u123 123) u128 128),Z7526,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩,(R Z4299 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5227,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2350 u38 38),Z6804,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u64 Z3172 64),(R (R Z7595 u21 21) u85 85),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4620,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1546,Z5409,Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3403⟩,⟨⟨Z735,(R Z4957 u22 22),Z735,Z735⟩,⟨Z1845,(R Z5647 u56 56),Z1845,Z1845⟩,⟨Z2684,Z7128,Z2684,Z2684⟩,Z3776⟩,⟨⟨(R u91 Z964 91),(R Z5089 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2058 u102 102),(R Z5833 u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2857,(R (R Z7261 u10 10) u74 74),Z2857,Z2857⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1399 27),Z5285,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),Z6845,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3210 u128 128),Z7688,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z512,Z4672,Z512,Z512⟩,⟨(R u91 Z1585 91),(R Z5462 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z7010,Z2574,Z2574⟩,Z3548⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4995,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1885 37),Z5690,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),Z7167,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3818⟩,⟨⟨Z1005,Z5120,Z1005,Z1005⟩,⟨(R Z2164 u108 108),(R Z5863 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7288 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1470 u25 25),(R (R Z5323 u22 22) u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2420,(R (R Z6888 u21 21) u85 85),Z2420,Z2420⟩,⟨(R u64 Z3268 64),Z7761,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4728,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5508 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R (R Z7044 u10 10) u74 74),Z2600,Z2600⟩,Z3591⟩,⟨⟨(R u65 Z859 65),Z5033,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1962 37),(R Z5747 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2783,(R (R Z7206 u10 10) u74 74),Z2783,Z2783⟩,Z3875⟩,⟨⟨Z1140,(R Z5148 u36 36),Z1140,Z1140⟩,⟨(R Z2222 u123 123),Z6727,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2975 121),Z7383,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4242⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4572 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1512,(R (R Z5378 u36 36) u56 56),Z1512,Z1512⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z6912 u10 10) u74 74),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩,⟨⟨Z680,Z4919,Z680,Z680⟩,⟨(R Z1761 u102 102),Z5572,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2647,Z7090,Z2647,Z2647⟩,Z3661⟩,⟨⟨Z924,Z5059,Z924,Z924⟩,⟨(R u101 Z2000 101),(R (R Z5784 u36 36) u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),(R (R Z7238 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z4080⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z5178,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),(R (R Z6756 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,Z7536,Z3105,Z3105⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4326 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5185,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u101 Z2316 101),(R (R Z6762 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z7555,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4584 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1528,Z5390,Z1528,Z1528⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6927,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3373⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4930,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1788 u36 36),(R Z5583 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7098 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3694⟩,⟨⟨Z929,Z5070,Z929,Z929⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5793,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2840,(R (R Z7244 u10 10) u74 74),Z2840,Z2840⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4406 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1380 91),Z5241,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,(R (R Z6813 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3192,(R (R Z7602 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4652,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1551,(R Z5432 u22 22),Z1551,Z1551⟩,⟨Z2553,Z6982,Z2553,Z2553⟩,Z3452⟩,⟨⟨(R u80 Z751 80),Z4977,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1854,Z5655,Z1854,Z1854⟩,⟨Z2690,Z7139,Z2690,Z2690⟩,Z3787⟩,⟨⟨(R u91 Z979 91),(R Z5100 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),(R Z5847 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2897,(R (R Z7268 u10 10) u74 74),Z2897,Z2897⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4486,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1421 91),Z5295,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z6858,Z2401,Z2401⟩,⟨(R u64 Z3221 64),Z7728,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u91 Z541 91),Z4702,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1596 91),(R (R Z5477 u22 22) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2581,Z7025,Z2581,Z2581⟩,Z3566⟩,⟨⟨(R u80 Z813 80),(R Z5008 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u101 Z1897 101),Z5705,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3825⟩,⟨⟨Z1019,Z5131,Z1019,Z1019⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z5871 u56 56),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2946,(R (R Z7321 u21 21) u85 85),Z2946,Z2946⟩,Z4180⟩⟩,⟨⟨⟨Z155,Z4544,Z155,Z155⟩,⟨(R (R Z1495 u85 85) u89 89),Z5345,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2429,Z6897,Z2429,Z2429⟩,⟨(R u64 Z3277 64),Z7774,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z651,(R Z4906 u22 22),Z651,Z651⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5527,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,(R (R Z7050 u10 10) u74 74),Z2623,Z2623⟩,Z3632⟩,⟨⟨(R Z904 u22 22),Z5039,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1973 37),(R (R Z5757 u36 36) u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2792,(R (R Z7212 u10 10) u74 74),Z2792,Z2792⟩,Z3891⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5165,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2230 44),Z6737,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2980 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4344 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5190,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2325,(R (R Z6793 u21 21) u85 85),Z2325,Z2325⟩,⟨(R u121 Z3143 121),(R (R Z7584 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4596,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1538,(R Z5399 u56 56),Z1538,Z1538⟩,⟨(R u80 Z2476 80),Z6950,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3380⟩,⟨⟨Z706,Z4935,Z706,Z706⟩,⟨Z1808,Z5595,Z1808,Z1808⟩,⟨Z2675,(R (R Z7103 u21 21) u85 85),Z2675,Z2675⟩,Z3746⟩,⟨⟨Z933,Z5081,Z933,Z933⟩,⟨(R u72 Z2044 72),(R Z5811 u56 56),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2849,(R (R Z7249 u10 10) u74 74),Z2849,Z2849⟩,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4416,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1390 91),Z5249,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,Z6829,Z2365,Z2365⟩,⟨Z3202,(R (R Z7610 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4659 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1559 27),(R Z5443 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2560,Z6992,Z2560,Z2560⟩,Z3465⟩,⟨⟨(R u80 Z755 80),Z4985,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1865 u108 108),(R (R Z5668 u36 36) u56 56),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2695,Z7143,Z2695,Z2695⟩,Z3799⟩,⟨⟨Z989,Z5110,Z989,Z989⟩,⟨Z2112,Z5851,Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z7279 u10 10) u74 74),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4504,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1425 91),Z5304,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,Z6871,Z2407,Z2407⟩,⟨(R (R Z3258 u123 123) u128 128),Z7737,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4714 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,(R Z5492 u22 22),Z1606,Z1606⟩,⟨Z2585,Z7031,Z2585,Z2585⟩,Z3572⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5018 u36 36),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1902 101),(R Z5721 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,(R (R Z7182 u10 10) u74 74),Z2753,Z2753⟩,Z3839⟩,⟨⟨(R Z1036 u88 88),Z5139,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2207,Z6717,Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7347,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4552,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨Z2433,(R (R Z6903 u10 10) u74 74),Z2433,Z2433⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7787,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨Z665,Z4912,Z665,Z665⟩,⟨(R (R Z1735 u36 36) u38 38),Z5552,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2632,Z7058,Z2632,Z2632⟩,Z3639⟩,⟨⟨Z913,Z5045,Z913,Z913⟩,⟨(R u101 Z1987 101),(R Z5765 u36 36),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2802 u102 102),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z4054⟩,⟨⟨(R u24 Z1156 24),Z5169,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u44 Z2239 44),Z6746,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3052,Z7513,Z3052,Z3052⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4358 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1351,Z5201,Z1351,Z1351⟩,⟨Z2342,Z6800,Z2342,Z2342⟩,⟨Z3155,(R (R Z7591 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R Z298 u102 102),Z4612,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1542,(R Z5404 u56 56),Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩,⟨⟨Z717,Z4945,Z717,Z717⟩,⟨Z1814,(R Z5634 u56 56),Z1814,Z1814⟩,⟨Z2679,Z7122,Z2679,Z2679⟩,Z3756⟩,⟨⟨(R u27 Z941 27),Z5085,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u72 Z2055 72),Z5820,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2854,(R (R Z7257 u10 10) u74 74),Z2854,Z2854⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4444,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1396 27),Z5255,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2374,Z6842,Z2374,Z2374⟩,⟨(R Z3206 u128 128),(R (R Z7623 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4666,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1572 27),(R (R Z5454 u22 22) u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2570,Z7005,Z2570,Z2570⟩,Z3512⟩,⟨⟨(R u80 Z760 80),Z4991,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1869 u108 108),Z5687,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2700,Z7161,Z2700,Z2700⟩,Z3814⟩,⟨⟨(R u24 Z1001 24),Z5115,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z2131 44),(R Z5857 u56 56),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7284 u10 10) u74 74),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4520,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1430 91),Z5310,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,Z6879,Z2414,Z2414⟩,⟨(R Z3263 u123 123),Z7755,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z565,Z4722,Z565,Z565⟩,⟨(R u80 Z1635 80),(R (R Z5505 u22 22) u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2589,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z2589,Z2589⟩,Z3578⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5027,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 Z1959 37),Z5735,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3866⟩,⟨⟨(R Z1041 u88 88),Z5145,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6723,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2956 57),Z7367,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4226⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4562 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1506,(R Z5373 u36 36),Z1506,Z1506⟩,⟨Z2437,(R (R Z6908 u10 10) u74 74),Z2437,Z2437⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨Z670,Z4916,Z670,Z670⟩,⟨Z1754,Z5569,Z1754,Z1754⟩,⟨(R Z2644 u123 123),Z7085,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3645⟩,⟨⟨Z920,(R Z5052 u56 56),Z920,Z920⟩,⟨(R u101 Z1997 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),Z2806,Z2806⟩,Z4074⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z5175,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R (R Z6753 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),Z7529,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,(R Z4300 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5228,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2351 u38 38),(R (R Z6807 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u64 Z3173 64),(R (R Z7597 u21 21) u85 85),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z324 u8 8),Z4624,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1547,(R Z5412 u56 56),Z1547,Z1547⟩,⟨(R u121 Z2532 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3432⟩,⟨⟨Z739,(R Z4959 u22 22),Z739,Z739⟩,⟨Z1847,(R Z5648 u56 56),Z1847,Z1847⟩,⟨Z2685,Z7131,Z2685,Z2685⟩,Z3780⟩,⟨⟨(R u91 Z967 91),(R Z5090 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u57 Z2067 57),(R Z5834 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R (R Z7262 u10 10) u74 74),Z2858,Z2858⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1400 27),Z5290,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),Z6850,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3211,Z7691,Z3211,Z3211⟩⟩,⟨⟨(R u27 Z518 27),(R Z4680 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1586 91),(R Z5463 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2577,Z7011,Z2577,Z2577⟩,Z3550⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4996,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5691,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2712 37),Z7168,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3820⟩,⟨⟨(R u24 Z1006 24),Z5122,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z5864 u56 56),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1476,Z5327,Z1476,Z1476⟩,⟨Z2421,Z6891,Z2421,Z2421⟩,⟨(R u64 Z3270 64),Z7764,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4730,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5516,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2616 u59 59),(R (R Z7045 u10 10) u74 74),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3593⟩,⟨⟨(R u65 Z866 65),Z5034,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1969 37),(R Z5748 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,(R (R Z7207 u10 10) u74 74),Z2784,Z2784⟩,Z3879⟩,⟨⟨Z1141,(R Z5150 u36 36),Z1141,Z1141⟩,⟨(R u44 Z2224 44),Z6728,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2976 121),Z7392,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4574 u36 36) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1513,(R Z5380 u36 36),Z1513,Z1513⟩,⟨(R u64 Z2443 64),(R (R Z6913 u10 10) u74 74),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3352,Z7833,Z3352,Z3352⟩⟩,⟨⟨Z681,Z4921,Z681,Z681⟩,⟨Z1762,Z5578,Z1762,Z1762⟩,⟨Z2649,Z7092,Z2649,Z2649⟩,Z3663⟩,⟨⟨Z925,Z5060,Z925,Z925⟩,⟨Z2009,(R (R Z5785 u36 36) u56 56),Z2009,Z2009⟩,⟨(R Z2831 u56 56),(R (R Z7239 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩,(R Z4084 u36 36)⟩,⟨⟨(R Z1199 u88 88),(R Z5179 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2307 101),(R (R Z6758 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z7537,(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R Z4314 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4328 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5187 u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2317 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),Z7559,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z247,(R Z4588 u36 36),Z247,Z247⟩,⟨Z1530,Z5394,Z1530,Z1530⟩,⟨Z2463,(R (R Z6946 u21 21) u85 85),Z2463,Z2463⟩,Z3375⟩,⟨⟨(R u80 Z699 80),Z4931,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7099 u21 21) u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3696⟩,⟨⟨Z930,Z5071,Z930,Z930⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5798 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2841,(R (R Z7245 u10 10) u74 74),Z2841,Z2841⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4408 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1381 91),Z5242,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,(R (R Z6814 u21 21) u85 85),Z2359,Z2359⟩,⟨Z3193,(R (R Z7606 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4656,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1552,(R (R Z5433 u22 22) u36 36),Z1552,Z1552⟩,⟨Z2554,Z6983,Z2554,Z2554⟩,Z3456⟩,⟨⟨(R u80 Z752 80),Z4979,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1856,Z5656,Z1856,Z1856⟩,⟨Z2691,Z7140,Z2691,Z2691⟩,Z3789⟩,⟨⟨(R u91 Z980 91),Z5102,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),(R Z5848 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z7269 u10 10) u74 74),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4488,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1422 91),Z5296,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,Z6859,Z2403,Z2403⟩,⟨(R Z3237 u59 59),Z7733,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u91 Z548 91),Z4704,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1597 91),(R Z5478 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,Z7027,Z2582,Z2582⟩,Z3568⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5010,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1898 101),(R Z5708 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R (R Z7178 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3830⟩,⟨⟨Z1029,Z5135,Z1029,Z1029⟩,⟨Z2170,Z6713,Z2170,Z2170⟩,⟨(R u57 Z2949 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4182⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4546,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1496 u89 89),Z5347,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2430,Z6898,Z2430,Z2430⟩,⟨(R u64 Z3280 64),Z7782,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z654,Z4907,Z654,Z654⟩,⟨Z1712,Z5529,Z1712,Z1712⟩,⟨Z2626,(R (R Z7051 u10 10) u74 74),Z2626,Z2626⟩,Z3633⟩,⟨⟨(R Z906 u22 22),Z5040,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1974 37),(R Z5758 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2794,(R (R Z7213 u10 10) u74 74),Z2794,Z2794⟩,Z3892⟩,⟨⟨(R Z1147 u88 88),Z5166,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2233 44),Z6738,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4348 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5191,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2329,Z6795,Z2329,Z2329⟩,⟨(R u121 Z3144 121),(R (R Z7586 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4606 u56 56),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1539,Z5400,Z1539,Z1539⟩,⟨(R (R Z2482 u108 108) u128 128),Z6954,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3382⟩,⟨⟨(R u80 Z711 80),Z4939,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1811,Z5599,Z1811,Z1811⟩,⟨Z2676,(R (R Z7105 u21 21) u85 85),Z2676,Z2676⟩,Z3749⟩,⟨⟨Z934,Z5082,Z934,Z934⟩,⟨(R u72 Z2046 72),(R Z5813 u56 56),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2850,(R (R Z7251 u10 10) u74 74),Z2850,Z2850⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4424,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5251,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2367,Z6833,Z2367,Z2367⟩,⟨Z3203,(R (R Z7618 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4660 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1564 27),(R (R Z5444 u22 22) u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,Z6997,Z2563,Z2563⟩,Z3483⟩,⟨⟨(R u80 Z757 80),Z4986,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1866 u108 108),(R Z5669 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2696,Z7146,Z2696,Z2696⟩,Z3810⟩,⟨⟨(R u24 Z990 24),(R Z5111 u56 56),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2117,Z5852,Z2117,Z2117⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R Z7280 u10 10) u74 74),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4508,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1427 91),Z5305,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,Z6874,Z2409,Z2409⟩,⟨(R (R Z3259 u123 123) u128 128),Z7739,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4716 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u64 (R u24 Z1615 24) 64),(R Z5493 u22 22),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨Z2586,Z7034,Z2586,Z2586⟩,Z3574⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5021,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1903 101),Z5723,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,(R (R Z7184 u10 10) u74 74),Z2758,Z2758⟩,Z3841⟩,⟨⟨(R Z1037 u88 88),Z5140,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2209,(R (R Z6718 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u57 Z2953 57),Z7349,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4556 u36 36),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1501,Z5360,Z1501,Z1501⟩,⟨Z2434,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z2434,Z2434⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7789,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨Z666,Z4913,Z666,Z666⟩,⟨(R Z1737 u38 38),(R Z5555 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,Z7062,Z2639,Z2639⟩,Z3641⟩,⟨⟨Z914,Z5048,Z914,Z914⟩,⟨(R u101 Z1988 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2803 u102 102),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z4056⟩,⟨⟨(R u24 Z1158 24),Z5172,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2242 44),(R (R Z6748 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7522,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4360 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5205,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2345,Z6801,Z2345,Z2345⟩,⟨Z3158,(R (R Z7592 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z300,Z4614,Z300,Z300⟩,⟨Z1544,Z5406,Z1544,Z1544⟩,⟨(R u121 Z2523 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3388⟩,⟨⟨(R Z722 u74 74),Z4947,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨Z2681,Z7124,Z2681,Z2681⟩,Z3763⟩,⟨⟨(R u27 Z945 27),Z5086,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u72 Z2056 72),Z5822,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2855,(R (R Z7259 u10 10) u74 74),Z2855,Z2855⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4456 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1397 27),Z5265,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2376 u102 102),Z6843,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3207 u128 128),(R (R Z7628 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1580 91),(R Z5457 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2571,Z7006,Z2571,Z2571⟩,Z3545⟩,⟨⟨Z764,(R Z4992 u36 36),Z764,Z764⟩,⟨(R Z1870 u108 108),Z5688,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u37 Z2703 37),Z7163,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3816⟩,⟨⟨(R u24 Z1002 24),Z5116,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2148,(R Z5858 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2931 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1446,(R (R Z5317 u22 22) u36 36),Z1446,Z1446⟩,⟨Z2415,(R (R Z6884 u10 10) u74 74),Z2415,Z2415⟩,⟨(R u64 Z3265 64),Z7757,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u44 Z574 44),Z4724,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u80 Z1644 80),(R Z5506 u22 22),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2591,(R (R Z7042 u10 10) u74 74),Z2591,Z2591⟩,Z3579⟩,⟨⟨(R u80 Z826 80),Z5029,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 Z1960 37),Z5736,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2780,(R (R Z7204 u10 10) u74 74),Z2780,Z2780⟩,Z3868⟩,⟨⟨Z1138,Z5146,Z1138,Z1138⟩,⟨(R (R Z2220 u108 108) u123 123),Z6725,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2973 121),Z7371,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4564 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1507,(R Z5374 u36 36),Z1507,Z1507⟩,⟨(R u64 Z2438 64),(R (R Z6909 u10 10) u74 74),(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩,⟨⟨Z671,(R Z4917 u56 56),Z671,Z671⟩,⟨(R Z1759 u102 102),Z5570,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2645 u123 123),Z7086,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3647⟩,⟨⟨Z921,(R Z5053 u56 56),Z921,Z921⟩,⟨(R u101 Z1998 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2827 u56 56),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z4076⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5176,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),(R (R Z6754 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7531,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4384 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5235,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2353 u38 38),(R (R Z6808 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u64 Z3174 64),(R (R Z7599 u21 21) u85 85),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4636 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1548,(R Z5413 u56 56),Z1548,Z1548⟩,⟨Z2537,(R (R Z6967 u21 21) u85 85),Z2537,Z2537⟩,Z3433⟩,⟨⟨Z742,(R (R Z4962 u22 22) u56 56),Z742,Z742⟩,⟨Z1848,(R Z5649 u56 56),Z1848,Z1848⟩,⟨Z2686,Z7132,Z2686,Z2686⟩,Z3783⟩,⟨⟨(R u91 Z971 91),(R Z5091 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2070 57),(R Z5839 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2886,(R (R Z7263 u10 10) u74 74),Z2886,Z2886⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4468,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1401 27),Z5292,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),Z6851,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u64 Z3214 64),Z7693,(R u64 Z3214 64),(R u64 Z3214 64)⟩⟩,⟨⟨(R u27 Z522 27),Z4688,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1590 91),(R (R Z5466 u22 22) u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2578,Z7012,Z2578,Z2578⟩,Z3551⟩,⟨⟨(R u80 Z809 80),Z4997,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1894 101),Z5695,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z7170,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3822⟩,⟨⟨(R u24 Z1008 24),Z5124,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5866,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4538 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1477,Z5328,Z1477,Z1477⟩,⟨Z2424,Z6892,Z2424,Z2424⟩,⟨(R u64 Z3271 64),Z7770,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u80 Z608 80),Z4732,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5523,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2618 u59 59),(R (R Z7047 u10 10) u74 74),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3595⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5036,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1970 37),(R Z5749 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2786,(R (R Z7209 u10 10) u74 74),Z2786,Z2786⟩,Z3881⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z5153 u36 36) u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z6731 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2977 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4576 u36 36) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1516,Z5382,Z1516,Z1516⟩,⟨(R u44 Z2446 44),(R (R Z6914 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3353,Z7835,Z3353,Z3353⟩⟩,⟨⟨Z691,Z4923,Z691,Z691⟩,⟨(R Z1763 u102 102),Z5579,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,Z7093,Z2651,Z2651⟩,Z3689⟩,⟨⟨Z926,Z5065,Z926,Z926⟩,⟨Z2011,(R Z5786 u36 36),Z2011,Z2011⟩,⟨Z2834,(R (R Z7240 u10 10) u74 74),Z2834,Z2834⟩,Z4086⟩,⟨⟨(R u24 Z1206 24),Z5180,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2310 101),(R (R Z6759 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),Z7540,(R u57 Z3112 57),(R u57 Z3112 57)⟩,(R Z4316 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4336 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1328 u10 10) u25 25),(R Z5188 u56 56),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u101 Z2320 101),Z6771,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),(R (R Z7578 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4592,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1535,Z5397,Z1535,Z1535⟩,⟨(R u80 Z2465 80),Z6948,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3376⟩,⟨⟨(R u80 Z700 80),Z4932,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1800,Z5591,Z1800,Z1800⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7101 u21 21) u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3727⟩,⟨⟨Z931,Z5074,Z931,Z931⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5799,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2845,(R (R Z7246 u10 10) u74 74),Z2845,Z2845⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4412,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1387 91),Z5244,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,(R (R Z6815 u21 21) u85 85),Z2361,Z2361⟩,⟨Z3194,(R (R Z7607 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4657 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1554 27),(R Z5436 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2557,Z6986,Z2557,Z2557⟩,Z3460⟩,⟨⟨(R u80 Z753 80),Z4980,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1857,(R Z5659 u56 56),Z1857,Z1857⟩,⟨Z2692,Z7141,Z2692,Z2692⟩,Z3792⟩,⟨⟨(R u91 Z982 91),Z5107,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),(R Z5849 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2908 u88 88),(R (R Z7270 u10 10) u74 74),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4500 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1423 91),Z5297,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,Z6869,Z2404,Z2404⟩,⟨Z3251,Z7735,Z3251,Z3251⟩⟩,⟨⟨(R u91 Z550 91),(R Z4710 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1598 91),(R (R Z5490 u22 22) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2583,Z7028,Z2583,Z2583⟩,Z3569⟩,⟨⟨(R u80 Z815 80),(R Z5013 u36 36),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1899 101),(R (R Z5713 u36 36) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R (R Z7179 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3833⟩,⟨⟨Z1030,Z5136,Z1030,Z1030⟩,⟨(R u44 Z2172 44),(R (R Z6714 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2950 57),(R (R Z7328 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4184⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4548,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5349,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2431,Z6899,Z2431,Z2431⟩,⟨(R u64 Z3283 64),Z7784,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z660,Z4908,Z660,Z660⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5538 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2627,(R (R Z7055 u21 21) u85 85),Z2627,Z2627⟩,Z3635⟩,⟨⟨Z910,Z5042,Z910,Z910⟩,⟨(R u101 Z1985 101),(R Z5759 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2797,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z2797,Z2797⟩,Z4050⟩,⟨⟨Z1148,Z5167,Z1148,Z1148⟩,⟨(R u44 Z2235 44),Z6743,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2982 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4354 u22 22) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1344,Z5192,Z1344,Z1344⟩,⟨Z2339,Z6796,Z2339,Z2339⟩,⟨(R u121 Z3149 121),(R (R Z7588 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4608 u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1540,Z5401,Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z6956,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨(R u80 Z712 80),Z4940,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1812,Z5600,Z1812,Z1812⟩,⟨Z2677,Z7118,Z2677,Z2677⟩,Z3750⟩,⟨⟨Z935,Z5083,Z935,Z935⟩,⟨(R u72 Z2047 72),Z5814,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2852,(R (R Z7253 u10 10) u74 74),Z2852,Z2852⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4428,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,Z5252,Z1394,Z1394⟩,⟨Z2368,Z6835,Z2368,Z2368⟩,⟨Z3204,(R (R Z7619 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4662,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u27 Z1565 27),(R Z5447 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2565,Z7001,Z2565,Z2565⟩,Z3489⟩,⟨⟨(R u80 Z758 80),Z4988,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1867,Z5675,Z1867,Z1867⟩,⟨Z2697,Z7158,Z2697,Z2697⟩,Z3811⟩,⟨⟨(R u24 Z995 24),Z5112,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z2119 44),(R Z5853 u56 56),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2915 57),(R (R Z7281 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4512,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1428 91),(R Z5307 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,Z6876,Z2411,Z2411⟩,⟨(R (R Z3260 u123 123) u128 128),Z7744,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4718 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R (R Z5503 u22 22) u56 56),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2587,(R (R Z7037 u10 10) u74 74),Z2587,Z2587⟩,Z3575⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5022,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5730,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7185 u10 10) u74 74),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3854⟩,⟨⟨(R Z1038 u88 88),Z5141,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2214,Z6721,Z2214,Z2214⟩,⟨(R u57 Z2954 57),Z7351,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4558 u36 36),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1503,Z5366,Z1503,Z1503⟩,⟨Z2435,(R (R Z6906 u10 10) u74 74),Z2435,Z2435⟩,⟨Z3319,Z7791,Z3319,Z3319⟩⟩,⟨⟨Z668,Z4914,Z668,Z668⟩,⟨Z1752,Z5567,Z1752,Z1752⟩,⟨(R Z2641 u123 123),(R (R Z7082 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3642⟩,⟨⟨Z916,Z5049,Z916,Z916⟩,⟨(R u101 Z1995 101),(R Z5771 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2804 u102 102),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,(R Z4064 u22 22)⟩,⟨⟨Z1193,Z5173,Z1193,Z1193⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6750 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),Z7525,(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,(R Z4297 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4368 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1355 u89 89),Z5206,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2348,Z6803,Z2348,Z2348⟩,⟨(R u64 Z3160 64),(R (R Z7593 u21 21) u85 85),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R Z322 u8 8),Z4616,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1545,(R Z5408 u56 56),Z1545,Z1545⟩,⟨(R u121 Z2525 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3390⟩,⟨⟨Z724,Z4949,Z724,Z724⟩,⟨Z1817,Z5644,Z1817,Z1817⟩,⟨Z2682,Z7126,Z2682,Z2682⟩,Z3775⟩,⟨⟨(R u27 Z954 27),Z5087,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u72 Z2057 72),(R Z5832 u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2856,(R (R Z7260 u10 10) u74 74),Z2856,Z2856⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z1398 27),Z5278,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2377 u102 102),Z6844,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3208 u128 128),(R (R Z7630 u21 21) u85 85),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4670,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1584 91),(R Z5461 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z7007,Z2573,Z2573⟩,Z3546⟩,⟨⟨Z770,Z4994,Z770,Z770⟩,⟨(R u37 Z1880 37),(R Z5689 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2706 37),Z7165,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3817⟩,⟨⟨Z1003,Z5119,Z1003,Z1003⟩,⟨Z2160,Z5860,Z2160,Z2160⟩,⟨(R u121 Z2932 121),(R (R Z7287 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4526,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5320 u22 22),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2418,Z6887,Z2418,Z2418⟩,⟨(R u64 Z3267 64),Z7759,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u44 Z585 44),Z4726,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5507 u22 22),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2594,(R (R Z7043 u10 10) u74 74),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z5032 u56 56),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u37 Z1961 37),Z5737,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2781,(R (R Z7205 u10 10) u74 74),Z2781,Z2781⟩,Z3873⟩,⟨⟨Z1139,Z5147,Z1139,Z1139⟩,⟨(R (R Z2221 u108 108) u123 123),Z6726,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2974 121),Z7372,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z191,(R Z4568 u36 36),Z191,Z191⟩,⟨Z1510,(R Z5375 u36 36),Z1510,Z1510⟩,⟨(R u44 Z2440 44),(R (R Z6911 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3341,Z7808,Z3341,Z3341⟩⟩,⟨⟨Z679,Z4918,Z679,Z679⟩,⟨(R Z1760 u102 102),Z5571,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2646 u123 123),Z7089,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3651⟩,⟨⟨Z922,Z5054,Z922,Z922⟩,⟨(R u101 Z1999 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z4078⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z5177,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R Z6755 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7533,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4396,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5239,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2355 u38 38),(R (R Z6809 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,(R (R Z7600 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z352,Z4644,Z352,Z352⟩,⟨Z1549,(R Z5414 u56 56),Z1549,Z1549⟩,⟨Z2541,(R (R Z6968 u21 21) u85 85),Z2541,Z2541⟩,Z3437⟩,⟨⟨(R Z747 u16 16),(R Z4963 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,Z5650,Z1850,Z1850⟩,⟨Z2687,Z7133,Z2687,Z2687⟩,Z3784⟩,⟨⟨(R u91 Z973 91),(R Z5093 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2093 121),(R Z5843 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2888,(R (R Z7266 u10 10) u74 74),Z2888,Z2888⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1402 27),Z5293,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,Z6853,Z2382,Z2382⟩,⟨(R u64 Z3219 64),Z7701,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4696 u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1591 91),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2579,Z7022,Z2579,Z2579⟩,Z3563⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4999,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1895 101),Z5699,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),(R (R Z7174 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3823⟩,⟨⟨Z1013,Z5125,Z1013,Z1013⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z5869 u56 56),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2942 121),Z7310,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4540 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1489,Z5333,Z1489,Z1489⟩,⟨Z2425,Z6893,Z2425,Z2425⟩,⟨(R u64 Z3274 64),Z7771,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4904,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5525,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2619 u59 59),(R (R Z7048 u10 10) u74 74),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3613⟩,⟨⟨Z883,Z5037,Z883,Z883⟩,⟨(R u37 Z1971 37),Z5750,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2788,(R (R Z7210 u10 10) u74 74),Z2788,Z2788⟩,Z3884⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z5161 u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),Z6734,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2978 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4578 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1519,Z5383,Z1519,Z1519⟩,⟨(R u64 (R u44 Z2447 44) 64),(R (R Z6915 u10 10) u74 74),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3359,Z7837,Z3359,Z3359⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4924,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1765,(R Z5581 u56 56),Z1765,Z1765⟩,⟨Z2656,(R (R Z7096 u21 21) u85 85),Z2656,Z2656⟩,Z3690⟩,⟨⟨Z927,Z5066,Z927,Z927⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5789,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2837,(R (R Z7242 u10 10) u74 74),Z2837,Z2837⟩,Z4088⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5181,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2311 101),(R (R Z6760 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3117 57),Z7552,(R u57 Z3117 57),(R u57 Z3117 57)⟩,(R Z4320 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25728 ok25728)
