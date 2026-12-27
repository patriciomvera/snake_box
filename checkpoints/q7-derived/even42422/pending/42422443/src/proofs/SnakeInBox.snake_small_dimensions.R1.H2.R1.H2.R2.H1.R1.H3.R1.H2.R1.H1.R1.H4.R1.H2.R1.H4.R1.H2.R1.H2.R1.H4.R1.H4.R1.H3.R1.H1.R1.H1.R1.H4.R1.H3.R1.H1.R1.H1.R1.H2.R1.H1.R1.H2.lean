import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139132686376) (lf 57349) (lf 57349)) (node (lf 35737416605737) (lf 1080980472223924296) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087635) (lf 90169348833292) (lf 6376087635) (lf 6376087635)) (lf 16980599005)) (node (node (lf 918828892453707908) (lf 1135017070347386952) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1414197357364863026) (lf 1071933684510515212) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6913040483) (lf 1062926486464200716) (lf 6913040483) (lf 6913040483)) (lf 3522845)) (node (node (lf 1302559) (lf 139654084034686) (lf 1302559) (lf 1302559)) (node (lf 1859779) (lf 11006509107) (lf 1859779) (lf 1859779)) (node (lf 7449960547) (lf 15973253230) (lf 7449960547) (lf 7449960547)) (lf 3359063)) (node (node (lf 1333096278779019272) (lf 9150395794262824747036) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 184724396580936) (lf 693629111150690312) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056371) (lf 999907979934023750) (lf 2056371) (lf 2056371)) (lf 13087408139))) (node (node (node (lf 1597603) (lf 1135014320024813612) (lf 1597603) (lf 1597603)) (node (lf 434227) (lf 98415417606152) (lf 434227) (lf 434227)) (node (lf 68725718605909) (lf 122055186694156) (lf 68725718605909) (lf 68725718605909)) (lf 1148555360443547838)) (node (node (lf 2080579607) (lf 1026943873429831776) (lf 2080579607) (lf 2080579607)) (node (lf 16980074653) (lf 12013142030) (lf 16980074653) (lf 16980074653)) (node (lf 130307497681061) (lf 990876586591076366) (lf 130307497681061) (lf 130307497681061)) (lf 3211569)) (node (node (lf 15101075615) (lf 7895918115857467949080) (lf 15101075615) (lf 15101075615)) (node (lf 12027664485213765386246) (lf 16577233024) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1639378441399517284) (lf 130855172161606) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457381)) (node (node (lf 128654538801314) (lf 6862999530218191224862) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832804051) (lf 120955406614536) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 130852890607726) (lf 16712114389) (lf 16712114389)) (lf 126456924602470))) (node (node (node (lf 2617368583) (lf 1116999922052169780) (lf 2617368583) (lf 2617368583)) (node (lf 974905) (lf 135798813491208) (lf 974905) (lf 974905)) (node (lf 1826911) (lf 1062939681409040396) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 153935386189832) (lf 136355549569144) (lf 153935386189832) (lf 153935386189832)) (node (lf 1135012671294636188) (lf 13154803780) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16040911075) (lf 1071964470836232206) (lf 16040911075) (lf 16040911075)) (lf 3440955)) (node (node (lf 1008911880117485712) (lf 8486340027006813945880) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 110514274869385) (lf 1112510067527876678) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 15972958318) (lf 1957999) (lf 1957999)) (lf 3211631)) (node (node (lf 1941677) (lf 1144046258022760488) (lf 1941677) (lf 1941677)) (node (lf 14430036119) (lf 990882087102545928) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 8781641078763290329156) (lf 2039929) (lf 2039929)) (lf 1116999920173121560))) (node (node (node (lf 7379454313395251101828) (lf 1026927930309902400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543157) (lf 1112485874379390988) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 882782501369053196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326221)) (node (node (lf 981886983952629915) (lf 954857688666898476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 16577822828) (lf 17114325167) (lf 17114325167)) (node (lf 16711983305) (lf 11007115290) (lf 16711983305) (lf 16711983305)) (lf 3539273)) (node (node (lf 8412526040113556504708) (lf 8486213928416270598172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925327) (lf 122054381592670) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 999883785980477466) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3473785)) (node (node (lf 61026184060943) (lf 8265096207105371308084) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711852185) (lf 8781541966586139164680) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 1071977664975962192) (lf 16980599019) (lf 16980599019)) (lf 1135014318951071772)))) (node (node (node (node (lf 155655) (lf 1026927928699289640) (lf 155655) (lf 155655)) (node (lf 97318524493969) (lf 9371954905720602493000) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255135771) (lf 990868890009583628) (lf 8255135771) (lf 8255135771)) (lf 1139548161054703836)) (node (node (lf 1215997190170861578) (lf 1026937276360065108) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 2056379) (lf 76974404296716) (lf 2056379) (lf 2056379)) (node (lf 15504023779) (lf 11811553294) (lf 15504023779) (lf 15504023779)) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 6641530511643681980440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 120957285662771) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726115) (lf 11811815472) (lf 15906726115) (lf 15906726115)) (lf 3490135)) (node (node (lf 11342766217) (lf 8486466129995403804700) (lf 11342766217) (lf 11342766217)) (node (lf 184724396580936) (lf 891787497707782152) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389599349) (lf 122056797306960) (lf 8389599349) (lf 8389599349)) (lf 107212988088350))) (node (node (node (lf 4630585349) (lf 954870335063883822) (lf 4630585349) (lf 4630585349)) (node (lf 1482931) (lf 16577003528) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 738675010679554060) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841377)) (node (node (lf 10671562903) (lf 1117015865977405536) (lf 10671562903) (lf 10671562903)) (node (lf 12953428125) (lf 135805524606990) (lf 12953428125) (lf 12953428125)) (node (lf 16443547845) (lf 11006509070) (lf 16443547845) (lf 16443547845)) (lf 3391797)) (node (node (lf 12953297041) (lf 9297870665461944008728) (lf 12953297041) (lf 12953297041)) (node (lf 7896134315035445444742) (lf 990888681219186736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 15838576720) (lf 139104396091627) (lf 139104396091627)) (lf 3424615)) (node (node (lf 1417261) (lf 7379535385880762466334) (lf 1417261) (lf 1417261)) (node (lf 16443416773) (lf 9127854088) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 8191345257408394657840) (lf 16980549813) (lf 16980549813)) (lf 136352529252472))) (node (node (node (lf 13355786375) (lf 900827140340645946) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123072213014) (lf 1112518859460280328) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 7305703363693911605260) (lf 69825498701855) (lf 69825498701855)) (lf 3326211)) (node (node (lf 1253513) (lf 139654084452478) (lf 1253513) (lf 1253513)) (node (lf 4362592287) (lf 13288529990) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 1062958370958917646) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 1351843) (lf 1080969473886257176) (lf 1351843) (lf 1351843)) (node (lf 1646789) (lf 108860242059334) (lf 1646789) (lf 1646789)) (node (lf 1648378493627318318) (lf 990882088310505498) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3482023)) (node (node (lf 130304007577765) (lf 1144046258291195948) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711868629) (lf 90169081331720) (lf 16711868629) (lf 16711868629)) (node (lf 2040053) (lf 1071964472044535876) (lf 2040053) (lf 2040053)) (lf 878294296783290396))) (node (node (node (lf 106507) (lf 1116999922857476160) (lf 106507) (lf 106507)) (node (lf 4362543145) (lf 891811141905858572) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918370892693662) (lf 8707754992490189996044) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260687)) (node (node (lf 51129237069837) (lf 131953878761530) (lf 51129237069837) (lf 51129237069837)) (node (lf 70922862534705) (lf 1466496) (lf 70922862534705) (lf 70922862534705)) (node (lf 16174882985) (lf 10335420442) (lf 16174882985) (lf 16174882985)) (lf 3260747)) (node (node (lf 3154452519) (lf 8486258964412544385052) (lf 3154452519) (lf 3154452519)) (node (lf 1053962173398220994) (lf 5682227753418909384712) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507124990128) (lf 96768029753392) (lf 132507124990128) (lf 132507124990128)) (lf 3219847)) (node (node (lf 11879702695) (lf 9298185932829023305780) (lf 11879702695) (lf 11879702695)) (node (lf 16711753881) (lf 1062924286098538504) (lf 16711753881) (lf 16711753881)) (node (lf 17114816731) (lf 1062970466929311836) (lf 17114816731) (lf 17114816731)) (lf 878307491057238046)))) (node (node (node (node (lf 1204357) (lf 1116999921246863400) (lf 1204357) (lf 1204357)) (node (lf 132503030833297) (lf 1144046261780856928) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853147) (lf 76974403993612) (lf 14832853147) (lf 14832853147)) (lf 69827243663455)) (node (node (lf 11879456905) (lf 1135023667417153620) (lf 11879456905) (lf 11879456905)) (node (lf 12953542837) (lf 417806) (lf 12953542837) (lf 12953542837)) (node (lf 64328745918533) (lf 14764703758) (lf 64328745918533) (lf 64328745918533)) (lf 3408169)) (node (node (lf 14966579351) (lf 8264843990133075312664) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 122056797511774) (lf 117111747289221) (lf 117111747289221)) (node (lf 16846282987) (lf 13153992772) (lf 16846282987) (lf 16846282987)) (lf 3162463)) (node (node (lf 12416524453) (lf 9150620974244193681436) (lf 12416524453) (lf 12416524453)) (node (lf 14698586323) (lf 1071931485486956552) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 1062970469345230940) (lf 8389566565) (lf 8389566565)) (lf 107214061830190))) (node (node (node (lf 13221568645) (lf 1116999921649516590) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 98417297653768) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 8117261023746805940236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 131956697751652) (lf 14429708439) (lf 14429708439)) (node (lf 16980025517) (lf 12013748250) (lf 16980025517) (lf 16980025517)) (node (lf 134706081079461) (lf 130852890460174) (lf 134706081079461) (lf 134706081079461)) (lf 3359031)) (node (node (lf 15100747921) (lf 7379508360984463310872) (lf 15100747921) (lf 15100747921)) (node (lf 1646665) (lf 1112497972765573188) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 129757136912476) (lf 132507057627309) (lf 132507057627309)) (lf 3359083)) (node (node (lf 11879686309) (lf 1080973872335487006) (lf 11879686309) (lf 11879686309)) (node (lf 52232641470535) (lf 693629114774667272) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 8707755023276515573828) (lf 991351) (lf 991351)) (lf 878288798956634136))) (node (node (node (lf 1122313) (lf 131954483085370) (lf 1122313) (lf 1122313)) (node (lf 1564851) (lf 98415686041612) (lf 1564851) (lf 1564851)) (node (lf 12913288357932669026390) (lf 8781442889593360089100) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3178761)) (node (node (lf 50029725442067) (lf 131951597060120) (lf 50029725442067) (lf 50029725442067)) (node (lf 8523341883) (lf 2023504) (lf 8523341883) (lf 8523341883)) (node (lf 16711999717) (lf 8590589966) (lf 16711999717) (lf 16711999717)) (lf 3178821)) (node (node (lf 125906229436579) (lf 9298122867041077215256) (lf 125906229436579) (lf 125906229436579)) (node (lf 876635) (lf 130853897093200) (lf 876635) (lf 876635)) (node (lf 140203907735783) (lf 90170289291290) (lf 140203907735783) (lf 140203907735783)) (lf 3473779)) (node (node (lf 11611185293) (lf 1144046258425413678) (lf 11611185293) (lf 11611185293)) (node (lf 15101255833) (lf 8117450172732132589576) (lf 15101255833) (lf 15101255833)) (node (lf 8389615723) (lf 108860241739846) (lf 8389615723) (lf 8389615723)) (lf 878307490923020316))) (node (node (node (lf 1206980094170578948) (lf 963880284506996808) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120639529) (lf 98415686582284) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 76974404534284) (lf 70925010329693) (lf 70925010329693)) (lf 3375385)) (node (node (lf 14832345243) (lf 1144024266179592264) (lf 14832345243) (lf 14832345243)) (node (lf 1581241) (lf 135800021450778) (lf 1581241) (lf 1581241)) (node (lf 1080990369708572840) (lf 10335813658) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3211601)) (node (node (lf 11745419427) (lf 8486285986010308657180) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 7305541231908302716936) (lf 15906611405) (lf 15906611405)) (node (lf 974947) (lf 107763146031172) (lf 974947) (lf 974947)) (lf 3473789)) (node (node (lf 131404458762415) (lf 8486403096093294919738) (lf 131404458762415) (lf 131404458762415)) (node (lf 1117010369560772760) (lf 8781641045777941495816) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2072701) (lf 1026927928028200990)))) (node (node (node (node (lf 1335431) (lf 1008913530458210348) (lf 1335431) (lf 1335431)) (node (lf 8855301943827497320616) (lf 806221308240166920) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698569883) (lf 107761535320076) (lf 14698569883) (lf 14698569883)) (lf 140204578824383)) (node (node (lf 10109185075051814371347) (lf 131955758227542) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12550840493) (lf 16577232910) (lf 12550840493) (lf 12550840493)) (node (lf 15906676963) (lf 1048590) (lf 15906676963) (lf 15906676963)) (lf 3391789)) (node (node (lf 10671562897) (lf 9297861658262689251352) (lf 10671562897) (lf 10671562897)) (node (lf 8412670170696942895236) (lf 130853897535598) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 13154385988) (lf 1941613) (lf 1941613)) (lf 3375457)) (node (node (lf 12416524425) (lf 1080958479172468766) (lf 12416524425) (lf 12416524425)) (node (lf 64327672045637) (lf 96766150443016) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 1071978768111616094) (lf 7852564533) (lf 7852564533)) (lf 109964250185800))) (node (node (node (lf 1105927) (lf 954870335466537012) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 882803942382665736) (lf 134702591025317) (lf 134702591025317)) (node (lf 9298167940976811344028) (lf 891802895568650252) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926620958785)) (node (node (lf 153933305790472) (lf 131956831969382) (lf 153933305790472) (lf 153933305790472)) (node (lf 1135012671697354924) (lf 1343607) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 61029808365639) (lf 1062946276330831886) (lf 61029808365639) (lf 61029808365639)) (lf 3506487)) (node (node (lf 1008893188419813520) (lf 7822257240352062128152) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 44535120437257) (lf 108863664291910) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 130856782774366) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244397)) (node (node (lf 1417381) (lf 7084324435803647606824) (lf 1417381) (lf 1417381)) (node (lf 14967038163) (lf 8781343808202534502408) (lf 14967038163) (lf 14967038163)) (node (lf 2040055) (lf 999906875724660804) (lf 2040055) (lf 2040055)) (lf 954870333587488792))) (node (node (node (lf 9740205152082650513412) (lf 900827140743299136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564823) (lf 90169349693452) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 8117450174931155845132) (lf 140202833862815) (lf 140202833862815)) (lf 3178765)) (node (node (lf 85232590957988797898440714) (lf 1144001176435408926) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114341567) (lf 14898937907) (lf 17114341567) (lf 17114341567)) (node (lf 16711999657) (lf 120954869743630) (lf 16711999657) (lf 16711999657)) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 9298275989428408090648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794253) (lf 999920075568562268) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 8781532969282489057306) (lf 140203773452463) (lf 140203773452463)) (lf 3375481)) (node (node (lf 1433647) (lf 8486340042399976734772) (lf 1433647) (lf 1433647)) (node (lf 16711950549) (lf 891787498379329544) (lf 16711950549) (lf 16711950549)) (node (lf 8523833435) (lf 990900778263347270) (lf 8523833435) (lf 8523833435)) (lf 1008913529384468508))) (node (node (node (lf 774704907479523460) (lf 1035937878545055816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622837) (lf 1112510063635562508) (lf 16711622837) (lf 16711622837)) (node (lf 15101321437) (lf 990868892426141708) (lf 15101321437) (lf 15101321437)) (lf 3522841)) (node (node (lf 1286285) (lf 1144037460319125600) (lf 1286285) (lf 1286285)) (node (lf 581699) (lf 107764153352260) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1343568) (lf 1925227) (lf 1925227)) (lf 3342673)) (node (node (lf 26940786663433) (lf 7896017197248293535772) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 8707493781512778776584) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 1071964474460454980) (lf 2056437) (lf 2056437)) (lf 3441023)) (node (node (lf 1450033) (lf 9298194943326812946490) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 1062924287440945160) (lf 6376104027) (lf 6376104027)) (lf 14020102025499227619420) (lf 1144021518340046878))))) (node (node (node (node (node (lf 155653) (lf 954870334661230632) (lf 155653) (lf 155653)) (node (lf 1369121227842879528) (lf 8486511190180933402696) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8255168603) (lf 792710503452491788) (lf 8255168603) (lf 8255168603)) (lf 16980549869)) (node (node (lf 25840603750407) (lf 1144024269602144328) (lf 25840603750407) (lf 25840603750407)) (node (lf 11585104751532957909018) (lf 1071955127001006092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 1071933685718958092) (lf 7181475939) (lf 7181475939)) (lf 3359007)) (node (node (lf 17044242358287) (lf 5829873772398985314328) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 12013830224) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 1343616) (lf 8255299691) (lf 8255299691)) (lf 3408215)) (node (node (lf 10920724719606218145800) (lf 9297969746852769595420) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 184724396580936) (lf 90169080397832) (lf 184724396580936) (lf 184724396580936)) (node (lf 1859763) (lf 1071965573972082758) (lf 1859763) (lf 1859763)) (lf 107212987154443))) (node (node (node (lf 873787397950718084) (lf 1144021519279570988) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 483379) (lf 74774776758280) (lf 483379) (lf 483379)) (node (lf 51133398294557) (lf 129751768203276) (lf 51133398294557) (lf 51133398294557)) (lf 1148553160883421374)) (node (node (lf 5838675991) (lf 1035951072684589152) (lf 5838675991) (lf 5838675991)) (node (lf 12953493677) (lf 120958292295694) (lf 12953493677) (lf 12953493677)) (node (lf 16443613413) (lf 96768029491214) (lf 16443613413) (lf 16443613413)) (lf 3309873)) (node (node (lf 10537345169) (lf 8264852997332330070040) (lf 10537345169) (lf 10537345169)) (node (lf 12027736542807803314182) (lf 882803945067020336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1639370194860933164) (lf 13288603718) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3539301)) (node (node (lf 128655344124076) (lf 8264952079822667284510) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295916741) (lf 122054918258696) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 8117450194722365145136) (lf 16712114357) (lf 16712114357)) (lf 16107307019))) (node (node (node (lf 4764852231) (lf 1135014320561684532) (lf 4764852231) (lf 4764852231)) (node (lf 516119) (lf 990866690986631176) (lf 516119) (lf 516119)) (node (lf 69825498701915) (lf 1071946880663797772) (lf 69825498701915) (lf 69825498701915)) (lf 3195139)) (node (node (lf 10268893321) (lf 138554572824700) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 13154312260) (lf 1564735) (lf 1564735)) (node (lf 15504007367) (lf 107760730013710) (lf 15504007367) (lf 15504007367)) (lf 3506491)) (node (node (lf 1335331) (lf 1080966175351324696) (lf 1335331) (lf 1335331)) (node (lf 1646791) (lf 1071965574978715718) (lf 1646791) (lf 1646791)) (node (lf 61030076833839) (lf 882795697253416986) (lf 61030076833839) (lf 61030076833839)) (lf 3285391)) (node (node (lf 15906218125) (lf 8265042159511796252716) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631447) (lf 999889286357303304) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693423836756623476) (lf 990899678751719492) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 1135014318682636312))) (node (node (node (lf 7379454317793297612932) (lf 1035935129564659776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825639465) (lf 882803942651101196) (lf 3825639465) (lf 3825639465)) (node (lf 8265145767599913156766) (lf 891789697402585100) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162383)) (node (node (lf 981886983818403986) (lf 131952939237420) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325151) (lf 15972810803) (lf 17114325151) (lf 17114325151)) (node (lf 16711983273) (lf 96767358402586) (lf 16711983273) (lf 16711983273)) (lf 3162443)) (node (node (lf 8412526040113757855876) (lf 9150296715071022415900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 130853897240686) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 990876589007536154) (lf 16175194349) (lf 16175194349)) (lf 3506553)) (node (node (lf 61026049777679) (lf 1080987067951611956) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711950537) (lf 891787501600555016) (lf 16711950537) (lf 16711950537)) (node (lf 16980599003) (lf 120954869743696) (lf 16980599003) (lf 16980599003)) (lf 1144021518205829148)))) (node (node (node (node (lf 548871) (lf 1035935127954047016) (lf 548871) (lf 548871)) (node (lf 132503030849705) (lf 1135039060915486792) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967087323) (lf 999876089398542348) (lf 14967087323) (lf 14967087323)) (lf 2089087)) (node (node (lf 9731940489) (lf 1035944475614822484) (lf 9731940489) (lf 9731940489)) (node (lf 16845856923) (lf 98415686975500) (lf 16845856923) (lf 16845856923)) (node (lf 8634112179769926238370) (lf 13153894414) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359011)) (node (node (lf 10671579287) (lf 6862891440528599253016) (lf 10671579287) (lf 10671579287)) (node (lf 11953940565910645915652) (lf 120958292885596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 120958090969136) (lf 16846266603) (lf 16846266603)) (lf 3539287)) (node (node (lf 97318121808009) (lf 9298167905236374257692) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839167571) (lf 990866690986328072) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 130852890460240) (lf 8121131109) (lf 8121131109)) (lf 107213659177000))) (node (node (node (lf 4630618117) (lf 1008913530592428078) (lf 4630618117) (lf 4630618117)) (node (lf 1532083) (lf 693629112828510216) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 6493947545257412608012) (lf 68725718556701) (lf 68725718556701)) (lf 70927023841345)) (node (node (lf 14429659287) (lf 1135030264486920288) (lf 14429659287) (lf 14429659287)) (node (lf 16980123821) (lf 130853897093134) (lf 16980123821) (lf 16980123821)) (node (lf 16443547813) (lf 120957285662734) (lf 16443547813) (lf 16443547813)) (lf 3473717)) (node (node (lf 15100780689) (lf 6862945483724127797272) (lf 15100780689) (lf 15100780689)) (node (lf 8486430125394151096454) (lf 990888683031461936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091621) (lf 15972810832) (lf 139104396091621) (lf 139104396091621)) (lf 3457383)) (node (node (lf 59926672416781) (lf 8412553054010376405022) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206597) (lf 738675010411118600) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 8707854091473201627184) (lf 16443547861) (lf 16443547861)) (lf 138551552508028))) (node (node (node (lf 13355901063) (lf 954870335869190202) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 1071955126732570632) (lf 1515699) (lf 1515699)) (node (lf 52232909938719) (lf 8117360102938608271372) (lf 52232909938719) (lf 52232909938719)) (lf 3514795)) (node (node (lf 1515673) (lf 1135043458626453624) (lf 1515673) (lf 1515673)) (node (lf 8523358271) (lf 655411) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 1071965570347876366) (lf 131407143297191) (lf 131407143297191)) (lf 3408193)) (node (node (lf 15235063971) (lf 1080973871932833816) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 120952453726259) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740300103726) (lf 999889287565262874) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3359091)) (node (node (lf 11879686285) (lf 9150395804158429397038) (lf 11879686285) (lf 11879686285)) (node (lf 14430150809) (lf 8707655911099364409352) (lf 14430150809) (lf 14430150809)) (node (lf 2039993) (lf 999907975236288582) (lf 2039993) (lf 2039993)) (lf 878296495806578716))) (node (node (node (lf 122891) (lf 1135014321366990912) (lf 122891) (lf 122891)) (node (lf 4362543129) (lf 891789700019830796) (lf 4362543129) (lf 4362543129)) (node (lf 9371950412022486253726) (lf 8781541968785162420236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293455)) (node (node (lf 156136825397274) (lf 131954281414720) (lf 156136825397274) (lf 156136825397274)) (node (lf 1441187619047669808) (lf 2023552) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16711753897) (lf 120956614574106) (lf 16711753897) (lf 16711753897)) (lf 3293515)) (node (node (lf 6912548903) (lf 6641611578635998052380) (lf 6912548903) (lf 6912548903)) (node (lf 14832738501) (lf 738667313829609480) (lf 14832738501) (lf 14832738501)) (node (lf 1007733) (lf 990888686051360816) (lf 1007733) (lf 1007733)) (lf 3375485)) (node (node (lf 12819243183) (lf 9150620987438333214772) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867253227720) (lf 74775381278728) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816699) (lf 1071977666184069212) (lf 17114816699) (lf 17114816699)) (lf 954870333990141982)))) (node (node (node (node (lf 1335429) (lf 1135014319756378152) (lf 1335429) (lf 1335429)) (node (lf 106114751733905) (lf 9298276031209849946212) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070931) (lf 84671790792716) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634616894)) (node (node (lf 96766755176584) (lf 1144030866671910996) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953542829) (lf 1466382) (lf 12953542829) (lf 12953542829)) (node (lf 13134604257418382426180) (lf 14898937870) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457321)) (node (node (lf 14966841503) (lf 8486204919017992585240) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 135804585541726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1958123) (lf 120959433146436) (lf 1958123) (lf 1958123)) (lf 3277151)) (node (node (lf 11342749833) (lf 9298194926834138529820) (lf 11342749833) (lf 11342749833)) (node (lf 8043744303020015894674) (lf 74775380738056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 1071977668599988316) (lf 8389566549) (lf 8389566549)) (lf 107214464483380))) (node (node (node (lf 11074117765) (lf 1135014320159031342) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460663054386) (lf 90169081257992) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 139103322218709) (lf 8707556834106585333772) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 1117018065000661092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980025501) (lf 10335739930) (lf 16980025501) (lf 16980025501)) (node (lf 130307497435301) (lf 11006902286) (lf 130307497435301) (lf 130307497435301)) (lf 3408183)) (node (node (lf 15101075609) (lf 9150395792063801491480) (lf 15101075609) (lf 15101075609)) (node (lf 44535120453701) (lf 990899676335603763) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 130856648556636) (lf 139104127590573) (lf 139104127590573)) (lf 3441003)) (node (node (lf 1450157) (lf 9298122870339612098590) (lf 1450157) (lf 1450157)) (node (lf 12618104422856248672278) (lf 8117261021547782684680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040503) (lf 8781541999571487998020) (lf 1040503) (lf 1040503)) (lf 878296495538143256))) (node (node (node (lf 40133852209157) (lf 1116999922454822970) (lf 40133852209157) (lf 40133852209157)) (node (lf 1466535) (lf 135799081385996) (lf 1466535) (lf 1466535)) (node (lf 12913153249393756520478) (lf 792710508821479436) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3211529)) (node (node (lf 50031738724379) (lf 963857191340261406) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 14764703795) (lf 4228243487) (lf 4228243487)) (node (lf 16712081639) (lf 999920069864292366) (lf 16712081639) (lf 16712081639)) (lf 3195205)) (node (node (lf 99517413531813) (lf 1080987066072563736) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246157188874250) (lf 135805658841168) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 132507192058031) (lf 8191147086930162090010) (lf 132507192058031) (lf 132507192058031)) (lf 3506547)) (node (node (lf 15906218149) (lf 7379535397975390371892) (lf 15906218149) (lf 15906218149)) (node (lf 16711868617) (lf 8191237149027105013768) (lf 16711868617) (lf 16711868617)) (node (lf 8389615707) (lf 8191345269503022563398) (lf 8389615707) (lf 8389615707)) (lf 900827138327379996))) (node (node (node (lf 1206988890263601156) (lf 1008916274136809483) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8120639513) (lf 76973800554508) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 8191345237617185357836) (lf 70925010329681) (lf 70925010329681)) (lf 3408153)) (node (node (lf 10537361549) (lf 1008923973939626070) (lf 10537361549) (lf 10537361549)) (node (lf 1581233) (lf 1112518860668239898) (lf 1581233) (lf 1581233)) (node (lf 1117019166727536808) (lf 11812503600) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3244369)) (node (node (lf 15503581351) (lf 9150368772665060474908) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 630578719991365640) (lf 14832738445) (lf 14832738445)) (node (lf 974931) (lf 990899681167638596) (lf 974931) (lf 974931)) (lf 3539325)) (node (node (lf 16040452263) (lf 1080973874214535226) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253129368) (lf 990866693402886152) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889607277) (lf 131954482855966)))) (node (node (node (node (lf 1597575) (lf 131952938606636) (lf 1597575) (lf 1597575)) (node (lf 8855301943827497320592) (lf 630578722608611336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846119067) (lf 108861046964236) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 10403111059) (lf 1117010368419266646) (lf 10403111059) (lf 10403111059)) (node (lf 12550840477) (lf 107764152565774) (lf 12550840477) (lf 12550840477)) (node (lf 15369789637) (lf 90170288455694) (lf 15369789637) (lf 15369789637)) (lf 3440941)) (node (node (lf 12953313433) (lf 6641539518842936737816) (lf 12953313433) (lf 12953313433)) (node (lf 1630279) (lf 130852890533998) (lf 1630279) (lf 1630279)) (node (lf 59930565189677) (lf 13288210502) (lf 59930565189677) (lf 59930565189677)) (lf 3514795)) (node (node (lf 6789194545579406164104) (lf 6641611579735509680158) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1531287651155091538) (lf 107761266884616) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852433461) (lf 122056797585502) (lf 7852433461) (lf 7852433461)) (lf 116561319952468))) (node (node (node (lf 1006706695) (lf 1008913530995081268) (lf 1006706695) (lf 1006706695)) (node (lf 1098979476296319140) (lf 891787497708085256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811278492) (lf 90169349373964) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 14167680482238421467232)) (node (node (lf 153935386189846) (lf 1117019164512288870) (lf 153935386189846) (lf 153935386189846)) (node (lf 1135012671697354908) (lf 11811577904) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 61029808136231) (lf 891820483057057806) (lf 61029808136231) (lf 61029808136231)) (lf 3522871)) (node (node (lf 1008911880251736216) (lf 7896044216647034552344) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1477224663142137864) (lf 990900775847247923) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9298240007368015970476) (lf 14899216478) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309933)) (node (node (lf 11611185293) (lf 6862999535715749363752) (lf 11611185293) (lf 11611185293)) (node (lf 14430134471) (lf 882795696045457416) (lf 14430134471) (lf 14430134471)) (node (lf 2089207) (lf 107760730112068) (lf 2089207) (lf 2089207)) (lf 1008913529116033048))) (node (node (node (lf 110512261177481) (lf 954870336271843392) (lf 110512261177481) (lf 110512261177481)) (node (lf 2023615) (lf 135800693030924) (lf 2023615) (lf 2023615)) (node (lf 140202699612375) (lf 8191237151226128269324) (lf 140202699612375) (lf 140202699612375)) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 131952670801960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 15838576691) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 1071978764487606286) (lf 16712081637) (lf 16712081637)) (lf 3211591)) (node (node (lf 8412526040113757855906) (lf 6641539521041959993372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925325) (lf 1071977669606621276) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 8191246166121964421146) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408249)) (node (node (lf 26941189316623) (lf 9150422829054728552500) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101239449) (lf 8117459179931387346952) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 999907977518104646) (lf 8523833403) (lf 8523833403)) (lf 1026927927893983260))) (node (node (node (lf 918820095555379332) (lf 131954817695755) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711688377) (lf 999897532962947084) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 8707863078881247084556) (lf 15101321437) (lf 15101321437)) (lf 3162395)) (node (node (lf 14832345229) (lf 131956831551590) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 107763146350660) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 14765293660) (lf 7449976939) (lf 7449976939)) (lf 3391829)) (node (node (lf 31339370061833) (lf 8264952078723155656732) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040714439) (lf 8781280757807751200776) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 107763146424388) (lf 2007219) (lf 2007219)) (lf 3473791)) (node (node (lf 26941189365801) (lf 9298276008120105762874) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869907) (lf 1071931486695702536) (lf 6241869907) (lf 6241869907)) (lf 14020088513050675347548) (lf 878296496611885096))))) (node (node (node (node (node (lf 548869) (lf 963877533915988008) (lf 548869) (lf 548869)) (node (lf 1369129474381430828) (lf 1080987069293789256) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376087579) (lf 882782497342078988) (lf 6376087579) (lf 6376087579)) (lf 16980549853)) (node (node (lf 1215988393071165446) (lf 963886881576763476) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1564859) (lf 1071933685114978316) (lf 1564859) (lf 1564859)) (node (lf 6778806307) (lf 10334978062) (lf 6778806307) (lf 6778806307)) (lf 3408159)) (node (node (lf 52228882915343) (lf 6198808653873847435288) (lf 52228882915343) (lf 52228882915343)) (node (lf 55531042054213) (lf 11006828624) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992209000642732130) (lf 107763951239216) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3424599)) (node (node (lf 11342766245) (lf 8486403079600620503068) (lf 11342766245) (lf 11342766245)) (node (lf 22549241928) (lf 792708304429236232) (lf 22549241928) (lf 22549241928)) (node (lf 9224480056518695862450) (lf 108862658052166) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 107212585435160))) (node (node (node (lf 1089541) (lf 878307492130979886) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 9127223304) (lf 417827) (lf 417827)) (node (lf 68725987057749) (lf 130851279847436) (lf 68725987057749) (lf 68725987057749)) (lf 9408965512754617893054)) (node (node (lf 5838725143) (lf 131956428505155) (lf 5838725143) (lf 5838725143)) (node (lf 12953493661) (lf 122057803939854) (lf 12953493661) (lf 12953493661)) (node (lf 15906676933) (lf 107763145932814) (lf 15906676933) (lf 15906676933)) (lf 3326257)) (node (node (lf 12953297049) (lf 8486213926217247342616) (lf 12953297049) (lf 12953297049)) (node (lf 12027736550504384708614) (lf 891811144321777712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441399517228) (lf 14764703824) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359079)) (node (node (lf 128655344107682) (lf 9150395795362336374814) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832804037) (lf 129751499767816) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 990888681219424304) (lf 16980549861) (lf 16980549861)) (lf 16107307075))) (node (node (node (lf 10134560903) (lf 1144021519816441908) (lf 10134560903) (lf 10134560903)) (node (lf 319511) (lf 990890333439754248) (lf 319511) (lf 319511)) (node (lf 69825498701911) (lf 90169349767180) (lf 69825498701911) (lf 69825498701911)) (lf 3227907)) (node (node (lf 1253527) (lf 139654083887115) (lf 1253527) (lf 1253527)) (node (lf 4362592315) (lf 16577495108) (lf 4362592315) (lf 4362592315)) (node (lf 16040911047) (lf 990900775847247886) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 1306097771362959395) (lf 9150422813661565763608) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 13490512009) (lf 108860241657907) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 891802896508174362) (lf 69826438324271) (lf 69826438324271)) (lf 3309935)) (node (node (lf 11879686309) (lf 1080973873275011116) (lf 11879686309) (lf 11879686309)) (node (lf 9076798001593970114710) (lf 1062939681140604936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 8781650085962545086532) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1144021517937393688))) (node (node (node (lf 7379454317793767399558) (lf 131954280783936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825639449) (lf 1112496869495832588) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194654) (lf 8117459182130410602508) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211535)) (node (node (lf 981886983952621714) (lf 131953073455150) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581121) (lf 15972884590) (lf 1581121) (lf 1581121)) (node (lf 16712081609) (lf 107762474844186) (lf 16712081609) (lf 16712081609)) (lf 3195211)) (node (node (lf 1368103) (lf 6420223628153316507676) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 630578715562180616) (lf 1925315) (lf 1925315)) (node (lf 16175194289) (lf 8781713113267584204826) (lf 16175194289) (lf 16175194289)) (lf 3539321)) (node (node (lf 61027123585039) (lf 9298167918430513791028) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101141145) (lf 990866690986868744) (lf 15101141145) (lf 15101141145)) (node (lf 16980598971) (lf 130850474541136) (lf 16980598971) (lf 16980598971)) (lf 878294296917508126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952670171176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132503030849681) (lf 9298167936022699835476) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832853203) (lf 1062926485121253388) (lf 14832853203) (lf 14832853203)) (lf 70927023726687)) (node (node (lf 97316510998665) (lf 131955624009812) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325083) (lf 76974404853772) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 13288128526) (lf 1876069) (lf 1876069)) (lf 3457315)) (node (node (lf 12819095707) (lf 7822122132363240767512) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 120957285883996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941739) (lf 11812208688) (lf 1941739) (lf 1941739)) (lf 3195229)) (node (node (lf 11879653541) (lf 8486529180390187106332) (lf 11879653541) (lf 11879653541)) (node (lf 6107603027) (lf 999873890375286792) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 11006902352) (lf 8121131093) (lf 8121131093)) (lf 107213927612460))) (node (node (node (lf 9463472261) (lf 1026927929101942830) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 806229004821676040) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 7231817308207136849932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023808609)) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 16980123805) (lf 12013535246) (lf 16980123805) (lf 16980123805)) (node (lf 15369543845) (lf 122056797306894) (lf 15369543845) (lf 15369543845)) (lf 3506485)) (node (node (lf 15101075613) (lf 1080958478769815576) (lf 15101075613) (lf 15101075613)) (node (lf 8486466154191170060422) (lf 1062946276330856496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823917) (lf 1048656) (lf 132507057823917) (lf 132507057823917)) (lf 3506535)) (node (node (lf 164929965760524) (lf 8486340030305348829214) (lf 164929965760524) (lf 164929965760524)) (node (lf 1098999269653364932) (lf 7231817306008113594376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 8117459212916736180292) (lf 16443547829) (lf 16443547829)) (lf 139651064135806))) (node (node (node (lf 13356032135) (lf 1008913531397734458) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 98415418540040) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 8191147079233580695564) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 32437673631771) (lf 1144050657881211000) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 1466448) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 108860241657870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881)) (node (node (lf 1368227) (lf 9298059816646293913624) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 120954265763920) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740300070958) (lf 1062939682348564506) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3391859)) (node (node (lf 15906250925) (lf 9150422825756193669166) (lf 15906250925) (lf 15906250925)) (node (lf 15101255881) (lf 7305793433487435923464) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 1062958370958999622) (lf 2056315) (lf 2056315)) (lf 878300893853155356))) (node (node (node (lf 221195) (lf 1144021520621748288) (lf 221195) (lf 221195)) (node (lf 8120705081) (lf 1112497969007476748) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 891789700623810572) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 10537361549) (lf 1008916277358231624) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320504) (lf 891811142845382682) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1117024664420122824) (lf 129752707727386) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3342667)) (node (node (lf 6912598055) (lf 7379481341585722294300) (lf 6912598055) (lf 6912598055)) (node (lf 15906480325) (lf 6493884492663606050824) (lf 15906480325) (lf 15906480325)) (node (lf 958563) (lf 999895885306118192) (lf 958563) (lf 958563)) (lf 3391869)) (node (node (lf 16040468655) (lf 9298276004821570879540) (lf 16040468655) (lf 16040468655)) (node (lf 1008923978503880856) (lf 8191345235418162102280) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 1062971566440939614) (lf 16846119099) (lf 16846119099)) (lf 963877533244899358)))) (node (node (node (node (lf 1597573) (lf 1144021519011135528) (lf 1597573) (lf 1597573)) (node (lf 132504104607889) (lf 2023475) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846151899) (lf 11007000588) (lf 16846151899) (lf 16846151899)) (lf 115457101795695841518534718)) (node (node (lf 1812127763) (lf 1008923977362178134) (lf 1812127763) (lf 1812127763)) (node (lf 12953542813) (lf 2023438) (lf 12953542813) (lf 12953542813)) (node (lf 1603345246266892386) (lf 15838576654) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3506473)) (node (node (lf 999903581552459926) (lf 1080949682676662296) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7822338331541218279556) (lf 129753378816051) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925347) (lf 129755526299716) (lf 1925347) (lf 1925347)) (lf 3318163)) (node (node (lf 12416589993) (lf 9298275991627431346204) (lf 12416589993) (lf 12416589993)) (node (lf 1744981) (lf 84671522357256) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 120957285957724) (lf 8389566517) (lf 8389566517)) (lf 107214867136570))) (node (node (node (lf 13221601413) (lf 878307492533633076) (lf 13221601413) (lf 13221601413)) (node (lf 169332575739954) (lf 135800692998152) (lf 169332575739954) (lf 169332575739954)) (node (lf 9298167940976811344076) (lf 693631317019148300) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889590849)) (node (node (lf 1253401) (lf 1135032463510175844) (lf 1253401) (lf 1253401)) (node (lf 16979959965) (lf 1343539) (lf 16979959965) (lf 16979959965)) (node (lf 9003074083391570215076) (lf 891809487940616206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 15101075601) (lf 9297969744653746339864) (lf 15101075601) (lf 15101075601)) (node (lf 40136939708425) (lf 990899678147739716) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 14764998748) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178861)) (node (node (lf 11879686285) (lf 9298167906335885885470) (lf 11879686285) (lf 11879686285)) (node (lf 12618104419007622332438) (lf 8191047997842755108872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974951) (lf 891820486949388356) (lf 974951) (lf 974951)) (lf 878307490654584856))) (node (node (node (lf 40134926082057) (lf 1135014320964337722) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466519) (lf 90169349136396) (lf 1466519) (lf 1466519)) (node (lf 12913288357932669026334) (lf 7305793435686459179020) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 1008893187614048286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341855) (lf 14765416540) (lf 8523341855) (lf 8523341855)) (node (lf 16175128777) (lf 1062970465587003406) (lf 16175128777) (lf 16175128777)) (lf 3227973)) (node (node (lf 125905692598437) (lf 9298167903037351002136) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695949) (lf 8590590003) (lf 1695949) (lf 1695949)) (node (lf 140203907735759) (lf 7305793443383040573466) (lf 140203907735759) (lf 140203907735759)) (lf 3539315)) (node (node (lf 130303739076749) (lf 8264979113515059462196) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711868569) (lf 8781532959386884407304) (lf 16711868569) (lf 16711868569)) (node (lf 8389615675) (lf 8707854103567829532742) (lf 8389615675) (lf 8389615675)) (lf 954870333855924252))) (node (node (node (lf 1206988891270258698) (lf 1008916280780783688) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12953526453) (lf 990868890009886732) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 8707854071681992327180) (lf 70925010313297) (lf 70925010313297)) (lf 3473689)) (node (node (lf 121506572230797) (lf 1144031962760986710) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 96768030072880) (lf 1597507) (lf 1597507)) (node (lf 1117024664419893416) (lf 13154680900) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3260753)) (node (node (lf 8486285992611741450374) (lf 6862999529118679597084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 8117197971152999383048) (lf 15906480269) (lf 15906480269)) (node (lf 1007699) (lf 999906880422395972) (lf 1007699) (lf 1007699)) (lf 3359103)) (node (node (lf 16040583343) (lf 9298185936127558189114) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867118911640) (lf 8781650052977196253192) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889558109) (lf 1116999920575774750)))) (node (node (node (node (lf 1335443) (lf 131954482970668) (lf 1335443) (lf 1335443)) (node (lf 8855301943827363070096) (lf 1112466082901360648) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1810525) (lf 9395896332) (lf 1810525) (lf 1810525)) (lf 1148555360443678942)) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 16980074677) (lf 108863664209934) (lf 16980074677) (lf 16980074677)) (node (lf 15369789605) (lf 882790193923571726) (lf 15369789605) (lf 15369789605)) (lf 3522863)) (node (node (lf 12953313425) (lf 6862900447727854010392) (lf 12953313425) (lf 12953313425)) (node (lf 56630687899719) (lf 12013830272) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792478765) (lf 120959567364166) (lf 68726792478765) (lf 68726792478765)) (lf 3375461)) (node (node (lf 12550791341) (lf 7895990176750040891422) (lf 12550791341) (lf 12550791341)) (node (lf 1531287650685304900) (lf 108860778528776) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980582645) (lf 1071986464693010540) (lf 16980582645) (lf 16980582645)) (lf 123158389719136))) (node (node (node (lf 4764803079) (lf 1026927929504596020) (lf 4764803079) (lf 4764803079)) (node (lf 466983) (lf 891811141637423112) (lf 466983) (lf 466983)) (node (lf 9298154428528259072156) (lf 990882087370981388) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 14167680482238421270592)) (node (node (lf 1261038683667218440) (lf 1135033563021803622) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1135012671697289372) (lf 12013928496) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13208400242012121219110) (lf 990899676335603726) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359035)) (node (node (lf 1008911880251736208) (lf 8264979098121896673304) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13490512069) (lf 990900781685899334) (lf 13490512069) (lf 13490512069)) (node (lf 9298226494919463764140) (lf 130857722298476) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342701)) (node (node (lf 15906218149) (lf 8412553059507934543912) (lf 15906218149) (lf 15906218149)) (node (lf 14967038151) (lf 891802895300214792) (lf 14967038151) (lf 14967038151)) (node (lf 2023655) (lf 8191345268403510935620) (lf 2023655) (lf 2023655)) (lf 1026927927625547800))) (node (node (node (lf 6198790635083801870468) (lf 963877535526600768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2023591) (lf 792710503654096908) (lf 2023591) (lf 2023591)) (node (lf 140202699579599) (lf 8707745985290935238668) (lf 140202699579599) (lf 140202699579599)) (lf 3244301)) (node (node (lf 837756402579759250) (lf 864785696119324716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 15839158380) (lf 17114325179) (lf 17114325179)) (node (lf 16175112393) (lf 122054381387790) (lf 16175112393) (lf 16175112393)) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 7895918118056491204636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695939) (lf 1071978769118249054) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 8781541976481743814682) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424633)) (node (node (lf 61026184060967) (lf 9297996781644673400884) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711852233) (lf 8191246156226359771144) (lf 16711852233) (lf 16711852233)) (node (lf 8255266875) (lf 1062958372301406278) (lf 8255266875) (lf 8255266875)) (lf 131954482839580))) (node (node (node (lf 918828891648401540) (lf 131954818703432) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9150449853405299277976) (lf 999876091076919308) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1843423) (lf 8781650055176219508748) (lf 1843423) (lf 1843423)) (lf 3195163)) (node (node (lf 1810589) (lf 136355549151352) (lf 1810589) (lf 1810589)) (node (lf 1630403) (lf 135802840711236) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 14899511390) (lf 7315742819) (lf 7315742819)) (lf 3490133)) (node (node (lf 1333096279248805926) (lf 8412526031313100505116) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 16040845519) (lf 630578723212591112) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 108862657658950) (lf 2023603) (lf 2023603)) (lf 3309953)) (node (node (lf 35737416622125) (lf 1080973874617188416) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255152219) (lf 9395355660) (lf 8255152219) (lf 8255152219)) (lf 139105067180253) (lf 878304193193394216))))) (node (node (node (node (node (lf 90119) (lf 1008913530189774888) (lf 90119) (lf 90119)) (node (lf 1369129474381414440) (lf 9298167929425630068808) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6107586587) (lf 891789696731037708) (lf 6107586587) (lf 6107586587)) (lf 16980484317)) (node (node (lf 1215997189164187654) (lf 1008922877850550356) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1532059) (lf 1112519959240359948) (lf 1532059) (lf 1532059)) (node (lf 7181492323) (lf 1343502) (lf 7181492323) (lf 7181492323)) (lf 3440927)) (node (node (lf 52228882882575) (lf 6420169582758764707864) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953868501719538221060) (lf 16577232976) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 108863462883376) (lf 16040960235) (lf 16040960235)) (lf 3473751)) (node (node (lf 11879653543) (lf 1080973872201269276) (lf 11879653543) (lf 11879653543)) (node (lf 22549364817) (lf 882780298318823432) (lf 22549364817) (lf 22549364817)) (node (lf 2007157) (lf 120957285662800) (lf 2007157) (lf 2007157)) (lf 107212853870620))) (node (node (node (lf 872488965) (lf 900827139535339566) (lf 872488965) (lf 872488965)) (node (lf 417811) (lf 12013600776) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 9396289548) (lf 53332555767837) (lf 53332555767837)) (lf 70927023841401)) (node (node (lf 10268893331) (lf 131956429316192) (lf 10268893331) (lf 10268893331)) (node (lf 16980123829) (lf 129749620252686) (lf 16980123829) (lf 16980123829)) (node (lf 15906676901) (lf 108862657576974) (lf 15906676901) (lf 15906676901)) (lf 3375413)) (node (node (lf 15100780697) (lf 9150296712871999160344) (lf 15100780697) (lf 15100780697)) (node (lf 8486466157489772093634) (lf 891809491229130800) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399468076) (lf 14898937936) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3408231)) (node (node (lf 128655344124066) (lf 9297969747952281223198) (lf 128655344124066) (lf 128655344124066)) (node (lf 16443482325) (lf 130851011411976) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 999895880608383024) (lf 16980549845) (lf 16980549845)) (lf 16107724944))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 974887) (lf 999897532694511624) (lf 974887) (lf 974887)) (node (lf 53332690001951) (lf 7231916387398939181068) (lf 53332690001951) (lf 53332690001951)) (lf 3252619)) (node (node (lf 12416393353) (lf 139654083887171) (lf 12416393353) (lf 12416393353)) (node (lf 4362592303) (lf 13288128563) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 999907975236206606) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 11208532131) (lf 9297996766251510611992) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 108863664685126) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740300103782) (lf 90170288898074) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3342703)) (node (node (lf 97318390243469) (lf 1080987067414741036) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101255893) (lf 1071946880395362312) (lf 15101255893) (lf 15101255893)) (node (lf 1693419988264583224) (lf 999906878006476868) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 878288799225069596))) (node (node (node (lf 7379454317793767399556) (lf 131954483134528) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639541) (lf 891789696731340812) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161129118) (lf 8191246158425383026700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244303)) (node (node (lf 1286173) (lf 131953476108340) (lf 1286173) (lf 1286173)) (node (lf 70922862583857) (lf 16577839214) (lf 70922862583857) (lf 70922862583857)) (node (lf 16712081577) (lf 108861986488346) (lf 16712081577) (lf 16712081577)) (lf 3244363)) (node (node (lf 2751782947) (lf 6641584557038233780252) (lf 2751782947) (lf 2751782947)) (node (lf 1925339) (lf 76974940848136) (lf 1925339) (lf 1925339)) (node (lf 16175177905) (lf 882802294994272304) (lf 16175177905) (lf 16175177905)) (lf 3187075)) (node (node (lf 11142328850567662002214) (lf 9150611980239078457396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711950489) (lf 999873890375827464) (lf 16711950489) (lf 16711950489)) (node (lf 17114816747) (lf 8707863122861712195676) (lf 17114816747) (lf 17114816747)) (lf 878300893987373086)))) (node (node (node (node (lf 1106053) (lf 131954482937896) (lf 1106053) (lf 1106053)) (node (lf 132504104607917) (lf 1080989269927690336) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846135515) (lf 1071933684510212108) (lf 16846135515) (lf 16846135515)) (lf 70927023595583)) (node (node (lf 11879456909) (lf 1117009268907638868) (lf 11879456909) (lf 11879456909)) (node (lf 16845856923) (lf 135799082319884) (lf 16845856923) (lf 16845856923)) (node (lf 59930162520133) (lf 655374) (lf 59930162520133) (lf 59930162520133)) (lf 3375401)) (node (node (lf 14966579355) (lf 7895909108658213191704) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 135804451323996) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943843) (lf 108864805060676) (lf 16040943843) (lf 16040943843)) (lf 3277149)) (node (node (lf 101716168319113) (lf 9298185919634883772444) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 1062924286097997832) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 999920074561929308) (lf 8121131061) (lf 8121131061)) (lf 95667175841838))) (node (node (node (lf 11074084997) (lf 131954482987054) (lf 11074084997) (lf 11074084997)) (node (lf 1466515) (lf 90169080700936) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 7305604284502109274124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023808577)) (node (node (lf 10671546503) (lf 1035953271707844708) (lf 10671546503) (lf 10671546503)) (node (lf 12148121757) (lf 10335182874) (lf 12148121757) (lf 12148121757)) (node (lf 134706081079493) (lf 129753378816014) (lf 134706081079493) (lf 134706081079493)) (lf 3522869)) (node (node (lf 12953264273) (lf 6862999526919656341528) (lf 12953264273) (lf 12953264273)) (node (lf 8486466157489704943750) (lf 1062946277069520944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 122060555403356) (lf 139104396091565) (lf 139104396091565)) (lf 3539303)) (node (node (lf 164933992316973) (lf 9150422816960100646942) (lf 164933992316973) (lf 164933992316973)) (node (lf 1761367) (lf 7305604282303086018568) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8191246189211708604484) (lf 16443416757) (lf 16443416757)) (lf 878287699444989976))) (node (node (node (lf 891803995751907463) (lf 1026927929907249210) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1515671) (lf 76969236611084) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 8707655913298387664908) (lf 69825364418591) (lf 69825364418591)) (lf 3383707)) (node (node (lf 50029859676187) (lf 1144052856904466556) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 974928) (lf 4228341791) (lf 4228341791)) (node (lf 16175128805) (lf 120952453726222) (lf 16175128805) (lf 16175128805)) (lf 3547567)) (node (node (lf 1859747) (lf 8265105198911463276568) (lf 1859747) (lf 1859747)) (node (lf 1646729) (lf 135804584968272) (lf 1646729) (lf 1646729)) (node (lf 140203907735787) (lf 1071946881603321882) (lf 140203907735787) (lf 140203907735787)) (lf 3424627)) (node (node (lf 130304007577741) (lf 1080987067548958766) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711950551) (lf 882780299124572168) (lf 16711950551) (lf 16711950551)) (node (lf 8523849851) (lf 1071965570347958342) (lf 8523849851) (lf 8523849851)) (lf 878304192388087836))) (node (node (node (lf 1155085) (lf 954873085252239432) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 76971183071244) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 1071933684510752780) (lf 53332690051153) (lf 53332690051153)) (lf 3358995)) (node (node (lf 1286299) (lf 131954818285640) (lf 1286299) (lf 1286299)) (node (lf 1581247) (lf 1112497969947000858) (lf 1581247) (lf 1581247)) (node (lf 1117024664420122792) (lf 130852219371546) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178833)) (node (node (lf 11745435815) (lf 7895990175650529263644) (lf 11745435815) (lf 11745435815)) (node (lf 13758931085) (lf 7231754255613330292744) (lf 13758931085) (lf 13758931085)) (node (lf 958547) (lf 891820489365307460) (lf 958547) (lf 958547)) (lf 3416479)) (node (node (lf 131403519221927) (lf 8412616119798322495546) (lf 131403519221927) (lf 131403519221927)) (node (lf 1117015867253227672) (lf 8707854069482969071624) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 1071986462277091436) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1008913529518686238)))) (node (node (node (node (lf 1204359) (lf 900827139401121836) (lf 1204359) (lf 1204359)) (node (lf 7084346957107568115856) (lf 630578718045208584) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070875) (lf 96766418878476) (lf 14967070875) (lf 14967070875)) (lf 140204578824415)) (node (node (lf 5570256915) (lf 1026938375871692886) (lf 5570256915) (lf 5570256915)) (node (lf 16980123835) (lf 12013830158) (lf 16980123835) (lf 16980123835)) (node (lf 1603345245797105732) (lf 15972810766) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3522857)) (node (node (lf 10671595665) (lf 9150287705672744402968) (lf 10671595665) (lf 10671595665)) (node (lf 8412634141899923931268) (lf 129753378906220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056427) (lf 130855037943876) (lf 2056427) (lf 2056427)) (lf 3342687)) (node (node (lf 11879653513) (lf 6862945487022662680606) (lf 11879653513) (lf 11879653513)) (node (lf 51132995625029) (lf 11006967816) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 1062971568856858718) (lf 7852564565) (lf 7852564565)) (lf 107215269789760))) (node (node (node (lf 13221798021) (lf 900827139937992756) (lf 13221798021) (lf 13221798021)) (node (lf 12416622757) (lf 806241099449761800) (lf 12416622757) (lf 12416622757)) (node (lf 8265136760400524181660) (lf 882795696313892876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889394241)) (node (node (lf 1261038683667218440) (lf 1144039662764933220) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 864793395117523100) (lf 1466532) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1892455) (lf 990888681219162126) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 864778000343957648) (lf 7379535382582227583000) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 44535120453641) (lf 1071964475467087940) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 129757271130206) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195245)) (node (node (lf 15906250925) (lf 9298275992726942973982) (lf 15906250925) (lf 15906250925)) (node (lf 12618104422856248573974) (lf 8707556831907562078216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974935) (lf 990899676335702084) (lf 974935) (lf 974935)) (lf 900827138058944536))) (node (node (node (lf 9740205143286557491204) (lf 1144021520219095098) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564839) (lf 98417297686540) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 882782498147827724) (lf 140202833862871) (lf 140202833862871)) (lf 3326217)) (node (node (lf 85232590957989897477251082) (lf 131951999713310) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575599) (lf 16577691740) (lf 12953575599) (lf 12953575599)) (node (lf 16175128745) (lf 1071977664975962126) (lf 16175128745) (lf 16175128745)) (lf 3342661)) (node (node (lf 125906229436549) (lf 1135039057694261272) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679555) (lf 8590909520) (lf 1679555) (lf 1679555)) (node (lf 140203907735727) (lf 882790194729222170) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)) (node (node (lf 15906218125) (lf 8412553066105004310580) (lf 15906218125) (lf 15906218125)) (node (lf 15101239497) (lf 882780302345797640) (lf 15101239497) (lf 15101239497)) (node (lf 8523833451) (lf 8781641079862801956934) (lf 8523833451) (lf 8523833451)) (lf 963877533110681628))) (node (node (node (lf 112711552868493) (lf 1026930679290298440) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622745) (lf 990890333708189708) (lf 12416622745) (lf 12416622745)) (node (lf 1585337444088922204) (lf 8781641047976964751372) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490073)) (node (node (lf 14832345243) (lf 131956428898400) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 107763145932851) (lf 565315) (lf 565315)) (node (lf 1117024664285675688) (lf 13288898630) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293521)) (node (node (lf 1384489) (lf 7822230220953321111580) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 8190984947447971807240) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111830139851395718072385586) (lf 1062957275205697604) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707)) (node (node (lf 1071961176731410598) (lf 9150620990736868098106) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794139) (lf 999873892657643528) (lf 1794139) (lf 1794139)) (lf 70926889492573) (lf 1135014319085289502)))) (node (node (node (node (lf 1597587) (lf 1116999921515298860) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 74770213355528) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 120955675049996) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443678910)) (node (node (lf 1237015) (lf 1144031966183538774) (lf 1237015) (lf 1237015)) (node (lf 16980074669) (lf 135802974158862) (lf 16980074669) (lf 16980074669)) (node (lf 130307497681093) (lf 891797393312530446) (lf 130307497681093) (lf 130307497681093)) (lf 3178801)) (node (node (lf 15100797073) (lf 7379409281792660979736) (lf 15100797073) (lf 15100797073)) (node (lf 12027736550504451858498) (lf 11006902391) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68726792429613) (lf 129755660517446) (lf 68726792429613) (lf 68726792429613)) (lf 3391845)) (node (node (lf 102266259734690) (lf 8264925058224903012382) (lf 102266259734690) (lf 102266259734690)) (node (lf 1531287651155091524) (lf 9127460872) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16712114405) (lf 129753378979948) (lf 16712114405) (lf 16712114405)) (lf 125357412974692))) (node (node (node (lf 1543626759) (lf 131954483036212) (lf 1543626759) (lf 1543626759)) (node (lf 466967) (lf 98415418146824) (lf 466967) (lf 466967)) (node (lf 9298167940976408625308) (lf 999889286625738764) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14167680482238152835136)) (node (node (lf 1261038683667218440) (lf 1144040762276560998) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1135009372759752860) (lf 13153894451) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 13208400238163494748198) (lf 999906875724562446) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391803)) (node (node (lf 1008911880251703440) (lf 8412553050711841521688) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13490512069) (lf 990900777659367494) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007367613317292) (lf 15838740588) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162479)) (node (node (lf 1417357) (lf 8486340035802906968104) (lf 1417357) (lf 1417357)) (node (lf 14967038103) (lf 90169080938504) (lf 14967038103) (lf 14967038103)) (node (lf 2023639) (lf 8707854102468317904964) (lf 2023639) (lf 2023639)) (lf 131954482806808))) (node (node (node (lf 7379382255801213173892) (lf 1008913531800387648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9076653869361316282518) (lf 792710508217499660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 8781532961585907662860) (lf 140202699579551) (lf 140202699579551)) (lf 3293453)) (node (node (lf 981871590655615122) (lf 900814493138354220) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819226783) (lf 15838666860) (lf 12819226783) (lf 12819226783)) (node (lf 16175112361) (lf 129750962896910) (lf 16175112361) (lf 16175112361)) (lf 3375433)) (node (node (lf 8412526037914533249156) (lf 8264852999531353325596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794255) (lf 1071978765091717214) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 891797397205205018) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3449251)) (node (node (lf 34637904994319) (lf 1080973873811882036) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295834777) (lf 8707754990291166740488) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 1071965571556163654) (lf 17114833147) (lf 17114833147)) (lf 1116999920441557020))) (node (node (node (lf 918828892453732493) (lf 1117002671837872200) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1414164371814629402) (lf 1112518859728715788) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843421) (lf 999876091680899084) (lf 1843421) (lf 1843421)) (lf 3490077)) (node (node (lf 14832345229) (lf 138554572406908) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 135802974928966) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 15839035500) (lf 8255283307) (lf 8255283307)) (lf 3539285)) (node (node (lf 1333091880732508168) (lf 8486313007608072929308) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 130856783569094) (lf 9126920200) (lf 130856783569094) (lf 130856783569094)) (node (lf 2056403) (lf 990900780679266374) (lf 2056403) (lf 2056403)) (lf 3342721)) (node (node (lf 35737416622121) (lf 1144046259633373248) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869851) (lf 693631310173945868) (lf 6241869851) (lf 6241869851)) (lf 16980599021) (lf 878307491728326696))))))
set_option maxRecDepth 524288 in
private def p25618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192400646458c8a0032320c641001938260358e089e9700c418b4e378b7638da234c2fb08d138a62dd8e28865f0bf4197432785fa0c9a30ec5bb0c3924ce13689328c4b16ec312461f8b76187a1c9c2ff07250c5617d83148c4716ec3114df58b7a37d2266c5bd099937ce2cc8df2865b0bf4196432985fa0ca2245c30109150c4e17d831286330bec18c431785f60c5a705c37b1c150f162df83c49c6706f47194df785f637da3a1c395086d1c4e3a187129e9306c40ba4f47868a017a7a2c6d30ca53d0e0d8815c9e8306340ae4f3f88fe3b5a79ec37b06d13c462078f109d7b00bc75e4ed786d63b5a79dc3791ce93ce61aa835f086d1d1638a87449e6f06c40ad4f35893612a42c24f338c1a152a78cc091069e3c62798c06b0ca6199402b8085016a040409c4f2d808a3cb2797c08f06e603ec0da807e9e4701a47914f2581163c92796c04704bd3cae27d854a9e533ae402b826f1c1938b61b5808f1c593c9e1be840b08f6118a71dce3b02f91ce639c85229e4b0dcc07d802d00f53c7e199802b1e3e0e12791c0271e45195e36386569e473c7c78e4f21875e02d41f64e3181e238c278fc6f10cb601c278ec33707093c6e23983869e330324033c19700cb019400780669e2f0bec1b583a5006e0c5278ac51303da0682789c03d1d71384612485771c221aca0b1c19104bd056e0b1801302b53c4620685849e1f066412f46bb84921b3c35d467d8ed219f2773c5151dcd3a2617d836b069a00c47444f0d8ca6196e3b4865a9e170bec01b83169e13217c436862d10d13c1e2ab8ed09e0b17a43104f038a2e1612780c1bb1dff05240d247298ebe1ca2352c6c70d493bf61c785849df7144c75a474d8e9a15da77cc01902b91a2638d86889def1c3437847378e6e1da43784ef585f60dac76747058ebe1c12779c3010a2a0da2778c5171ddf14542c24e9d88163a72776c5110a1e16123a5c2fb00620d2c18b46fb8e961bea775c01f06d13ba620b80e09dcf053c0d34ee58c36119a771c7c7023a1f4276ac0331da93b8618085849dbf144c76ec1bb02e93b6e23884309db300440714ecd8066052476646618d8e198276bc3a5086d3b560dd80808e1b1da43864ed38a26157a768c513034e00841b44ecf8a260da2766c1bb02b13b2e28981749d930bec1b78035095a0c5a763c513034d3b1620b80de9d87009c0394ec18b7e16ec2354ebf8b7e16ec2304ebd8292008a75dc0fd02813ae601380589d6f0a1c0704eb58292069a759c03100c53ac6024834106553abe0dc8ead82920572754cea900e53aae117822d00453aa66ff85249d4f131419f832a9b8f371c23a8dbc8d471c543514e1b86e2386a6f8c16b1be11cee38a873a9d4b0dbc0404469806e0c62232c46906be1192751c36106ce118a750c5550a9e0da272bc5bb05ba395a310c5bb0c413a7e02b86638cc61d9c328424f849e093408a4e9d88f610ea376c6ed06a53a6e36986f09d3300ac74bc07307063a5633086c70df119563ab86549d271994748c7690e6d3a3e27383f28507088c06682829d1b088c14147758eee1dd206ac405020a0352745c6d700e51b4e3b486d29d130e9418a4e878cf6196236bc6610d8e1b5a742c6dd0eae199a741c7110ece1bba740c5b51be11b3636686cf0ee51af63bb86bc9cff03a46724e7d9cb2065273dc4990b09397e72f819484b316ec22b862104b20f1273cce5d032939de064805e9ceb0ef42314e73819204ea738c3a10b0908ce2d88267046539ae170855c8e0316c42c68dfb0b8e39ac3804e0d82fa0924706868e8d5f16a411d464d8c9a1aba737c5bb0bbe1872736c76f0df51ac612485c70d6239ae3bb87588d271d243494e69884e399e0668cea8ebb1d7c3ae4e65817e1d8e32587629cc71a4c3a487609cc316c4110858f0467171c1198e5f8d521d6a383c7070e571d243954e5d9cb202ea3a5c76f0ce5193e327874b0aed396e71c86709cb319cc354c76f0d51395e2f586209cab193c35882488e4b1ddc3924e53817639461248e0d0ce1384e7098dfa9c9f09bc0c180bf0d261d2433a4e4d898e097a725c5ad04751b2636482ea9c930d3c723c0c900c519de1998a3c8c97192c33b4e45977e0ccc5dd4e43845616ec2f58584847708a411d4e41859a38fe2ea82809c7b0c745e64e3b8e4a1ddc3474e398eee1c0271bc5df0c3d38d65b98b6f06662dc2719c50d02eb05240d04147828e05d2718c41101bd38be1248e0d0d9138b607d8e2b806a01ea714c2d90c41389e1de83289c4b07541ba803300f91ce639c86d58eae1b521dbc5b7076d37de01a8df686570bf41954e23806a0dbc03e4e21838e01f2350c2030cb61da43504e1f83da1572323c0730cba191c36a83088e1f1d0c3874e1d8722161270dc50d06d1386620985849c2f0784043407380d201ca043c06b010d38561d98e138aee1c0c708c76f0e991b663b386d89c1f09243538e0d8eee1ac2705c021003213141954e098086021a703c2e30bbe37e2702c6591c071d9c33140c38186097a33dc7670cf5380633e87690cc937fe39d87150cbd090e11f824305d937f6162828184460a026fdc38b076537e62dd84590c4137de1b783168ab316ec2ac8df582e61332055c3c501560fd26f9c261032b08841194187832a061c12f4df1890212f22e1c5b10b8524ce130826b1265) (q (ReplayFast.packedGroup 6 0x1b6e047807e8d33197432d86d50db60c220d7c17d035e1a64348504d88160df41b44f41806e05242568f40a09711bc1c05029a0523c72824c6b30e6a1492710c0331c4138ee1b08ea308c20b8c30f41438286057236dc03d0ca61b6c02b8059064609bc71d43fd807a0fe41fe50478d261aaa81fc17d207e1252822c3670a71410e0789041882210da81fc71f0d2140f61b38436a077195c1c1503981f63f02062c0cb018a097a81bcf750ca10d4e1a9870f085940d62dc84ee8287050c00650338c8a1972818c4a51f0140be7ba86eea05b19b437c502b8d661bba32bc6570df140a636e86f2a04f1bdc1c25025804e408e2918dff00e5408674a8072a03f0ffc35b501d9c061a7a362c6c50e5d406e00b80629dcb19b437646b59dca1ad280cc4a5069237da7c4c3751f11400620a9000893f1054209849ea02f1aec3b25015882a0da270ac04301090f061e0832887fb0ff41fd8029066a0c8402b80a31c29404e35e82809c2b0c1c184832106460e642408e149f0f0d347c3501183c20222807c04905fa0d1438d408d805a0232806c2670b89402e0079004a01310ec21b85a70bc21612803c3430ea9401617e83430e35400e21b8395060d0b762f582dd0c3d073e0e7807c895f106c20c849f893e12bc2c250018a2e0da27ffc5491ffb1d143354ffb874a0cf418a4ff9895a057a046c08d1fef06d403e4ff5806a0dbc1d2834906293fce23c84349fe313ec2914f0f83123c3a7f7c40b1c353fb618288609fd712b42344fe9880e10241cd86e98dfa1ba271dc16b1c761cfa7f3c38b07660e6c73687029fcb00640af4fe39caa1a3c0c14f9f85fa3e7a7f0c10101093f7e25283129fbb013412f4fdb87720e4a7ecc5c909e53f5e0428e0500e13d0e0a48f429fab00ec02b4fd3834206940b78fd185b607da7e7c47108593f161ba8fc49f9b068400980809f9700b4045807a9f9313142784fc786ea075401980809f8b070c0404fc3838601fa7e0c375011e073c03f4fbf89920cb27dec14f09153ec67d88e0880cf02440334fbb83523ab27dcc1e903413ede08280889f6b39547d9c671017d3af60648ebc8daf01cc36b83089f63199432d80729f5f0c8c0ec84b70ab9142e285850901b13eb678885850a160da27d5c48d06113ea617d836d06d13e9e20d828f01c53e960bb80589f4706dc29c44b386da12ca6fdc50706f6158c6fd414b8296130c2454fa1803a05727cfc5071e793dee7bd8086896712cc7854f9d9c063e6e7bd8e089d0b3a147044f998a1a06dc0d04f97835201ca7c7c371096212847c74f95883216127c9c7270e3e12527c8c371094612647c7cf11087610dc2fe8e709f1b04140424f8b86ea00b40458f89838601f21c8c391082a16123aac37b0ea93dfe0de814903263dfa7c3c36d094a3d2a7c2c50d036e3de2312c2dd0bd6189273dc4a31cf51b9624a87210dc93e0e1aa83610a711a36395868c9f03141c2b1853881b30e8c1d48584818f0ffc06c40c3818e030a73bc3311ced3dfe0178f7d894e05727bdc1d91c653de61b68567094a14e27bbc033038e01e2056c0ad015e008a7bace0301093dce2fb85269ee3023c0da8f71002601e27b8c1b51e293dbe72b85609edb13141934f6b867e37da7b4c317062a0e8c2d5849b0b093d9e0ec80869ecb17dc2924f6387960ca27b0c3bd064d3d167a283089ebf03240324f5d80663d727adc08f1eb53d760dd80789c570dbc7154f5b836a388a7acc03b1c2d3d5e07480748eef052c3bb4f558e661c9a7a9c56108ca12dc1d783249ea30fe43764f4f83b23d227a6c01303413ca608386ba9dcb1d142a44ebd805e062c02e4ea7804e01c273ac5131c4f0dec6fdc4c50ab937c601d80848efb06ac7614777893a1304245476f8076021a366c6cd0bf11db60398001010d1da60c980628ecf0784704475f820a035400480848eaf13ec0f0854a8eab131419547538076196470180868e9f0de43a7475180920bf475e4145828a1b923a7c40b1ce91d360138f288c8f00ac32340ab8b7e02aa119c58f04651d261be8ee481ab01b406a473f8b6a37c238dc3791c4d12fe2da84be897b16d425e430785ee0c1a185c2f706150c2617b830884ff088c13f43b38b6e0eca373c5b71bf517162d885c48b8f16c42e343b58b6e0ed2309c5b30c2518562d98614864b0be419240db80da036a06cc06d01b1035e03680d6863f0be418f432385f20c8a044c06b011108d61108234810b01ac042432185f20c82038c06900e101d603480748d9f0dec75346c58d9e1b1234ec6cf0d391a5e36786968d031b3c34046798d9e19e2363c75f0dcd1a2e3af868a8c931b1c324466d8d8e19b235bc7690d6d00363b4800c8e131c6c38446fd8e361bf233fc71b0cfd05163a481448e431d2439047338ede1d32398c76f0ed91c7e3b7871e8d7f1dbc35f46998ede1a62282c7770a09190e3bb864281331ddc04c46838eee1a0a38ac7150ef919163ab86448dbb1d5c36e46b38ece1aca320c7670c811c463b3873e8dd71d9c38845778eaa15da374c7530aed1b9e3a785768dcb1d442bb45058e621412371c7330a090d4e37483528d731b9c1a946b78dca0d4a35ac6eb06a51ace371835284931ae4124468d8d6e0922345c6b5049119be3598248828b1a340a246438d16051204cc66f01310036321800c8c93) (ReplayFast.packedGroup 6 0x1ac11382250c821d7a8cdcacb23362b1a8d1c06b044e089401d8f590c8a199a8d0c4712105467e0f6821aa33b2b2c8cd919720ca2b1a38dc2fd0e35466e01582f700d6089c11280430666190481986d10dde0c1c2138382a32f2b2c512802b05ee01ac11382250076190481986d10dde43fc21390cc9d0f03a48368e87232d46660f69106a32f089c11180c6a067089c112802b206641aa735ce6b0ab5465623a8386a32717c42934743a1fa1d0c835519183b205d28c7c2f700d6089c112803b067200a41c286490df13a9601a8ea49e970d047a5518d806e3fea8a5c3312295462e1138225206643ba8c4c03d216d461e19b90f29fe7102c7f943819d360e028c1c10f230546160d9828503d6067a8c1c41701de037a8c0c50d050a068a061c0c300c545fe0ec876e9e6300ec798517d86e210da8bdc3bd06863db2770c2ff1dc13ebe1a48ec88ca33ebc3284e1f8a26159470f4f159c163c528bcc2f922d545de20880f11e7d45d625290faa2e70db419e8fdea2e314340d04ffb86d63fea07ac37301e945be19a9080a2db0ef41f6516b87f21aca712c08f1c490efe1df8462a2d3188c72b82d90579417e0f6905ea2cf16640ca5165888e0e7a2e2c2710b891dae71c876aa2c702c408a51618d7a38fa8afc6bd0d4d45760509066830701540c1515b8b2a06528acc2e10c45455e7ba8ea68bf317142fc87310eb545561c386f10dde1adc701800b0109454e8168fb68d1700fc020868aa2a3181c29d514f8f3a008a057c061015e3c3a0b9c17303ed1c5e3368716a03b022480e8204831f00bc11b818f02b1453610182690409452e0c98e46a29306fc861514781fe3b528a2c41120d1450e30285849d6f104407b8eb6a1a34344249514182c2137c0ac513f846e06440ac513d83b23b7a7b7cf6f1d8d44ee80e8202a27306fc040513786ca158289ac5570ad1448601e833722423c727b0c3791ec144ae8958086a2670ef4870513181223d7a146c28d033d44be1d7832e9def3bdc218502ba0560e0281bd03700ad44b601d8027070a1bc437786f30cb6380c32a8ea7010a015c0738101016a04ea77cc00f1df144ae33587450a9544a60178f42a24f01241955125803a038a891c03b070a448632b8058a23f0cdc78e86571e254476072801d033d3aee1798eba821703e40e580788137026c08580dea23706fc88cc0f900f1445e0dc81748963074c28690f6894312c42508584a22b0a740ad511388de0e1a822c359208944460188318a21f099c0ca510d84460b3c35d510b82d6442624084bea20f0a1c0d14eeb88360a2c7755105837a3bfa881c4fb0a061b92880c50706e2413478283688ef31de430941d5894e0dd40ea8f809f5f010c70186d91f5e021a7e1c3751f8543fe0148339060d43f60158306a1f70d241d290c6a1f3120427f8f551d01423636c8e030086420404283af211943de0a490f5850e0692294c37106ce14a421e50f3807a0c8a878c5f10a4143be0d58072a1db3c4421a474381ce1d0a875c4a70a6d43a617e833d0e353c2e19f8f0aa1cf099405d439f814a1b9a060c4250b260e7a05cc0c1047e02e286ec02721b93efe0268fbe9fbb012c7ee504186de0c5207ac0f52081439633d8658a1c71d942e350e188160de423050df867200ec32c865d1c061954043808500b242dc05082d302d209bc72950dd807640ee81d8056a1b740b41c350d9807a0cd402b50d782fa398e73185c6a1ab0e2c1cd4f978cb63e5a79ec2fd1e79434e01d8df10cc642da708c4811c213db61bd8f6ca1a3171c38f875a9dd73bac07150cf867a0c4a866c33907053f960078fe4a19711fc83050c9820a37c2863c36b0625431622c82e30c45430e1b980ff010143062d8827301421a2a85fc03b206e016285ec0fd05793f9e2238fe6a17702a408a50b9837e0b0234ec69d0e5d42de19c802900ad42d601580729d3f00ec74f8086a16700ec01e8a9ca1632a5c01d8a30a15f126c2608fbca02f405c2e250ad8dde0e123afc6ef070d19ee33d8e030ebd42ae32d86f1070942a68098758a14f126478850a58b7a16ec2b04775874e3c4238cc7750e31428e74d8384a01b163c80650a180563a2c183509f86ce0d7c84ec5bd0b76156a84dc03b00b142661b383590102004c0d2464785ee191a84bce031c1142567968062a12713ec3594f7580763dd432c509181de41da847c1ab0a4942360808462a11709bc05d405f805a022c02f5089834a068416d81f304bd421e1fc86b6a10b010c191443fa0f23b0a21cc43906b210fa057c0af0152017a841c60d08a942060218320a0ff105c0878462a0fb070c83dc50d03493a5674a8386a0f3009c01d876f010a3ae402b82d3014207ec0b4874ca0ef0d6c1ac828720eb038c839c01d034941c601e8320a0df3a6c183506d81d241ae0158070a0d30a1c0715067832a396405e453f89b6057229bc53706b614fa2b7c0a304ca02ec33886731c721aa41d9856f032905c60118eab02e2097a2f1c0a1017d17862f085e306d141961a380490ea9418e1998382a0c30dcc07d8436a0bf144c7a4505d8bbe182282dc58f0b8d38de17085571c6d0bb631582cb05d941662a88622a0af3a8430f5055814202ea341c6830ce1414e1c08e8308a141461c2902d010d413e2ef86209db70fe476d4ee580d604142028ee50109))) (q (q (ReplayFast.packedGroup 6 0x40416f8e9f1482485e114822b056d3a7e1c2902d011129060ec80b51d3e290290ac351085947fe08091a491bb2374015902119f123760c6869503f200ac909856520423c6490682f3038a085c0ec802b204234ac27d8b9f00763d3c46e862b2255290652081e90189467e0d881a4a0b706cc82d46958d2a321a82dc565233d1a568ff92130aca323c0d4818d1e3207e464c82f3042e076464b8b7f09f600ac03482f7070a416c37886ef0de6183432d86d30d6e1b6432a8ea706120c1c211848d09220e3477c8695192640146465213831a08728ffd18b191d3f261a18fc8a3fb00ac8ff81a923fa07641798216a42300ac7618b01160a1d346c5520f9d863c347ea4f4f9d86197c32c873b1c063d3c292520d97d62d545ab8de50e9a3b0a10ec2f304391b5e24686d69ebf02440c58f5ea417043c07782871dd11d3601d86590cba380c32a8085010e1d3402b40a981520502904cfdd0e3502a6054813ca40f3b9c2c252059f2a03927aac5d91ea941be8378384843b071410e520382023cea900c1a9005647f40ec821923ff05dc89151fd8076414282dd05b07093d3e27c8f4f0edd1d3605082d303c61d3234cc02b0d31387e1bd84c51c3d1d0e32d86d30e8539c61d38e70a3f716cc2da85469e07069c7738f02a04713ec8114eaf83263aba8fcc4b709e547de1ad8f409fd30ffc7f451a581e246920a2c225028909f62e5827c9e270cd478951e981fa47a486a51f58b2a09940ca8e590171140e7f8873d0cc243ba201c50308061aca38cc4fb00d201cc32f86590cb61d1484986f123e9184e2d284b488ef184c38c8476a3eb47d41c346a18d4243ba8fac4430a8d1a5688f9187231209bc0b5817d07361bf434a50d581fa10e237dc0a301761bec86a51f3a15643ba7cbc02b20aa0e1424686f11f2e05728f8c22b045a3b1a84fc5cb07e53b0684f8ec0a23300cc88c51ef88f6102c3a451ed9e820a1c8f5c0ef06ce03828f4c2a70275479e2e584f48d6b13ec35a511983a244628f2c5bf0b7611928efd1df070d416e82d8f2a8e5b1cfc396864b01751c2e38591e38cf202ea191c03d064547363908494a2073bb473543238052448483883232312028c8e645018a02440a8f0c5131edd477e2398b7ca15f06241a78f0f215e47762dc83f2a3b717c421c51d9851216128ebc4fb0d6d475616c8622a35f0d0c8d751d3877216128e0c48d2381474635d838d0aed473e0798d44a39b1b9c383873ea3970d6c76e51c982f23e4a8d9c06d23651ba61c586e921a9471e1de832ea38b13ec29251c3891a46fa8e0c177237f00cc0dd8eac9f2712047c984bca37b1ccc393873ea3771c943ac85c6a3731b4c87f51b78c1615828dac2af02bd1da6017834f0ed146ce1ff9092a36308a4116815ea35f15a447751ab896e46aa819c595206546b62478f54a35715a427840c3869e030a39cc4fb0e71412627d90489f9b0dcc07f81bf1f9946a60098ec69db3052476c5099a1261bba0b1c18502c53b6614381b9033d03ce0df828701e641dc84c8ed90101469e35f866ea34b1044070516980da45a28d1c287057946763ba84370c0a3c423bac43b0eea10e27d0c0111f413e9601c8fa51df110c61ff80e90861466e5f1847317b9465e17982c08a530dc429b85290a792ed61ff83f917692fde237847517ed462e0159021a0420e127d1c50d1f4546062de832ea2f3073435c4fad86e23eb28b4c4050d6545562b390ea9ac30ffc1fc8d60a2a308bc11580e2a2970ccc1c24f9588363e52887c381060d2a4628691a681bb007406e408381062a42882ce9500e143de00a802102b142be2df80b104bd40d62de9034a0cf0dc430380fd1d39416e38886eea0ab00ac1998644a08345e43774e9b86123a6c825503384ca419a7b4c3491ed13fbe73791689fb7099482a4fbd8b16171a04cc2270131190e1128642846708841194f9b83824602085c08f02153dee2c7910e9e8306e487b4e878a2a42ba723c1b11e813806133905a958f104c7ed47398e720c2255dc373228d28962869104942b00d482047778a2a3ef23a8c50f0eed036e70080da8c8b19141c246b986e24542322ce9b0611087e1bc82fd1fdd051e0868eb6814f0b5c0fb40838d72289455a8147158e01240418ad31596191410f80a68c8b00bc8a5421f86e200ac1c286f10cb61b4c03983090352123428686070a79051e01582f700d6089c11280430c8a199c0538f9b1569029e35c8a25156a00bc01582f700d6089c1128adb1c8e06a40d58abb031605240c7918502ba12340538ac700861904368830906662b2a053ca15043e1d44796818b005e0d1c03180a704be13240f481469c8f1ae45128ab5005e00ac17b806b044e089403986590c8200e40218ac703262abe1a38e468d732ad47438abb05ee00ac0358227044a00ec32286672066020c5698f7b15b6417c57184fb010a1ae408080cf1d6e2aba7bdc03b1ef53a1e17b802b00d6089c112803b0c82196476181a90c8a199c8d1918b15c62b6c55a850722fe05d2032c19300c92b6627d85488107465c8cd900f15964674571802b05ee01ac7438ad9155e11bc8d2808322aa13e488986f10dde196c701807320d602240d480e70202469e143907301b9455623782f7210e1bc41c3408387f211bc035808322aa15161fc846f0a8a444c7418454a34b) (ReplayFast.packedGroup 6 0xc240738c85091a41dc7d14adf88ea326256dc597072e140210ccf1904323bbc0688d2901a22e94015807315b62b7c86f421984323bba84cce03215908660688d2901a22e940688adb15be0862777c0d11929181620880fd050e42f407186010c0a007404e8eef0349420e074867aa04f09bc01d876f010a05a48135037868612125fbcbf717da11cc5f9503588ea2e4a242c47d22d9059e0b38485207d409e05082d31ca5408e23a8bf89fd305340d34fab831a3d0a7cdc48d1f453d3e0f58f9a87030e04184469980e2196c34c4f15a08a106473d4ed38c0e0dc429e4ebd8786118a75dc5671d7314348bc4e9f9c061dba722c405020a420a6e7c6070a5107c684290811c2a38240b68e810e0e45920f7c1ef03e12fc62de85b909e92f86114822d02b107c60f8825e972303dc8a24b539e822e525a7c287220e067c1b3912496732ce43324b4d9c3e33da5a5c1ed1da52ce63698faa952712dc7b04a35946a374419a8bea946b0ccc19c8be2946708ac11681a693732ce419a8a3e8eef09c486b46af95b21d148134681821e3cea1b0c2bd0d5e0ada1a9c5f7238905fe262900706f63db47e484f5077612ac2e58eed02fd0346068905f152505fe7358fdc81a305fc0688a3282ff1ddc0d8836081a30d4c068802b06660ce40bf8f1917222f845fd80730cb2196c70186f1070e11b423a847317e22fd42058379200a0ef401c8fe108c505fe1a9802b20461ddc24686810362034419c833306a600ac039865f0cb61d14378838713721cec0bf91c49373034419c8ba882ff063427d81f90c6e18a42a38f2b02da4424397869702fe0bcc4dc4a339e322e7a3bbc1b30eee3c645cf877701a20ccc1a98331005601cc32f873b1e322ef45e38a3517923fc48e2848d0bee1a545198bc08eef0d4c015807301a20cc419c83350cbe1cec6548d8b1b1a2c1c6be803b09f647143bb85f71466361a1a9c1a901a20d4c82f8b4b06620c0c78c8e451e2a2ef25a5c33506720cc482f8f151af92bc60488ebc86a72bc478c8b9f1e322bc454981a901a20ccc5ce8f19029246140c680d106622b945a58a2914662e9c5d18ba106a62ea2519c2f301fa485c5194b0180920cb2578ca9303520d8606883350672063419882f70292461458083611a56052419a833906622bc468d8b4ba00a3d84007804b009a16f40ac913f0452097a578cd2d1a4a349c1a9c5f709f601a417b847107f245ac1a98735060a05d21b0c2f301fa485c1b08b531b9e2b945194361807613ec68d82f301fa485c23f8ae5146616fc2de85bb21c20c9c5a783611dca3d045784b0181a20ce46474ae5893a1a52549ca93152b3c645cb4a9381a20ce467c47778986053c28a8f61034236240ec8776946711fc07e82f3145e465c82d82bd0b5e0e848ec4a2f8c021814788858507420eec79c8393002e0ca23bbc60d22551d3614e81a48d2b130c3bb4681831644a20bac4fb0a4103460688175190d191e84c838482eb191c0d480d1031a1a0482f802b00d20bdc54a8a93192e0e1427d86f10d6e196c3698071060e05d42118c908d030344647417588fe03f40a4802b06120c1c246839502b6416c14e919f06b614548ce40d18c8e1a54048802b01a205d45808cf8843329041c24175835200ac03482f7177e28bc51983850de2196c369807106120c1c0738491091e146c1ca86b707ee108c5e0847f086e41dc7f48baa81a3191c34a802b01a205d417992010aca0e148c786f10dee1bbc37986d30e8a380c32a830920f2146c8fd8ae482eb06340d48091005601a417b83850de2196c369807106120c1c073848d0a360e547d0815b0d6e0fdc2118219041a05d210cc2f307ee08a40738219206a076474f8101019e037c5d98ebb03d207ac06240d1831a1a5432381a9012207e41798b9f169608642b280d10d01051614e80e281a300ec015806905ee2b2c5678d2b0d323b6427d874d03c61b4c35b8ce900e20c24183838d08120344248848f028a00325a5cb9f03b21a02582c0c507e6172c7ee4681805601a417b876f0cca196c369807106120c1c248848f0a361adc5658acf071a108c7f4839b01d61a0437f4b0185e648042b28385231e1bc437b86ef0de61b4c3a28e030caa0c2483c851b23f62c6a520c6ef0de6380c46ec65520f11a66329866520f105d65d0814902ea067c1ad829d0879191e0159021191e1a5401580730cba1954323848d012207e446e9021177e2c04582803b1d7248443a681770aca3f2434c8d7c91bb1a540158091031a071452088dd204207e4015920d0aca40da520c18d038a42841ca802b00e607e48108a41206e15947a785f10bee416c6958b4d16961d3282dc47f21a940de01582f300e61964701917f04313aee23f91e8948300ac8108b9e91bb40845f5469591ba1a54015806905ee290478c82f31d7633e48fe8bc9178211d482d8385221e2f1c37886ef2126196c21180709d773c64179802b08fe03f475d813d016a040481b91fd172d40de5df803b206d290634a88dd1e3229049098565031a06a4015806905ee0bcc10b81d9243247f41c28e9f0de2040432d86d300e20c2418380e7091a146c7d086b707ee033c21180df176548660ec802b00d20bdc69584fb173e1dbc332865b0da61adc038830708463492520c18d035200ac23f82f301fa3aec10b813d03b2)) (q (ReplayFast.packedGroup 6 0x43c669a80e9184d398e1ab83650a791f6e19c918a88ef173c22482d508ed0a0e167828280471f6c0114ae186ba44da47ac271249d1dde0fd877691b30d5487848d580664842469c35506b2119a3b5c8d50ed6236422288d28ed7111c22488f4884b10943b585fa886f0d5c1b184368eef05a43bb48f982d22b84138858d1cc523ce1aa832a91ab23e4479844f11a949ae1b28021034d49a62158429110d483e013920ea07703a478f4f47809203247a3405f819201241a2805e9db717dc76d4b05877a1c6c79d811316091c2e0148335007a418c81d86f10dde1bcc36986d90caa0c1c8388059072e028c137870aa4cf39ac8274b059f7e2c12932c0c5213d498e05a83f2a4c31af471f525f8da21b5470186d90de638548408447070548460dd9210a4bb179c30e416f82de07da81ec5af02c1192611282270c91095e1ad903c8337095c126819a9e3f01a478f525b9c2a40b48314fa98a0e0df47d45259a1261d7a2edc6bd0bb51a0623e84170d01495e01a924906de0df480a4add95ba0e1a92ac3592029494e00e80e4a02b0bec80a8f68a4930d6c9245251a16203a4872524f82d207ec0be4e3f859e38fa548c1c11521492e23d924aa44703e49114ff9806e3fe28f7c59b2379176e16885da8473064411c42478832091a8ccc11323dd3b061be8ec0a2ab144c8cc41c9839245527a9c37d1ea543e624890f8a0130d9c804524d8bce0da24e7c9cf22b22842790c3a51e41492e205906083e3380c36c81f09ec700ec81790cc9ceb076473a4eb385f2424a1a0c3410092064c2568eb31e9644441aa8f6280cb022c064834f00c944c619891309f5b12647d64fd5806a4892259c33d0965195e1c286571fa949262888f68a48f4144922c1d91db9479e367800f244940ee19b903aa11f3fc474987668eab156c7358f0487fb0be40148335060e0c241fe839707321404376420989f6423a0f7c755098a389c025820923ce07ba8ccc1b323313bfe0dc8efea4870aa414a81a4a36b46d40ae52418aae0b8430f50bb85be42ea91fc1ab1b2144ee89d8d1485af0b5c16f813ea47b0b6c0d24361849a0bbc16d8360a47731540218c04a27706ac6b34ea5a276021a387c059204e3f5237ac1bf1d4910be23783f9085e1c3c37a9112891312241955239a2a213e47a6523783ae430a91ac02b05ee01a41ff86b30cb242c2914d0e9001e3fea8fec0e91d4d38ae0458e2aa1c7028488690e2a08f0654075867f0d5906060ca9047030146f61328194a30f16d424091bc8a1314242454f679c063d9a8a8c2fb06d641322edc5db050142c60748070a05306d436d4f5fa052461a1c8c0c502260e4479d4adf83161a640688adf24663d7c51c90b10cca196c75380e7245142c6919869901a23d7c51c92370edd3d7e1988f5e95bf1a6406892331535062e34c91fd0d320344116822b03162be456f905103b206cc0cf4adf80722b7c858418b870a1bbc701869901a245440d89235031607643b78a38a2a3454491bc1d9246b08b411581b1033d454601b82fb070a1bbc701822d045e45440435233806e06347fc4fc781f23f1a918c1c9031a129c0ad522f8686131427a4fc381f23f0a916c339070a40b47ac514581e24512915cb4720ca2d8a7dac2651f6948a6115822905e6071415b5223845608a40e59222a44b0db49125227869212ca912c4a5067e0c5a34cc25304a2092c12a92190d31488e17982b6a44307648f8521f83ee28ca90ec6f10dde196c701876ca43741440009020a433070483dc22d045641ea90bc1bf2419484e0dd920ca42301f41ad8f00a41b094c128822d0456067c0d2851303ed41f6116822b20f9480617d80351d5547f60688a9b1c8e2a5a8f4c333035d476612982510496095434c519f86e602328cbc22d045606dc83d51798362062a8b6c1d91d8d3fe611682291ff1180619c81ae8317062c3004677867219da8b2c46d20c5454601c8022a28b10448a84fad89463eb2863ce471afd37fe6ff8ff0800f001c00590929e9b0dac1d28ff31e9a431a8a1c43b078e10f22d6c5ad0b09091e1dd8246847308e4255815a9d77009c75d5129804e4082892d1b30ddd429e25190a6a1e30d7c21e50e18842471286bd0870de2412a123c09d048d42b61988f169fbf12b487d4fa18666462a7a6c48d21e1142e5f0850b1ef11c2e38583b29d770cdc810431986260c641ad8f4c97c30db41a48fde839f0dd40e74b398b9a16120bac5f702e92b86138817c95bf0bec0188eaa95bb1cdc7f84a4186b2182c230469995c22b7412f4601805e2f82120c02b0cb61b4c0388309060e039c12045299c960ae21c9c60122850a3674a8072848f0e841c9414582b63e840a241eb83d60a32120c48d072a14a20d7cf19035d086604e80e2835f08645cf8241043200ac0d780730cba195432c8e030106483c84d8acf204d09066478219a31606be56f82191d7606bc5cf8d2500762b3c0d48567010609040158698848300ac07380e919d22a4483b81011f462ce404241af8ace06bc5d082410de20e0c23a8ba8848306a401582f700d2196c369807120da0c2418380e708462e5424686b709f241dc29c41af810603440fc838500561bcc52086550482091c0d7909a95bf2dfc56f8c8e9ddf45ec6464adf84323aec64881a90ace00ac56f90cd0de2196c369807120da) (ReplayFast.packedGroup 6 0x1540c046fd89ce139426989bf13e227644d689f900aa028481940c18ec604bc14989450182134c4a040c1852604bc3b18945026a24f4151892f123a0aa448582ab128e16542148fe7126e1bf4223893b0792030237ec293025e0a8c497891d0ec62514154890b0556251c2ca8135127a10a47f389370dfa0f247ff87068dfb24dc4a3893d125e030649c80c109ce24aa060c59504c6065435684db0dfa24fc18280c08e0f0f2426d84e7127624fc495831d22161c1c1db4fe787a60f7449d8939014a3f9a3b1c12f0ec539860b692109c0305a4908476385260a8c3b1826704e624ba3b1c2ab05260a8c3b18e61125d1d8e3b18e6113411d8e0508e010ec517e631984290bf11d8e4ee85890ec6171a817c0a10d114096050910c9ccb39942e34e019c021d8e3b180ba9fff029449d4ff9a2c21a9a7f1c595208d3f3e163816904d23f8a7d6c4751d293dce28385630ab53dae1fa83ed0b92474a7a2cf5903c23ffa79bc5bf23b92a9623a8aa51ee5357e8a991129abb00ac87744a195ba12826adc3a520b52bbe098806295db06ac7d080c915da357c02487691aa12bb606490ef0cb61bc432c8e0303563e8479b8aed15de327c74a84731ab635143b481b9029200e40228047031e385c12f91991ab93cde024900f0ed20e1c2398d4a9e1b11cc74ace9521dd1ace70184fb0d66002c70b4ecb8c0e1dd421d830106be38b23bac775233a0e841c94ead83b23a960dc8eca9d1b14340e086b89d0716fc2de83269c5b07042868e1b1c5a3b4a737cf3521f50eae1b5840d081e3cd418983ab1cdd2c1623f840b160939be1af83671e22130c737848a9cfb0dc43038f910eea10ec261835f0a1239be00c832a9cb71bc40d482409c5b10341af8fac893f127c7d4429b853606926ffc5ff03a6398a5aec3ad095640f22ffc5ff0c063b825adc3f90bee3f3a5acc37301011b5e01586070d7214d40d486d68d130b3c74681090d121b0a5a8c16903fe05f25a1c0ef15210d463068f330a9a0d4425b8451075e2c0259bc001205d0e461c883f2964b06ac7f887350e7a380c3308e17000243ba591c049068e018a58ed021223e06a40bb8eac96170ce48514af98baa0a0a06dc1052192101406d4adf895a0d2423446d586661b4436a908d0de6459256ec51705123bfa55bc0291e8a426a265c04d09960caa556c1c322e11c4620f82088cc700ec84d86631c2d001e0f087350e7a1cec00387110d4a1bdc3ab82050c620e1a281c48d0a05194601e865100b12a8e2ff8584954345fc5a74a9b80d61aca23bc62908ed17e613985890bf12a5e136858d1cfa3f6a366c2d91e090bb621486cd05d929ee2c6838b0e6529c68f78e5921cd29a620a8460948f028c05f4a3f8b4609e411d40bd81460e2c1da8e5b017928c62cc81808ea74974737853a8e730cd40d74583866a43ca15cc4fb0dd9067e55e82f30d3214640cf422d9ff6003c8034197869223ba0b8c19702e206a49064197a32e05c40d482f3032d067e0d981978b0215ec115822905720adc07e860882e305c40cb8a4722f22c0a0cbc171148e29a45508a3f14e206cc116822b033e07640c5c7531d8505c652392231462062c34c851902e2291c2c1857b14f6123425a8adf032e286419c80290e7129ee5238a310d3208a40cb80d114ae063479b4a31831605c434c84fb148e48cc58e8a3114f6295c81280271d5212342fb90fb161529ee34c8e2d14f62c2c246847515b929ee129825524023dac027419794c62b7c57c418b9e32291a0b8ca4702e229ec5258197031529ee0b88b510d32291c5348a8301a23b0c59b865b0de23c745a1838716c611d42398b5b24522d72534d223148d062e0b88b51148e062c9118a82831744c40c5468b804e1a2c03947799bfe3b0a345cf0d1e250b2e297862710d5022619c9122800f13ec39a871123f61cf43528e0303c21d5c70b8089040a45341658007089a1a2c2ec8778949b1204393871f092d291e0b88699147314642b44a3783c23a922bec7ad049718bc3d441718aca158c556921702e108be23983871d06114a0b8d1d902e229c451f8aa11d8600ec32c8e03045d05c60b88a8b14a2286401d822f1c061bbc1c3847314f63c748bd8a68845f08b4115822e82e305c46868a37156e3b0c01387db2042196c59183310de21b3c7b68387001e0ef423a84731ff62d620b8c22d0456291c0b88ec32166196432d8e030de23c7454e822fa2da021a0b8c25304aa013c128824b045a15f4115822f147a3e8451c85131d8e0bec0ec8171154600948774a47845a08ac76381d9152e2884526921b243a0e1c19884731eda0ef45234a979d861f6c32f86590d46380c10181770ede2a6c7fc8a96956f2c9475d8a36955b2adc0178193045a08a40dc8158954b1cdc1c34aa38cb2196c70186f11c120e1c5568a9b08ea11cc551915115490c2e32f830b0e760e548ed8526a4db117c17180b10c4215fc1e245118d9e003c19f8f6d06b6144418a8317071e3cd291fc339005200ec1c290510cae448c377816904de380c92780850d1e484616980a11ca93a2e19c8656861700ac745830aa3170bfc17d835708760eb22e1c58d0b85314e2f48e188d0b314c2fb8c4e8aeb029422381090d0e1a1438286bf076615d41415137a26e35aa28fc51f1a6144de91f8c3c89ef13dc27984c10ad1)))) (q (q (ReplayFast.packedGroup 6 0x16d42db898881a73f74197409f8cde1afc71f40778b6e092438483b680a719cc10a81a905460a4c15482ab01820474069807700a6024a03bc1d700ee15a2029c5bb05b20bc40b8809f00a606a410a82a305260aa415580c1023a034c09a812f073e038429683c309ce139484a845d0a6246a42b443c3846601441e180cd0aaa10a457c857f8b1e1b0a2aac959142609942cc85548a5b05c429684df09ba15a48d490948aab153c8ae89588a9f03342149046878708cc02889b723ea249a070c2d905460a4c15582f1073e16ec0b88f2d055203841a7845d06aa14c42b491a90a821544773806309ce137c78783c30b9a153c2bf80cd05061554361841d0b1f19fc075457f923617e44d34555819a0a0c360875d0aaa24d44f4856d84e63ef22aac4290c66358a2a7c9cb13da27ac4d289e71c7e05b43628e8088bb10ec22e854f0aaa3b422a7c2d90c3e15a42bf86fc88bb0d3c16c83ed1d42415c8ea85e708ba0da21e1c5bb0c423af42c2439f8b7605c42bc86210c3e15548d483bf08490e3e2ea8688817f0334344409f80a606a410a82d905460a4c15482ab0182047406982f1026a088c09785bb02e20e7c2a8855700ee02fc2c3838f0a9e24644838913059a16d40b6809323520f0c48b842504ce18cc04f90168a9f09940b885bb0aae161c03b855104460f0c04980512352109404f8e65132225cc4b182450ce23f6a212cf0f069e42521e1c56300ee168426d84e508723a841bb911101250e3e2c385570aa215044ad8909130625ac4bf85d502da16d41c7902507861cbc4c08e8109b625f21c7c2730b92260205fc1a905460a4c15482ab01820474069839f00ee155c2a88541025e0e3c71485cd017e256c484896b12fe1094139826f1302139c4b344258b6a05b4812872f097a3a042b6897d0786136c4c040bf9c5217342ab8551023a030409782ab0552163c05f896112e2244c13283c31322136c27384e5131a25a44c281690e610f0e16790a90b8d02fe15482ab0b1e085471485cd0a9e155c2a882f1023a030416c812f052616ec0b881a71fd20064009809304be014404f80c309ce109413280bf0ce219e435e87650502171c16683c2884b16d41118919120e240c48b8e3f059a05b413391a6878725cc27384e50e0d0e3e149811d073e15542ab81350b7605c430b846307860e3c903407780ee3a821e1c11d026a0e7c2aa84630c2e153c2ab81a905b20a8c14982a90556030406982f10b7605c421c84251d4201dc1bb8e870b0a0f0c7f4825e884b14c4750439f80a606a410a82d905460a4c15482ab01820474069812f23aa187c220857f0af217342f384251232242448185950ad2146429881d720ce0da422e890f01263e1c1d6839f1219109616c861f0bce17342bc857f23aa110402981a9042a0a8c14982a90556030408e80d30ee6256c4c185690a3214b429881d720ce25f41b4859108ba25e40498f87073e0eb44bb439f884a0e7a3b9c21505b20a8c15481a905260aac060811d01a6475430f85e70ce61dcc220896b0ad214c41b4845d0eff15bc4b7470784ca25944b6870712e1163e2cc85950b1e263c26d89948ee70b6430f85e70b9a47540d4821505460a4c15482ab0182047406982650ad214c40eb836908ba024c0288773017e178c051895c8ee719c434fc2cd2025014e15182a90556030408e8135025e014c488895f13161a7c4bd46fd9f0e0eb234fc30d24c21a9a186c26522b5014e09a80c105560a8c34f86fd061a014c4f08a0d04ca165457c8311a2be0652186c0c10dfa03340d482a305260aa4155811d01a6038409a812f12aa175457c86c30cfe0c342988cf101d617dc676430d85b23a8482b91d50bce11041b4868908ba02944a7405381821bf406681a9042a0b64151829305520aac08e80d301c20bc409a812f0b7602843b980531d42475430f84410b9a1a22029ccf119c633ac0b880770a620ddc6748c1319da0c341888fad0bee281c0298b9519c2064c84a4773819a10ec03b853106d6338c6748c1319da33940158aed01251bf615182ab0182047409a812f0df91a7e0d4821505460a4c15482ab018204740708135025e182c172839508721a7c37ec923134626d4132915b0d4e1af47208673133d1a7e11180cd0d3e2554352c42b19d51a7e6758ce319e22acc21589e50c7a09942cd877f032a1a9435382071c020812069c0e1026a085416c812f05ca0d5c21d86fd23aa187c2bc85cd2316034c3f787d9115603349348cea81a711041ab843b05ea03843b1926b03b224742138e690fee1ec43c187e70b2a09948ad8d3319d6342c32680d3040a1dcc34f90930bf524763f587b91217033481747638f5e3b8c3e687e104ca3f6c72c915a8dfb0d5c1ae8f0681830474060423f803a3b1a060c2ab052608541518763018208fc4ed89af13f6088413280a122b61a9c356864b016e014433989cd048a27dc2a8856903ae024a339c2150aae07042b442458b6a398211fc0c105560aa414982a30dfa136c27384e50ce6091411f80a11342265c4d489ab0e630154518467389ca139c26d8215026a0b6448589bb12ea27744ea89d313ae09bc21480550b2202fc33886730e4a1cc439f85410c3e173451c85fa921724ac48e890b0b3216544fa491d84ca24744f7492b84ca26f448ece5d22cd242e132870782d6) (q (ReplayFast.packedGroup 6 0xb2e3bf85fb0a32073c40587fd104a1afc2b184df09d2135c36586d50e6221a4165886110d620c48ac8591090218cc3f484410926217c38e84571c72217418e80a5076d1cc60e7880b104a1ff439888f91207233431588ca8e63202c0e785fb104a1afc26f81710b761cc2405c77f0bf614640e7830105fa1ffc40986fd0ee618dc2ac880f100e202c2b184e509b643148ac880110121f9422084570b2212044028493063a029438e8e39076d0b2e434886d0596219a47cc6350c5e233c29788c89063073c43588690c4e18cc43690c510bd20961b2835709ce138c29a45fb8bf61f240e087fd86ca0d5c29d84df1cc51f261b280210f630a5c3c1c2ab03491dc61b2835709ce138c29c45fb85f6008400a85fb101e05c4297852b02ba2bf42ff45fb839e204c40785630bf620443138633102a201c16c861f0c4643142e685eb0882115c3f287fd100a029409680bf0f9117ee40788130a320d941ab84d309b6202c29e88090902164424987210ee20aa414987c90ffa17542fd84290856201c1ec88028f0318d431b88a88eff0d9401081c103411dce409862b10291d7609a87a68e7f16ec2ef8ee08e630d941ab85ff038214f2383c129057d0b3616688248dfb1be4409415989c6056236ac6d511791be63ff863510211b5645d863510c51b2e42c887f0c6a2202362c8c9118218bc43346bf9186230431a88668d430bec3508bd08d3f1a7c45346ad8f5604ac45546a185f60bf46db83371b591a7e461863311811a0e464862f118119ce464862b118519be02a87c285430a840d24649853605622e1cfed10b50ff60ec905080f70d5c00a807d055201ea10ec357002a44e20e7c1cf0c920bf4337821d0b860ff46668cd101162e4c01491210c8a05dc24691bf1965192617e81cf0cde08742e183fd1821170e51a808b18e20ccc63643fd843a0ff462282fd043a0ff463680430b860d942e2d0510a5b076488b43fd8b8a010c0e7808b0b860d941fe924717910ff62e2866f0b860ff42968d0d064700a4891817902f600a458583070612010c78e918f1ebe414437786f30b6a1cfc0ef8e030db21954191872f1e5237c22e1cd8d0cde073c10e8c7101162fac01482fd1ba20d9432486650cce1b4c32a8309213612340bb85c28c93491470445c3843a46fc63843fd80d614b4686866f039e0d5c17e85c300a23d6404986650cce380c33686d30caa1b74377838516ae37445aa8d8d07fa451c6f145c38a5a343410e866f039e17143b38e030dde452c5f5808b18e114b610e866f039e005417e808f012231c451a8b7d1822170c0148309091a3eac62242f5a4221a3c0be421d9a5a19bc64c85c51e3e039c10e839500de2ba4575835706020bd467890f108fe1dd217ac66f039e0d8c1ab801f01be460c080811f1a76496c821846f0aa90876199802b20dd073e17d81cf1b7619cc17a8d0d1af606343cc80151e86137410e41cf8c920bd46868673035e005429681cf184d14b617a8d0d06ae00547fb82f51a1a192433981af033e320478c82fd1a1a06bc6368c1100862a3c010801516fa00a43cc85c3060e0c242968c45091a17340c6815f1dc21a0c3c545c385fa31b41b1835d24be1b5463f452d9a1a31140c6878b091e0bf429687a909ca1e9a296ca89151a170c47c875b14f614b2341c5af0b461e6c3d488f920a109f6062827c8c930bd468682fd0c9231c40d78f191469192617a8d0d06ae00547fb42f59a5a19cc17a86831751171617e8d2285eb0bf4691866f005219cc3cc878105ea00f43d386451e3a44847af906f09ca1bbc37986f902f616d424085970f521b6432a86490b8a41c485b87590eb6028c3928a7b0e02100c39f467385f60bf43398a351b6a0cdc5eb4683869e1e62339c015003639da250c2ff094237fa337c2fb1a31192e1b583a5219d17e628682870382494c0d245e9850e070483a45e7821e3ba22f1c02906723a6a2bad0990ecd155669a84731a5d14c673f8d128a5b30446368b7d1d0a45ba22ec5b907d5116e24f836d062d0f0e0d58a3703c20004350439f867e3db21c7ce910e1a11d42fb92151ec90cbe0a481b9031d0b3641986351061090e0ca86ad0d52192c36582430175038605082c91ca9034e1378fbc818309942ca8e78816f0c745ed409f82e216ec16c82f100a60d7c366845b0bd2187c2a880d3023a490422082a905560d6474e8417026a030409782a303520cbc028808b013e02dc07089231252249449084291a4a347460f831d1f42247c1a58d1281c3033467580e1129e10a44a840e1819a0b3c05280bf0baa15d44aa40b7816e03841c780cd1336269c16680b922c219c21c7cceb19e211d467440e19346279406680a1071d02de05b80e1059a15bc4d982459ff20c32070c56f133902de13282cf019a02840848683016d027e02985e924821b34220845b025e0aa4151809f12d61dfc483409f85b2014c2f4861f0aa20474060812f05560aa4151809f12c225fc4c9891304ca175434f845c813f030416682a900a61b3422d82d90bd2187c2a880e1026a0474111812f05560a8c0b6839f048a246448780a5013e04bc15482a31212014c366845b026a098c2968904848b0f0c122826f12ce14b62748e8e848b091422ec6710bc50f0e0508265048a3eca1cfc95d1206256c0518fb4865f08540df809281c3) (ReplayFast.packedGroup 6 0x3bac2bf46a18d4208f417d859d15821cfa40cc36306ae10ec1ec843c8d43060407386a1003e01841ab82bb1cae460c74e86ac8d4308f40c080e706c60d5c18082fb05fe007c2d18e4301c615fc21d86a08f9f230c31b88a68be73b5451f457f847a06040738357147e3b5448343d187a23c2211ec18101ce01840e78365004201ec35f87cf10d221ac313863310da217c3c6823d0bd649040d081bf120d08f60c080610f9e073c03d886b10d2189c436823d05f61afc68a85f70be60d94010857f0fd22424418457f908e03342bf82828ff70f6c3da47cf8302039c1ab80152272060407381cf00f614e43a6878d120d1f2e1b2802112111e361b1801f01c6116406f474d920618d431788ce8df304c43cb45db8b76177c0b88ee080f701ec0c080e706ae0bec00a85db0302039c1b1801f20d11ab617d86a181ce0d5c00a85dba27223e20b0c7f3019a214203dc30105f60bfc562807a82b3008400a815902c1162610681a0892f229c31c88c087270c0417f839287a30f44456862f11510f4631c863111990a6e4648631114d060614d80fd03010abe09587a88537060414d836500c20abc24b886a855f0bec0e7823d0bb6073c11e86ad05f617c403083010042005417f82fd055e21a435f85b10c4e16243198d1510da217c2fb86a1236a1be43a684ab099e09c47218863108e05ac18e885d24da0f443f490e30f691a8627481930d422162157c2af0bf7008400a84db09ce46d2157c06110cd0a6e0c082af053606e42fd46ad85f60bf46d885f71b59192618e83cf112d0a6e14d85fb847a073c17d85db9a2a17dc6b9429b86ca008400a864906ca008400a85db09c60a6c0b045db839e18d42f8806106ca008435f85db12050abe1b282af0302125e15a82a180420a82157c2af092e06022edc1a106ca008492085eb0349125e0e785fb0d590abe0c085db092e0abc3c647b38b420eb23c6c2fb19e91d7618082fb0eb90abe3448021002a0abc3c6815e892f176c0108015092e1a240ae878d89ce230a344c4db1185125e0c0823d06020bec34484970ebb167c25a468986ca008414d44978bb622d41b28021108616646f986ab0e42230c0d08553117a120424b45db830208f41b280210b3a18242f282b5034906060c087cd0eba1f7c2dc82290b463b8456e8a3e83031d743ef868900c21f4411e82fb05fe09840c087e10b3a0eb4304905d0faa17943f1859b032a1f3c2ed86a683031a2411e81cf05f606023aec68900c21f4411e81cf0c6a18e431787e10fb21f8c82e8e070b4e16a43e387d50f9a2a5c3d787d902621e1a344c0610fa2073c18082ff0d121d743ef862f0fc61f742dd83928ebb01843e8868906020bfc2dc87dd072705c41c94689839e0d8c1ab843b0fc210f431a83d90fbd165631688c08a9f229c3ee88c910a21fcc3df80cd01421124344420f86c616848c5407b95820e4a030c06100f6083c09487a6841f0d9401088bb0f020d8c00f820f01be04743d3407b80c20d8c00f82a305520a4c155883f0fba038c42888c30b2a083c03d811d025e04d43f987bf114e09942a7420f8fba0d8c1ab82fb11f21d7421d41819a2617dc68a4061903213942738061030206fc3c64061802a006c030812f00c506063c68819041e008426d801509ce0a8c0af82ab09a613940c080930f15060604981808f1b08f440c85b909ca139c3c0817106c60d5c18082fb002a006c00f82f3120a1fec40b878d0252047409781350f96037c3d9806300aa2dbc5ca80e90eea2f4240cc23d02e2242c3c0882505e6241440c81350f19241617d8365004200544828eff0522450240cc2ef0f02073c18082fb05fe007c40f88190f9618b43198823104216ec8278393230623e23c0c357002a1e02486c0a114e1242e107823d05f634540e782a305520a4c1558569121604d409087a90f0e1eac3ca87930f1217dc13380cd1fc5242e14982ab06ca008440889098aae069a22cc4591cad241e17d847f11f1241689d8c3691f314c460c48bb852e0692412c3650042490a408c811104a22b431388aa904b18b431988ce9023232c46686291151202e14881a48ffb1fbc3ec884d12161eea0c0c7ab0f261e643d0816b03011e06040812900f91dfe2d383ac83030bec17e82630b2a35bc6b88337030108f60e082fb047a05dc67a8021002a3df22a9c30105fa154c6fa474d90b21d3427086be8ee31d3435f84e110f91d3626e84db0d9519be33788808e631a0c467863111551a0e31b862b115917ee31b8639119514e63c088cb0c7222aa299c2b10e99124e00a801b1c910b2e28c86990bfd08f6165823d0b720bec56085fe847b08f4165877f039e0c0417e84930a6638dc2ac82e109da413c22088c104da18e44538e0708ae1fcc44c80a50e020f5c4464533892608f4165877f0a32073c18082fd0a6605c42b18df50a72204445d84e910fe17fc17d82fd0b7e2cc418e889a8a7309b431788b7117e162c24090d08a670d941ab853911f22302249c23d0596073c2958683059614cc25183650602008417f8e43034908f6165877f0bf6073c1b2835705fe1ffc3988771047a16ec71b85df0a7241ec73d423d90d2146443688670c5a14ac27484d710be218442c88630b161204249871d0e3e1c943ad858b0b8e08f413991090f6a0c741e8885c8e6317ec165852f10cd))) (q (q (ReplayFast.packedGroup 6 0xc740b5910b14762f74397860f0d7509260b880e10c16060c1f383d9079e221426d824909ce200a124c7b90042005400d82fd02ee01540af8063177a0c74269888a844321d41ec886e824f073c314817101c2182c030830510ea134c27388791002060c41b8127079e21c2093c26300c20c142c885cf0716049c3268194830716e41b283630b463b8414885ee824f12042d985770442088c41b829110910386305802300c2073c29983d910ce216c26d83e310c20c1442c402380c2073c17280230c1618ac299874d0ce60f8c1ec84db00f7220403bc891060a22d2011c023119e073c03d82e5119609b403b88b50b16049c8dd80e0824f008c46781cf00f614e417288cb04da01dc45a81270d960f3444e858b0b62431416e87f710aa0b2411180a50d62073c35f818309d21bf2093c8cb00c2073c18288911f7a1d643b287251c72038486287f705ba215409383c71139049e2d880a5221a073c18082fd02ca133436a816d063a0b341db844122b1038635f85410aae154416686d502da3a0203bc249039e0b9403d8023119e1afc26786d50a72232c13680e1024e1bf40c186cb05c2155c9208623218a17ac22084570fee215444e82c904460c7405280768493073c172807b0046233c46581270dfa0b341368b5104da1a3c34b86bd0eca171c18082ff0ad6161c6fe823d9c8621520c1c6bf02d605a436a85530599049e0e784df0d7d038603d81cf05ca137435f407b80461a240118061039e22d403d87cf07c6220418283d9112101ee01188cf09a622f445a806106020bfc27384e51026220418288910b42390c42a816b0b6a0b1411183e10f8609ac02a83c9113a028c7288a468047073c18082fd0c6e01ec130802301c21f6439887cf0ab2490426d88a30af22284273880704d205ac27288750d060f843dd8055146220ec13c85fb04750386011807b04c201841ec80e1024e0f8c2a982af079e0b842ab9241218a188c2e685eb08820f9c273818305160b24124880311161ee4442823d109509261828809115e1ef444b884f047b09a40b580a3063a088c03b4183900221bc43b87b710e2212443c826902d6164c05185b70716088c1628e10824f038403082c1024d03860e782e506020bfc271859f09a20f9c26d8673111a203c3df88b9079e390c13485b502d62264428838b0146088c16282490e120ed418e8770804701ec13081cf00c2008c0c183d9058e038433983e309b60aba070c06106ca0d741e78459218a08f42e683e707c6038426884db0ab903862a080e110fa2004437887710e221242a885930716088c1edd18710f10386160855107b60c144168809115e1ef444b80e1109d0f6e414880311161ee4442884b01c307fc2da805501460382163c3e309ce15fc43e42af910622dc18288928307073c31b82fd0e621f3c415926d112a139c0e787cf100e09a40b481ff09a6136c27288a3114221d4341831d07c244243dd872f0d2e060a011c07b04c2073c31b80230f9e20ac3f784e7100e07fc0e787cf0e620c0417f84d309ca228c43a85b50d060f842d087bb1c86028402a884d01c3088c7e7402380f6008c13081cf06020bfc339882f0fe60f641e782c7111a22642db82af1162138c2cf880f07ce390c134816903fe1efc428822301c21b22157c061060a049e1f1887c804701ec13080610042005400d801f07c6049c3e984db00460c141ec87d485171fc418287ea824f04ac3c8812b0f1201ec13083e3024e04ac3cc87850142139c3c5805502d207fc7274261839e18d43ef82af0a71082e10585510aae1b540b682cc841705940e786bf06020bf426686d502da05ac16686fd05c2082c0fb423d85c637e203dc07b047a073c31a853908fe06041e3884107b6226c3e080a3018108f607381cf0e9a16ec17286bf02e218d4030836306ae10f4447842b043a307c67d84a11a62034468581ab0372207a03dc0e70042005440c807b047a0a2c13084e109ca13ac0af888d085633ea130c23d01ce206403d81cf05ca018435085af09a6136c35685f70bea10ac41c888b111209848ad8481239a1aaa356d0b9183d16be17e888d10fa10ac2d78d1c8d43039c03d81cf0c6e005400d86a110fa21d427383e700c51a860e78637002a006c2bf806307ce1a0e03081cf0f9e221c26d85f3860a22822bfc06109c6139c160c8b1060a2232145c23d01ce01ec17e828b24d210ac074888d1126134c272878d079e222c4378ce7063a2212145c0e710320b9403082fd1a3a0b040d48fa11a4908f6073881900f616e40e7863700c20d941ab835d05fa08a42d18a3f1dc23bac11e828b1a3a15fc3e784e709ca124c43a85af866a2e822bfc2fd1a3a28fc0308021002a006c1f387691a4a2e84199911f02ee3e5a145c5b90bee10ac074888d19da136c6ff423d86ae039c2f985b9045228fc0e78c1f0bee1284611418185f60bfc2d783ac80f70f641074061847a01ec0c080e710320a2c03082bb050e1ab2299c73110da21ac314885e85370a6c433428b86ca0084299828b039e1a84412823d0ce6139c3b984d309ca0bec00a801b05fa233c44088bd0c6222ac1f383cf00c619bc71e889c8517073c350882506ca0d8c11e85b90452168c77085ef0d060a2c2bf4825847a16e411485a31dc21a840c080e700c2073c1b2835706ba21b4435862910be) (ReplayFast.packedGroup 6 0x20da125c0b302e216940e7873f110618bc070c13510b102de070888e81671e9c249824b01661e6c3d38171016e169c39f851f0afa073a125c3d905c1038643f8305116502ce1ca806101c2124c12c83e7049602ca12cc0e1092609ac1e7825904960e5428f8061039e1e7c15783050c5e21fa12cc493016e0bfc17e85df04b1092e28f81cf04961e9c05b85a5099509ae07083950f4e124c17083f081c3147c24983e307ca0384135826d0f81038605b80e10a6616943cf45338a3e1e9c0e785330c5e137445945338f4e05c405b873f09ba22da266c5a50b5220f2070c7a702e202dc07087a9099a14cc39f44cd839e147c31787ac81c31ea42cb80e0863b0c745ec4229845216a42c244b58c72073a249c493039d128618082fb0a5612d2249c493099a1e5c250879c892f125c43344cd816e1674266879c8a6716a43c9451f89261e5a266c4930f2e02dc31887a70997176c3d644a18c721ea224ec85d088a21b216cc2d91029124e3e480b688b3165445344298b3a1cfa20fc2fb05fe0f86219877e876f169c39f4311866a2f9a186ce390dcd0b8603084db07c602ca16cc2d908921f9216cc441088a02c440242cf883e1ada166c30105fe08a42d640b185fe0bf405883c484e709cc13588688047008c02e886a817b017405e88ce8593111c44f42c786ce38ea162c50d0bd10aa601490d8852b166c0ca427b8b76314a0a5c49d029509e62568f0a84c711e43a7426186da40c2105c37b099501762f8805c83df15940f7419986663e5a0bfc199215d059601490de82b32fc40bf413389f643e2096d1450c0903ae1ad900881830be48eb40b780ba1eaa059c79f0f320c143cd40af8be6221a02ec0bd00460d8c1ab82fd0182017443680af10be219c269886301d61ed405987d1027610ec214926d10ba139c27284930ffe216402a80b68167008c060805d01fa02ca075c4db10c201841f0885b060a0fa442c40b390ce136c430806101d6216c18284e510b102be011805d0416017401180c107b2216c2c983cf10ba01841b183570fa210f421586f910b60e2c17e87b51a3a0e6c37f83e30cf2216419a80b880bb03041b1835700ba0f640968135087a02cc057858108fa38a2059c0bd0f5902be177812d003e0f6400a8133026a048413d85b90042006c1e780b304be05940ac8795015e0a8c51f81850a7e1e9a0acc36500420a4c84482dc815f007c1b180df015e1f9c3e68839019a1a92057c223003e0d8c06f815904c210ac3dc87eb015e2212130cceb019a1e220acc2230f8e1ebc3eb80af859e0994050830d0b6e383a02ec2ef05e6056402e80af05524832057c171114e1f742148ad480bb017405782a90182083c14984db05e602f41b28021034e07042728061226a0aba0acc36306ae049607e843a815f03041798781015d03ae17d82ff0f6502be26d8e63017a0d941b1835700420694148829504c2056421d87e3115a208c214913680bb0d941b18357004201740d2829508760d94010880b06ca0d5c29d80c102b21d74107881d0fba22c4934851e80bb03041b1835705260aa421d820f01d6017400f836301c6229c42881250fb901762dc80150036046c08e80af09d60172092c88d1cd21fca075c0c10552083c1b18357087602f446485b901d617247708617114e1f7493485551a4903ae3d380c1017a232431182a90546083c1b183570876008c030835d023a04bc231876307a616ba060c1cf018218cc05e8023024a21b442f80eb049311f472b40eb839e03043198023024a217c075811f0f2d03ae0118125039e0304319885f01d6082e095879681d7008c3f488470baa073c319885f0fa20a0c06686c10d8619fc075842b10b61fec1678223017a008c43681cf0d7e082c8604125839e030431980bd0042005400d801f024a039c12488110d3e453c16c811d025e1fbc3dd8261109a088c2ea82cf15f21ff436084412182475482c8557114605b44154249839e18cc0928121026a04cc3d387890f5a1e1412482610f29092605082d90f4e088c2ea82cf050602fc36084412182475482c85570f4205b43c84125824a04b409a8786824b008400a801b003e1f64094914e8183008c1b2802110d20304151880a8183008c434884104920304092830d0f8104960e7869f1152008c43480bd119a0d8c1ab801f023604943fa80df0fbe10ec21482611cce214a130c36500420982060c1cf004621a405e88cd04921a7c1b280210d4e1af406087c1023604943fa87df15f2214c130c5eb0526049e92081a0818302f446682fd0182028405187f524da226a060c0c1108102f601181cf0c1602f440881270c4e21a4124c1350f51060e1888282824f182c0e780bd004621ac40881350f55038672f8fbc817b182c07080bd0452060a05ec1cf024e09241ec888d00c220fc1e783e307ce226443e87bf0582099427184d1101e22e402a831d017909264618629114d049e27284db024e22d4305806106c6005400d835d05fa220418288910492134c27383e1079222ac45e881300c619bc44e8461088a0c745ee412789b6073c314812711420f9c26d83e310ee005400d82fd0f7a134c27388af00c6202402a86491739049e27281cf0c52182c2d98363002a006c1ae82fd024e0884124888707c20f243dd84e7112a1184269880700c6028c451805504de)) (q (ReplayFast.packedGroup 6 0x47c0b040b182e21f72031c09104b2016c0598063039e1b1402a82b70422087404940af9126223c317885a8123073c115806304b2016c059836500421b1404882110b11024602d822b00c60964362801b01220d5c00a8081003602c40594091833a14bc048409f81660d8c00f811f01bd02462b484d515c1018e2dc859d1dc1016e059805b026a016c2ef80910b7608a40318249056d018e02d812b0165016e00d806309d602cc02d809f012202bc1098266815f02cc1ab8015012603e404040638122018c2ef801b01660054057859d0e7e18240cf90c303f202c61a78092815f02442dd85df0452018c87b80af013e0d94180802105fa083427740af86020bec309409f8496024603180b3012208442b4829f0f95024603185df003602442ce8609056a0f741f18436812316ec2ef822904662302031c5bb059501561a7801b8582019c07080b305fa006c031847d07ce0f6408f83cf0522015426d828b055e0b8422782cc80ab0bf4070806707b211f41488a3506ca0d7413584d109c6156c46487bf101e183402a8ba680c7019c2ce85b9052a3b842f282fd01c2006c1078a350b9a02cc0318091053604bc08e854e8123038417e8291146a083c03380b309ce136c2698091023a0b241e4828b055e11240574091812204ec1ea82c8812302cc08c80b101221eec44a884d1146201c456805504de16dc0518a4704460b440b58e5081230bf423982d9093a18c43e2889f117e015418e406380ce0384059836306ba29a423383c9023a0a6c26d809e8037019c00a801b0192018c27384e3012202dc033409180ce005400d80c900c6139c1b2835d09b2156c05980910b3a16e414a8ee10bca008417f8189039e0a6c0538f02852b019c07082fd033e0a5406481f902e2094c1288365002a006c1ae806309b2156c90f42c1841e019c03b859d0b72038417e85df0e7e08a4128819f052a413c0fc80c9088211f490682ab02e20bf409d926d11321efc2b7883e841f019c03b859d01c202cc00a801b05fa04a4091812b039e083c27184db00c60a6c14a873e841f073c059812b022e048c094806700ee16740708363002a006c1ae82fd041e018c14a873f08ce0a4416483c9013f02bc04f85c2841f073c033859d01c20d8c1ae84e705361cfc128904f08c60f24160407780460d8c00f80b30252047406f813500ba02f43fb88ab0fc20d8c1ab843b00ce0c0417f820f00ee22447218e6910a901de03380e10b3a167c03b429185220ccc19c8bdc85230c446e540b787b209aa04fc631055d019e04f80b3039e019c3628135083d019e05b809f017a16940e780e101660d5c17d82fd0a56128426f83ad07a20f8476a84290262019c14880d11c6a0ce460e44298166005400d8aef01250f8615a82b321ed0f6e3f187df0c5e1f421d6c2ab054e43da1c9c1e1017f00ac7d840b7813e02dc1ed83e0816f02cc09a80b3025e02dc05f85a705f60bfc1d68f37017e027c0e78393083f116446443e187a2073a1edc0b7083e02fa1dbc6c5039d0b261db88ad05921fe21dbc3b70fde11143f643b78892113c44a42e1916e225c22787f0859b0c1444240bf813e02f205bc09f017a038404f82af016e0d9401080bf0f62170a05fc62f039d027e04f80bf04410a5633b89b8813f027c05f812685230a4419a833317d10a465ef83391b9908860598135004502fe17d82ff04420f8405f809f04d70b04070422184420b9404f8267892e073a110c5bb0bbe08a404f822104ce20fa114c30105fe08a2133c0bf013e038413383b70581099e133857b0456027c1b28021039e1e0c13540bf813e16ec05f85df059a0884119c233107d09ae12885df05f60bfc24b86211c0e115c22087e910ba0294380885b08660eb2110c09f118108362ac81a0824f1a7c0e740bf80ba230c04fc5bb016605c4110812f039e0174135820d0f86027c4218291059a21542e68135023a04a445587f70fc202840668283017e1b0c238858e813f02cc0b8820d013e0d9401082310bd6049a118c2310166027c383426b84420174059812f04d61f0c46588b50ada1d6c35482951ef6210a14ac0b3013e0d94010880a84d702cc110809f04970d940108e37034108860b880e100461cfc1db820d0b5202dc2e18221046620e2110c0e104da161c18284cd0b8e1d6c3548294841b169439f40e190fa05c410680e10442092c214802284970384106885910ea12d443f422190b221d44418631039d083607080b3041a0884097887d02e21cfc2d3859d07e9088610680e110ea0c0417f888310fa05c40e7862d10fe16e42ce85850bca0d94010878281c3038443e420d80ba2202070c0e11002088443f8271039e0174440824b10ee162c2e387610d260834135852f0ad213cc2a888830c5e0aac42c426b90fe200440b88f5104e154c279420d816608341088827249e205a110c801016605c4236830105fe16e41f384db079e088402e87b710ee21c42cb888104de028c2db838b0b3a1cfc2c288830b9a1794424822305a2096442c826b041a209c0b491a71bf909ae02e88810b7205c42ff805d110216e40b8830105fe16742c285e51092088c2e684db10ee15a42a084d307b5096609a80b281c30384273887e81c302cc02e8881049621dc070858b00ba22040e7817104da18bc2e388830eb61cfc35485a91be6) (ReplayFast.packedGroup 6 0x33fc04b83850dde380c7ac8cf2812f33d40698d0080a72e6c80c8ba48007000c6488053012e010c0478e2106b6071c1b2409780a6000c04b80650199025e02182a7061a34ca029ccfb0007000c1b18053011e38841ad8c850086084a029cce3190a069c0219051227a33ba001c00306c600cc17c806d017a00a402981c722963d7c89081430c8a1bc42da816b044e025c09982a080a70be410781291912014c08c4365a322414205ec363017a01945bf40bd86c6010c17c914b20a202f4378436386c6338464380530e1611d46814363972e0356016808b2235000e07180031f8e01945d240bd817a0a82001c0e300062e5c016808b01aa035e7c48d3081ab022c23e8f8b069e23b423a8d3e8007000c5bf808b1f863252001c003174603541ba8d3681ab022c016807d038634da001c0d500a60414001925b06ea11cc6f440d5972a00b40458f8919d9000e92f804305f2014c0828f8d1dca101492d86650cce19f436e9085210216d42438bf71f96039c06a80d70006089c2ee83070612165c374435d805200f478e912120de191437786f302f6165c36c865520e21bec85b430188ea0c0208cc1190e1504a61c286ef0db241c47af86f30caa00a48c49121014605ec0944357a082412a0f8c46d1e61060e014803d066e0e14828864520de060c37781f124b50d4e6bc831fa3963b5218ec2fd1ebd0c462898f40861b44f482840cd971600a406643018bee18f217fcc7b1f0e2dda17ec029066e44840b5812e842308444e140f7882203da17dc50d03823b4a07bc0f705890bd61b9840b04e10b861b9851304b1038601480e085b3069c27d8333070a1bdc3a291fb0052463c16442d183660a1c88e423fa32a3202072ce151c1204040ec823f01c90b361be827104963872165c5b50b6e0c7a164c043070a1bbc8288e0303063852160c01120350ace2608508855f182c46942ad86fa427470c823c854f342c0d38c90854b35ac0d38caa854301b480f429b8a021ada14ac37d04950a4614481a4821311d488240a589f6010c03582f9070a083c82890d70de21bbc0f280c11c061b641fd8e1506420294084428b8b7a16e42794283820207647a94015802a38b2056c015015909ce00a910084e30054767426b802a3aaa133c0150bc1096600a904c849700548004249802a386a11ec01506d108ce01884ad1d5d08c606c86190bdd08a63779112844b0d4c39b91948443181c11081a91f41088612086f1229508760e990ea842b12dc2b0421387fa3d22107d125070908360f0905083cf452c7ce86ee839f40b48254053820a014a0d3c767205a452a0ced2671ee5065636c865520e2015c1a48f208313484433841839ebe05b419b91210cae09bc17a410982121a1c38283b283030cdc322906f22963d7c89084810b2e1bcc0b58655207e09bc154416188061ba20afc3ed09ca0fba0a1c03d066e0be478e91210c8a1bc40bb848d028504be322906f0b2e3e4a066c0cd224104a63968644824f0e0c08cc4751a19038e014833722964484322906f1ebe1bbc379859709021b6432a849520e20aa439180a304de478a070c337229619148378f5f0dde1bcc2cb84810db2195424a907105521c74051830c81bb3e6c32240d383860982066c1772386191205ec4f9248902de1be8b4a816708941138640816304140748fd6815f16ac77e409f872a4442048c4fb1e8901ee208917c80ef1a740f34067802a3c14926862080c701a4388909280c30a1c077805d81ba069a02dc0270ca101560798c9c800f13ec003852280470cdc71a401b8b7e117200ac061002a006c011405388de496a010c0291d15007e1c28b3720dd006e02e801b002a007c46583dd002a01da00fc01500361704033801f09d20f7c40987c30042137445a80d30eb61aa40c08015102622d42c58271032a210a010c01b074e170400a836300420d5c21d82a51086007c18082ff039e20447218230803f170400f802180360f641eb8066803702cc09a801a803f0054093401b8036005401081268037006c00a805d112202cc1b1830105fe007c1108129023a435445587e101be1fdc2138ceb0b92033411e402180360054059836300a6085402e802109b6139403d402180ba00541b2835700ce232c27484dd0a7a15a42ab8813112220cc410858d0eed006e05e80158036016c03180150122073a00ac2ad043a018c02d801b0166073c00a812f07d20f4200ac1cf00c6016c00d8363004200541ae809f08ce04ec02a841f09d613841e982c9054e057c67e405580360154031805b013e04ec05982150125027e0e780b3023a024614d84e507a1018e031801b07c60ac400d805b00c6027c0578091054e0eda048c01f002a0a9c059836300420f8c26e81cf07b613a40ae829d01c6047c04880b70c5e02c442940b790ae02c60668ce0815f018c00d83e507ae0a9c02d886d0f6a216c1f18273079a217405182a710d202cc380844f023e1fa204fc2b300c7018c15a83650541018e00d83e500b6096403183d70faa1f343d7859b237a1aa43ad83e30fbe0f6c806406380360f5c03185e50b9a096402d80b307c6073c057809f023e024204fc09f10d220d442387b50b1a0a0c8af91bc813f24cc04f862f108a2a5c3e2409f9082214c2cd818281231fd43f4862f0ff1018e04f80b30122018c0b880b11562))))) (q (q (q (ReplayFast.packedGroup 6 0x814176917519fd0bb61768b971f0e32bc6c887671c061bbc8ca8d9e85db0c4c643420585060814156ce89172d081606081ab1956089465940c189f606ac03480430ece078484786650cd644ac90e865b1d220304351838700ea47142ec8205229a18a42c882ec84c313ec001831b180a48ec3b381e10cd6380c89586a30dde08141c3863118c108fe3b38e030dde08fa04bc70d0861017604b805d1915025e04b805d04c232241a4836b074a0c5401290fb093612a42468e8922ea0ab465742b386920e9487d849b095211fc00d8f1101fa3b5a156d0ef1d2a06ac141865f08da1cec00d85270be210d45108f1084c3017404b826105fe065a130c05d012e0bfc655830f0d320d2413084751b36367c5908fa9093e116c283856317c20db420a801307520acc1564261860209841c3430f80ba025c17f8cab0602444c130c6f10cb601cc0d4826119fd0c060138b9685ff328c17f81ab069232ac04f8cb285ff2e5c141c337024f009c8f9409780ba000c600405d80ba049c04b4227800630620f8c37108fe181c07e8f910a69050e2398c60824f3a2467a409780ba084c679809706262e6a04bc36b074a45d487d8349091a12a424d8315004a33fc02181ab1d2a43bc236865f0cb2006c39d8e030a4e021c2f8922121d9017667d8cf3024e025c02e8cf50286065a0d1c4750519050e0d5834d013e068c0ec8e09028619920d1c34d0356027c0d1846d069a032479b851314663a1c0bf8d3a81af106c06b41a383560e1c37881438cb601d40748d9b2416354202ec097024e050c114805d1aee010c7018e151f1a04045a18d4280bb11bc02181ab070e1bc4377921d0cb6380c0ec851300ea38547c680e70202350c143805c8287050c0cbcf8719fd050e1a681ab013e340a04bc1270006025c6238c4b028631341be80031f0e0d340188a61157a0324924847d0d0a343423a83870dee1bbc38a8e0305063854305861b0c2e040431d81f1060217041df849b1e1e13da0a1c0031f0e0d340188a61157a010c92486852226046437780e71c06021c70a8f8d1d0e076408081431855025e04b819682ff0df41a680310086032423e901506020d6430b88d308c20404088811302fe0ebc2128e150b96199c1fa86dd061e47e419241978006307a04bc127032e025c34c80430006068c23a83870dde380c36c80871c2a0764080822718ba316c283856301920d3c1be847d1ea6157425b84c1064a0ebc13dc46307e6172413d422780a23e1c018834d05fe29fc23e80c924923a1c1b440978d32010c035854100060be404b833122261bc437790871c0613e40438e151f1a0764080822718ba2d0c61642279f0e29fc1138c32834731847c38c80812f11bc1fc804300d60e0c1ab86f10dde1c3470186d9010e421484081db012e121c1d8856b0ba212f421687271cda0e720cbc1270346065a141c0431c061b6404382831c29068e19883650a26010c00183ad08ea0e1c3778e03010e076461b809f0352296c61f80c908fa28cc74381a305120c0204fc475070e1bc4552838f091a027a1d6c003184d0da67a9861706010d96198804300d6000c17c91130de21bbc38690871c0613e40438e151f1a076408083651db6039c52b8a5b186e30a4743814286cb444c3778e031c2a0404021808703b23e3417c806b0de2421c27c8331000631845458a8f186a089e74380ef0287017414780d900620c54888835902863cd20f8c35908263cd43a54197870a1bbc7018e150db2420437b87150de21c340938003075e040452b8a5b186e00c41a685130192311423a8197187e0df423e925508c5065e2fb83af16b6113c1ca863b0b820fc2093cb97032e049c0738f22824f065c0138337044e000c0498127062636ac6d18261035207c2093c3370626049c0138337008601ac17c86f10dde1bcc32d8e030166195457a843e86c7009c19b804300d60be478e8f5f20421bbc37985b51c0602cc46e4313804e0cdc88f8f1d20421bbc0fd9096832f089c0018093066e000c6208c370ac6065a186c0c5060303647b541f19d863a5c32d81f0844f089c5cb42e982123432166c0d906250a9e0018b66844f0cdc109802723e633ca109c0031829050e04e80de8267023c0768f7680070354066800306660cdc5cd411987f211bc77b911281cb0dbc07c8fca81af0a3c072408d851e179a001c0f30005014e28787748007000c07d83732052000c0298abb19e5014e0018ff5000603ec1b9841d00a63b541ae8cf480a7000c07d8f2506e6001e76a8b968007035c001811906de014c6758007011a342a003ce2b15a62b5c56a808b1c4606a4073836f070a1bbc3a5834d091a12a424d8a151922001c33d8d33059a34ba06bc0030232022c01a805301ad04660018f5b00a6342c5d0803d19f63244828820d03b23b7c69940038006344c029c1191eb6014a08cc053000633d4081c08f2231034e0478fc2819b03e437a40bd81f23f1204bce030db2382484281db090e12f439486e280a7014c00180971f5e341204bc003012e3ebc64540978006010c1068faf061a345a029cc8701aa010c17c8053172e025c107905103c2338a04bc04305f233cc78e8ce1156a2ae437886f70dde41447af82a10e2a380c0ef81db090e13fc70a90c9097a040c397872b0d761dec68182e90c2a0c02029c00300a6) (q (ReplayFast.packedGroup 6 0x5fc0d3c003066600ac8f98c888333032423f804701fa0bbc09d418fa32a34620c1cf1f000505fe02e823306023454097c05d032604ba0aec23300b9011e0c9802f069e03243b49095008e0bc411b827c825f0174017800302920662061c513032600bc1978eff222e0a1479681f30185035e7569050814b074c76940978c321582011c5b30b6e414a001c00300ba417c011400385da008c2a0812f014a000c19983228007025c23f8023025e02948a586ef1c06385408083330db242041d78f27008641440ec805d0006035c064834f03260b0471881299826041461040d7875e04040498b770ed6395c77d40a5844e0ab404bc0a5000604bc04b80230a82035c52e8a5f0306311a06bc003014a025c19b80230a8204a460c40a5825e025c011805d006e1d44256834915be0c5c1d183a9066e063a04bc12f004601740018097014a31648a586ef1c063ab470440a5812e04bc001802300ba144c052833318c246543778e030a5a3822052c05d0046144c02185c4812f008c02e8751025e010c0018037095a0d2456f831707460ea41ad809714f229dc5ba858502fe31cc63c847301ae0e1a04bc0a500ba12b41a48037000605245b3819302ba025c613418f86b60d54021805d070a414437781d90db23bec8428e430429029602e92270469025e0d4809e808b0e5c8c340238006309414d831b00ba000c0228023012e0cc419b8f171e3238d204bc1a709f60e1437b874523f61bcc32a86ef0db2380c37886d303f201740018fdf08fe3c64052803d20e20ebc0c790511c2a0b6404b81d90202316c7518f48831f1b6483883af1ebe12ec25c800305f2293c602802921fe46243229121072a165c1c580b504de028c0af817d0d1e38e43278e550dce173430882c30806187c46240a5870a1bbc36c8e0300ba000c17c82a516ca0c8403590511c2a0ebc32381d90202112c7a48ea316ed008e14d8045034e000c78c818f004608fc0528c0905b23162052c003014a2ff211fc00316ea02945b241a78006063c62e8f1901c62de20c7ce4700b9011614d805d00060be411f81a7055a0a9c0228c03188e01ac02183332296191c82886ef03b2380c36c8e152102040422583af189a11ec751846505ba3ad2022c05d03260ab40d384fb00060c741998c0514c629943b380c904c219943b481a91d22006402380451df2063c12f848d05de0a1429085f121790a9e0018023061a0a9c60182d9188d008e18d8022854f000c20e830d007a08341ae8c04834f01740018c4f181a069c7ef8c5c847f017400182f906360c3c1988337066608fc27d82a71c6a301462c8c47032601ac3b380c9040a19941608c5b0542460c61642a7861e0cdc11f800300ba12b41538193059e312c06487691df206a41128d0c859f0174001830f066e0cc411f82a7032612b41678c090ece0784335874523562b62167c05d061e0cdc11f82a7032612b401b84fb05f20c9403587670cca380c74886ef070e0b3c7dd91c4864b01742568193000603243b48ef903520894608423f800631d4627823f18190c3e001830f063a312c0528c02863b0e143778e0300061d9c5fe430f800630340218c4f041a3032186c00316ca15d45b642ad9fbe017214dc2ad0006146414d8c5f0602038c5bd43019efe0172156c2ad039301740e482ffa4620a7614e8a24855b0ab401e833700060a6c28c82ff041a305a17fc00301c63012156c05d1efe0a9a152c03900862bc45b2429ba44e0172133c50d04cd019e73580670ab5099e0e0910681af1bbc7018f8d01ae30c20cac39705350176001805d1829025e035833705f23d7c78e86ef1c061b647048e1520e2150c223844b2055017602e91e9032a025a0cbc197172d065602e83631529025e67a805d03f2067c04b8f19170606546568cab2416326c0748f22812f07e40cf8195054a0ab40d48097066e01a4133835709f23de467f4267961e142c6c8409783f2067c1568195054a0cdc28c81a9088201a418d8cab08de412c1ab82670de2147404b8c9a855b3aec152cf191705065615282ad004e0652152c3370559099e1799155212203bc143837f057a0adc13385a90c1102de2898e870aca0d240fc819f1d8211f41be80b70aba185c30d84c7061909b681a83868443380c8134195807a11fc87d83a5069212a424d801b1e223cfc0738ea70cb2065432e405d80ba33ca109c3330441017602e8212846b000c611412f80062ff202ec05d054a04bc17f8235054a0174199802b23e632bc7d081a91e3e415418e80e7091a2f1c5e08f8101d241dc5d54235854a017411a812f866600ac8f9812e846b0174199802b23e60a9417f806905f23c7c82a914b20de1bdc38a82350b2e0c04655842b084640ac24184950e3a1c7c282875b0bae18ec31e826d0b8d0c062138caa846b41bc2cb80511b2a109c21584232056120c24a871d0e46141432686790bba08d405c80c9069e24dc498829d12990bfe152805d06660884199802b23e632bc097c33322961bbc70186d91c1242140ed812e854b0174199802b22961bdc38a906f20aa3c7c034808305fe165c02e833305f20a941cb84270856108c81585010b6616c431d8b1e85ff069c199802b23e64084657906f072a41542468f1f01ce06a46e742ed8006305a02ec05d19e508168b5822880bb33d4109805d1a02) (ReplayFast.packedGroup 6 0x424407080e31f450a761328d1084e708148378adb0c89099612181ff182a18045cb424383fe33d210ecdc519822f548648d5883ff07fc02d821d144a38cc16d816f037a28942539114843303bc10c423587760c9a0ffc2ff043907be013802b179d079e23a84731b79075646d88eb03fe23920b0c9b11296280448689de80b7058402d82a5057d074e1af875483030d9c0c040af8b7e02ba0cec339156d061628b81e682cb0d0c73e415b80d61aca0acc34303dd055e132824282a30d0c582413f8686056200ad2190029029619f83aa80bb01ac15c405b82c2489c0b08f7f0ac605840e98751094e146434c8f8302ae141c84e904503aa08d4049805b0772054402e818502c611f40628111027d01762b1815a80b7158c0b084a700b60b0428380a503aa08d4049819d02ca017413941659ba22d245a28dd918da33346da8be302ca376a0cec56302c2087425381d31f06067426c829c833b158c283819c853b158c0b0815b894e074c10e829d02b50b2e631847518c90b26633847318c50b0615f917b0ac60dec28384c503390afe2b1821d02c10ab68978450854f01245574237809209841a2827482af141c84e85370c062a8a0a8c23d0c3611aa056c23702a2055c05642a5852e289214dc02900562d9a105c37b04163a0c13a4295852a323c01d8b9e852b3074647802b1a4e33a40588d24852343c4678428388de31fa13ec27d08e211d46d3427d9b5211cc6d242759fba0f0412f427391d623f4317890084c316fc8c0423d85c60b7c2af40df9f2a037a11ad05f02c1060e15f82bd04ea392a0b0c05b19ee05840eb85190d320dd47cf823506ea141c1be823d0826158c84e8182847f03cc6aa423586f6141c2b184c50ea9088619c864482c3058467c41f18032401a0b0c1f100b6141c0b0822118722ef42b1823522ea35ba11ac37106721b5a110c16106f6141c2b184c51ee639ac139416183e22e5c02d81611afe32ac6fd91e703b235cc3b78339213105860b08c1482cb009c2378339219a43743778221224505860b0805b19ed05860b0816507f211bc1bd8dfb23ce13140ec8ca51ee608d43b74165a3ce45ec6ba41618672058482586ef1c0637ec0ec876f190d05868bd80830a321a645898b11195a05948fe81611a9500f61b6803d08360b320c3d0070096061a11ac60b0cd2380c38986ef08a2412c1d783311ed9061e7ee81870b9648ba117d1951b69089e082846f1ec507c67c5906503e108560ec8fb6842703a4872906c83e7041411741f18ac607cc28385190d320d3c064847f1e6e07c20f9c05b1a36016c7c385190d32306c6b78aff1afe07cc83681611a8907ce32d86f1232a3612056c0ad04bd079e0e08290839307642b041a788363c520b0c1c1212205820c1c2951cf63e020c0c35f0d9a157a0bfcad1159a1612060c68b241e088432c407782261d2202dc05b000634449138cf880b701dc06085630a0e000c0bf8b9f066a33e425381bd144a43ac7c1805b02ee44520bfc00302db3dfc67c407780ee07540018cf882c307040708f8101c7106420d8e7a81c303bc16240c18006323a03bc0031839017672b8a24807b12bc11e400380ba00f4256800300ee009c19b8037163901de01e80e1018201748568ba1007a0174723803d01c20cc402e803702c212b418b835b00060304071807682c300f4070833100ba12b423487510182289c514812f95ba0362071c2f901c6197c32c865b0e761bc45d38b9900c60e1a071cb99035601d40748b5281c303840718215008603045d3820d1731038e1c282150dde380c70481d91d4a0172070c05d1c8e00f203bc03d018201749138ba4807b04bc19b80e1007a01da070c0e1025d01de03b8c8a81c30cdc855403d870a000c7618027007a0cdc03482f90dde1bcc70186d901661954165907880ef04bc07080e305b201da071c0e1025e000c06882831911038609780e10006009c189818081c3000c0718213025e107455380e082bb129c17d412f825e05740b080031f4206a48f48f1f01ce010c19980c100d20be48a580770dde08347018bcb1c12385432381d9019e2d3c5ca4077800600ac199914b20de415437785971c061b647048e15210a0b4c0b68f931d0247cc03b416182ba079c02e415d80060ccc060816123d200ac0ae8b8e82c3038c109800281c7000c0718183066e009c0b0817f16662cd40d38dbf05060b220d3c1c901c6060c0b0817f00060c4c6d1417f82fe000c8f48b2b165248fc7d0417f8626000a0b0c16103f2000c071818302fe009c19b8ac3157e0b220b0c00301c6060c0f9817f0182069c0b0417f866e000c013804300d20be478f817f044e1b6405982cb247d060e0c180e301822e6c0018f1f044e380c70a8101018240ec5ca91ed00b9089e19980030da21bbc87e842720c5038e64580e3066606bc001421581822dfa0f9cf23000505768f98b8481c7030400180e302ba069e5cd82831a0905760d380e382ba038c0b0c0030a6201742588d1481c7057400180e30106060c070c03d000600ac199806905f20e1483790551ebe1bbc2cb85b505fa120436c80e102c20c820c1c0c11741038e02e8003018203a40718ba509622e520bfd0a1084e3a620aec18300063c8c097cb9b01833c640ae812f1a0a04bc0f9817f0006030402e8ac1158a030c68b41f39916))) (q (q (ReplayFast.packedGroup 6 0x39c409f8c6d09862c0209fc0030582348c1058d40826b0414678412b8356311208fc14701e2104404d914500062e440088b211b0a3c3c153411983262c8a027c25504a6013c135408b8006347a02ac0551a7d017e15f82ea80ab01d402f8dc3023e34ec696805f00ea054c04583f922261bbc0b08149037611bc90980550f4a229440d81350256219476a820106b6203409f8fd280ab0fe488986ef02c2046409f8cc1236601520b0ce0300062f340b0803b02b6021c89e8db2823305240dd91130dde380c1fc8a9b09f206840ec808700762e6a045c08b0f4a046208fc05f00ea047c6524161800632ea08fcd2d0006017c03a8db51a76444c37783f902b61bac70180751b920fe423785131c4e13141bd81d90ab6021c30580390559017e08f805f1a5a054c0328cd917e604c601481d70672470489141198f4608140dd8f5d11c6039c28e8118823f34b469d811f02a6017c00181310066484c0dd814901f23b5489f831f06aa0d6c78082db191a0d0c09f8e8302e63f74195413187f20bdc88986ef1536056c27c91130dde380c0018edd03b2021c6af8039007603cc5d790071771047e0a9806500bf34b408f805f000635fc5e08cab067200ec91690511cea364a02fc11f1a5a054c001805f1bb1047e16e8d2d1a76054c07c91130de21b4c176846f05ee0d0c5e485e3067243fc43d88ef140a261c1ca842b040a04c408f8a0b0a36058415889c485db000c5de8ca7044e473a16ec0d502a50b0e0a481bb1daa0c7c1ad8f011fa60b6c0b984f4827f0d0c09f819102ad084e17b82131eb1055e76f81f50415054e696815700ea054c148c0031a1d054e6968d3b02ae0a44015800302a63a520f7c2130ecd055e0ab82dd187a0b740ab82c303de34ec1fc91130dde0bb48328c8285db056c60042dd857e0b0a0abc2dd058607bc69d81ab00563a54810846f06620afc832815685bb0b0c0f78d3b00ea0b7462c83f922261bbc602815b20ca317a16ec1ef1a7601d46bd8dc3035601a423783f922263a5400292591a2e322c16ccead24390b0e0f78d3b00ea0ddc16182d901260b741768c3c85b30b0c0f780751a76318416c846f1b850b6674a802717750b0e0f7807506ee34ec16c809305ba0bb45ba8c09067248b401d82c318ed0bb63d182f7040a13e423783f924b2320c26281d31e790b760d5802b0fb62fdc74a42d980ea318404981fe83df07bc03a8d3b05b235c48328c3b059e42d432c8d8707f232a40ad8d2a85b30afc0f742d585ba056a0f7c0751a76024c6388dbb03de43bc32c82d917d60fe403482d51c060bdc668876f1536076427c8e271bc90b66701806917ca333c16c876f1cea3782175c0031bb901d603a8d3e85bb1d5c226901080eb033403a42078006306a03acd3b1a5a0b7410380750523000c6364207868201d4622415799560b046c9407580ea05560018d2282a711bc6ec4075835600c47a382a702ee0bac1c386f10dee196c3518075040e340c0648e8902a6047c8f6829082a7271c4a9815502a6283c4f1859902ad0bae744834b08de41946f582c119b10b7616e8c451a5a000c69182dd1a5a34ec5d4833d03561df4013865f1d2a1cec23682eb06d63fec1d2864b001e006c24690071fe2149c5b185f1014a10d2175c0271d2a11bc6ca42dd9a5a34ec16e800318da00dc7fd8c7915be09e41ca835b085e3d0414842dd9a5a34ec00182dd17c6009c8f98e95066211bc78b8dd885bb2ea401b8ffb004e3a542378d3485b3380c16a8f59199d0b5627d87a522d508f62ae823d1c990b3e0d58c3a833b0d0c262922f09da05dc246819c859b06ac3ed42c5858232b2161ce7520a10b061e1817703c206ac592848d09e212dc56c87410e8e196c336876c857f00bc15cc193054d019e262837b0a26019a132c1e115b105ae6ba8339178500fe0d584fb03c22c941e18e170eae1d9c808914d0a9205ac885803f05aa1a320ffc1ab03fd088680882138cda01720ffc1b911c5075e0148220834f0e1c0b7c6f70dde1d143758350820f0ce474c40e3820e349c08380e3034e075c1328e8d0c1a016c7e3816f08e2361a0d3ce8d0572041c0d381ff1951069e28c81ff0d3230ec6c38b07034e084c6a342b9820e07fc6b84265820e038c68441d784ca041e74681d703fe32b415c805b03fe041c0eb8d99057e3e2c1609195070a0ce45f642c18dde380c7ac8ba2857f36f48ca86ef1c063d647c58bd28573038c0ff81d71ad909a686d8f5883af09a43068473020e07fc071805b057205be1ba8fc303ae05bc3a98a11139204d40fe89fe82df0dd47e181d701f21d4c50889c913a204d41b089ff02de08044e042b981c607fc679426983fe0a92083ce8d020d090e07e816588fe0592083c1ff0486041c28c8699187e363c589802b08ea441407481a71a95041e28c869903fe090c239810718022a64655802b220a03a40d38c9a820f038c0ff82a50c1a11cc02d8107070e1bdc37787450dd633cc0f0800308e633dc1a28350820f024c47b89010c4618948ea9159218a0b0c0cd88e911d6239446b88db03aa088c13482eb03c6041c57a8e2e854b016c68041a78382069a071c0d301c5037619c80dc853b3dd4761426580b634aa071ceb91e320a7413280e2834f03bc0d34295a192073638b8e44834f069c16240e3839a07e40cf829515a2) (ReplayFast.packedGroup 6 0x31205fcd17017e027a03cc37b200e0d0c0078e83010201e41ad81588187417c05640bf81f23dc2056c0031add02a6168836700c1029e07781b3169d027e67a819f18322e6c0a49185038a0bcc0c68ac5013e47f47538ce501ce3d048f682871db20af415b836703d202b40a2409f8cb61bc40c7401da43207042868267050e069400e814d029e07dc053825b049a0b7c2fc920506b2180c294853c808f0484662402f800602a200ac015069a3e1c04f8171019200bc0c98769095a3fac1458ef91fca1d2c02382b105320d641ad85690ea208c2054cc6718ca301c634804918d500be01780a88063000c632402f802a00c404f802f054d01961bc824a805f135c26f8eb106aa3d2a00ac015005e04347bf8d66802b0054017806519e50056017810d01aa03241a780bf06e2181c07e847f08763cdc1af8014817f0d3c686805b05ee055462580031892403c6268c0300d6314406182050a8a041405f8c2a82ab343402d802b0236403c13e834f220a342c07480bf19c5043606a802f0006027c0868d06827f068c68640d59a1200be06a809f005e3dfc2b4402f81aa00bc04f81711d4a07d4064847f069e3cdc023411d81e20a3c08cd0731f4d0356017834f01aa046404f80c908fe3cdc0b882430239035683280a9828e33e2017c0d5005d012688983f902b61bba017c0a9005e0a4402480c90ed233d2061c473034d00be0618f7f005e33ea061c0c3023104866ea90ef0cb2380c32f87450d462cec09f8dd4818702a4001802f0a8241945a080c31afd00be01780a90242016c0aa8bfd068e05820b6c475050505866138c2508ea46540f0816f201e30820aac02f040e02a2090c09f0ad200bc0549065040d00be0178f7f02420d1c017805b0152321c8078d0308ea4654680819919f904860178f7f023b051c054402f823a00bc0c982a7024202a20a9c1ab00ce01ca090c0031a46048468f411d8152027c0868146823315a404f410da0ca15a2054c0d501523072072c1cd1f6d02a60b680a8817f2d0c0708267021a0d7c0b991268153027c2b490651a5202fc64740678cbe019c32c409f81523e1c04f40a9813e02a408e900f01c502a604f8f7f028e33e47bf809f8152027c15f8cfe817311d42398de6815302a404f808a815334a404fc0a9046602a40728cf301720474054834b013e30040018c39201e41940b0409f81523a241a580b9023a33ec0d5809e81730b3c08e80a901920d2c744811912962714692834b00a217dc50582b505560a7c4c389fd13e60b9c05c8c1d0ce203a435e827e823302a408c8e891a49046608e82cf015217dc064830300a20cec37086790dbe1af402880b9125a255c15a82ab053e24544a4894305ce3074074827e815303540a9815501520324017811902350556679815382a6055401780c901520464045415582a602a408e834f01164194657900f02aa0e1c6cb81991b3905562398d9682a7054c0aa80a9023a30140018c55201e0d1462d8473070e419462f819983c205ba0aac0a90006054c0648155194a00bc08c8cba82ab03240aa802f02320a420aac34f05820a448328d7882a7054c054811d01920d3c0aa804920ca1da4600900f02c330fc621847303c2069a0aac153040e02a20a9c11d015200ac78680c9069e054c024900f20ca1da41628d9882a70474054802b1e1a000c0908153198a331c54e8a9f194e0664089804682a70d3c06481ab015242d432c8e0300060474090802b051a0b042368f3702a600bc3b481930072021408080c301fa066403a848d2361030e59e80c31bad054e0548147800633da090c02b1f5902a668480d50151047e0dc80fd082247b414382191e8204b428a812101d502a6647811f019202a467c411f9a52307405fcd111a3633e40d5811f1d5a02fa09fcb3f027d0476696811d201e055209fc03f1bad04d617c81ee825713ec91a411f9a56346c64783931a21047608e804901921da4681411d803e34b40018f7f1b09046e0018d06803f007c68640898b7a0cb203ac30b2169019e35187451c0600fa00fc01f00ea346202ac1ab186d00b620281050441007e00f8cdf1a5a007c016800300aa02241b98bf91bba48b40338dee811334b400f802d0006024c5fc8ddd245a37bc2628b0b067200a418490ff0b2e48b402f91c911f5017e0148088805b007c696805f1b3e007e02a801f157632cc02a801f06e603ec76a8055003e34b4016800306e636140338bc9245a368208ad0c91a9d00b600f802d2292015200fc01f1a5a04545c982cd1821045600f8d2d196600bc00182b91999035e0018c06815300bc08c401f9a5a007c054809303fe2df419c922d0076035c64140a9803e34b4017800301920464691401f9a5a34ec02a801f0126047407e847f025633c4471810511ae02a417282a302360a4c155901d11ce234447488ff03be0912054c0a90282045485d819b03a904760958eb702022f2414e8c44803f047c095800300d60bdc09a801f11c6266408e813e803f03f409a80c908fe04ac001814705ca0bbc17882930556407421c81d903c20e541d083a71dce007c1988f3724563bc43ba8fe906aa08dc69141478256000c03582f7027f04fc2f88cf1080a412469190651a8104fe23f80fd1ce6093c09a80c9000610e41ca83a7003e08ec19882bb1e6e08ac142828922c6)) (q (ReplayFast.packedGroup 6 0x1400d80d1006200a419c82f7000631ac5338a6b180e0e14035906f0de2191c91f8e9121c1006e00280d1184a0014068801b067213ec1c286ef0de6195405f83390052191424681b11f4a0bdc8028c2107f22a6c5fe40bf89f60ce41c286f70e8a47ec3778e030de23a440148645091e124483782f714ea3024035803b00be008491f8df1010e191c137852505a602840f185d323a1006e00280d1188600a419c82f709f60e1461e8c0114aa296483786f100d648fc74886b708421492002c01b1a0a05d4002409786f61b3c19f839f0a22131425687511fd6012c1e383c907960364279816305ae025a002c01b000a342a00dc0bf00362e6a05fc01b017e027a061c00317bd02fe00d8005174246345cb401b803600147ad8f2f1a25006e00d80bf1c3e030a05fc01b033e02fc001905f19ed047623c91328037067c002801b1916344c08e812081d71044078809b01d5047623f8003031e0cc467a8d0f15ba2b9456280fd08fe28bc738905a81d705240d881eb01e211fc572824701d6068408e81e90b0a08e412f414582b20542096c343200a11f41de8f61009a3be426884ab07220faa090cc59180a000c62a8a6502a2316c53282f3036604b461690c91c061bbc0a183868237000c634401b800a067c00d811b032604840018144824304840aa80270076102c23c8ed701ce3a9c7eb86590202380c8f2876f03b20e941b58ff3002343ec1a4801082ab000c0aa4121800604840cc8e471b05004625483150022004c5638f030bca39ba0ccc4fb081611e41a48ed71e9a039c39e86611d4d04860018c6b09f6000c536803b06d643ec1a483a5091a12a47f983150022004c56381211cdd064e0018d1c8237046c00d418f85e644b201ec21f1819006e002801b007a05d60cf82b282df000c6339177185e432470186ef070e0b24636403d8006431a00dc005033e00f40cf816f1ff6003c19e864b074a0dac00d41218be217942908f031ece1cd2052cc250c960dac1d28ffb001e0cf423f91770112123427d80a5086a17c429087350e76380c37b8f1b024105be648816f1c8e363a0b7c17508e60e1c3778e0302dd05d67238d9482df146486480a719d502262df8088803703f423f801b0eea3ce424440a9887a23641308f10807b00f47c28d3101fa02a42368d5b074a3fec19e864b00363ce40078489145d02a61c386ef1c0633b469b90c9192900f601e9177014d00f60d982870a1a069400c803d01c20d7c1304005800a02a45cc411b833e0322046c0ed011902a600280a9023504262898108827f402c05e40a9815200146824119839e4322054c005019a02a2084c46f07f2046411440a9815204fc084819f0192009c0b74109827e04220b7cd5301d20ba209fc46f182e009c88280e919c502a6054816f0212009c36780190a2604fc0d490f482df05bc1fc846f06f6144c367833f073e131400b800f00723a0c1d78175023232220bac19f0cb23a9c76180e703523e9c83b8f6882df300c88986ef00760fe4237837b0a260e7c262814f875e046670186eb010e11440ec91b68153024c054819f019204646b691f704f1046623783f90232009c1c391050de21bbc073865b1c063b0c0d49077169e09e40ec876f194504666018c51189e01ac92c85690f4904260cf80c9189902a6913801c800b02a4002809f80062e72002c0a9013e067c00280bf174d00167ad8004801700e48744005800a002a01ec33d007900160028b97038a12b40c68ef921d100167c281091c8e2ed45c180051745042620e8f85014f03bc17981b3050e042415b85a9014d0016034846f222602dc37780052106424c5db40b7870e1bc432d90b11729029e3048517023100f6286828701c206941af814f0079002e5b2819f1f0a2de427d800b01922dda005c06b040a444c00586ef1c063e340438b6903b2029a054c09f016e3d6c054416186f2092c7418f6882b711bc6f641598b7a3d82086c46d2405042607791a281530564086819f02120cfc06480a9181606cc8898c110dee1d143788e910e1a13ec5ad81751e660e5424681d9063102a60cf80c909f60c6c01d80a9044a46540d686f10dee1bbc34d8e910e8a380c3948175010e078c88485470c1a391c61f40a998fe00ec88986ef1c060214043810103b202a409041098212391c64341099c8e340c01d80270212465407486ef1c061dbc04281d9020202a46704159821a067c7c280c902b2303463d803b222606cc3778e032192021c61981d901de2d3a0accf851a6e009c7c2846f2226441437886ef01d2196c7018ec3035233b4013910501ce2a8464a40c9867e0de487483bd08fa3a0c02680c90226499413a41559f0a31a20a2ce47194d04367238146816f027c08680b71c8e3402088c46f07f2008a064c37908fa43a41de8f3b001e3a8c92a40b7a0be05140648027000600ec05b8d8122aa02c46a240b7869215940cf837d08fa07b428990a5016e2d2c088823d08be032e065909e828b3d6c0cf8003017e306a090cc7f219230d2086c09f192e000c0648c8c81ab417c61c40c9833e02fe1bd833d1d06159426285111cd6061a04fcb9b017e027c0cf808f01a6042c0e580f9001e004c36d835506b6345427d82f30006322c01d9185034207640f4808720a219ac70183310e8a1bbc2a48387096e11b419581411662) (ReplayFast.packedGroup 6 0x2da01fd0ef1d2a197c32c873b0d461d1470180630196290c01f40d396ca2e3c5c5812b170102f60018339245a02f46648127180d02f619c81f90a8246ba011c02300062e7406980bd246e009400780ff0c0e0dd417d8e8d091a133c322833106560cb41af9142817b008c5d080d3026e02f4009802301e62ab40ec813f16fe357c5ca413f80462e8a09bc13f01a5048e085900482430cc438d810b8386041a072c1c1020d03760b991c681a7016c0118ba701a6008c28c869901fa037450e816481bb034c30380dd0662034c07e807903f2146434c805b0382041c044816481bb00ac1c28e5b2041034e0118b6700f2034c01581f90046016c00e80dd17da2e2c5d981e117ee03945f9401d89620072069c0d3066207e402d81c10e36041e2868019009a06947e8917081a70e14378865b0056008c90580d3175641b45e040dd97ee02da069c50d1e8203745ca40238046041c06980bd00660a92083c01b245a041c05e8033190d041e00d922d00462ff206ac1311b25034e02d8c248047006c01180d28107020c3ed40d380061f6c0418c8c8047008c0148339070a408437881a90c0e0902011c01b00b6008c3ed8c9701070ce41c2805f0dde07ec74f4023a45a324419c83850de2196c75386f70e2a1d14014906f03ae408491691fd00461a046424023884e108c1cb8597010601a428c82f701a603542d985b1004607f431f8b6081ab032c28086b70a9615242ec84810dc9034e2cb82f708460652065c5b30b6a153203cc0790036027a03cc0d5003600140cf80cb01e6042c00781cb01f21b6c1aa807906620ca41958261011e4464179871b0992034c1b0821b09ae085a069d163018a04da03cc1cb01f2023c88c8f2f01a603cc5d2810700f22e9a083c1071781045e2398bfa81c711f408b812304f61192065c0d500360014065812116cd03768588ba08197035400d8005033e037419880cb0606159c0718ba881973d3c1bc8e83077a11f40659208826709b45c5412181a22e9208dc3030662051471a4119a2f62e72083c2f7041e2e52075c0030d022dc206ec1af16cd035e01c814e81ab2e6400dc0d5083a006c00280290672075c83783850b2e1bbc7018c890076463c02f80211be241440b4826f02fa1a3c34892111cda15cc1cd40d581aa006c0028c89026233ca06ac01b182e006c68680d504fa001406b8b291656037408340d78036343406a827d000a035c866815500d200a419c82f7020e433437886ef0de6196c3698e030caa41ac18484230d6e146c65c8b2f165a41e206bc0050672000c034801b1a1a035413e802905ee016c041810720de43341c0910503520e641cb86f10dde039c2118fef1c061adc04980eb068632d459380d681d7120c28c88f10b66175c37240dda47e32da06ac01b182e006c00280d516562ca419c83850dde380c65b80d78042409c02f40d58036343423a80050006006c86686f10cb647f4683868119c500f61be83791995006e00d8f2f000a0ce40d7803d003600140cf80d50606056406b8c0f0006387c60340d7981613ec529833905ee000c1c28c0718021bbc8b480eb17fd035601e800501aa0c0c2b380e3184d0356001803d0036001406b80dd01aa31aa06ec01b000a0ce40cf847f02420d0c5408c7d150a320c23988ed140a48fc10840d78672150408c811b18f611fc1a18c810c1a11cc14a8a091ec630cc31291fe807b001419c81af0266006c06e803d01ad0376099801b000a067c06e821f14fe059a0aad1b90de1037608d856706e200a406e4133800a03440018155180e04cc70f8c0e82ab0014001813301a2006c0cf815520be2a1c6358167823a11e41319005077a0d0c17181011fba434c2e5926282ab000c0688c431c3e30e2099c00501a20ce41c286f30caa04646008003180e075c2468029067206c47d29004823313ec19c83850dee1d148fd86ef1c0600ec02f8021231e41446f880a104de07940f18e0c8037006c82f8118824313141bd85650686067474182350b92440c0c3411980062d3200dc1210036001408c813300520ce46438c93031a470c74d4133867200a4001838503ae1bcc2468c8d190e195480281c71f490466090801b000a0ce40b38155023204cc6ce8fc101da063a099c17502330ce471281331a6e0464676417581a601ac014833905ee2c546cb8b1704e50556047815515c605d419c8133031f34e408c8cee82eb055400183391b062c6c1a1817482cf067c0b380d3000602fc68f4167811e000c0aa818f038e38841ad8d2115ce06340b3418f800602fc6c1415580d600a419c82f709f60e14323906f231e1bc437b84211d221d148e291fb247d0486090801b000a0554669833919ae063c0698cd4831f0bdc27d838519561bbc099916919410556002801b011e05541a1911906722c345848175a47e06d446f4121800a048400d4167829604b2090c12102ab000c66281311afd0486802800f0215006e0028339035e000c00d8e1f1835006e0028339035e30940028339003606bc103401b800a0ce40d7801b000a307c181812102aa0566606856701c630420aac03b00d600a419c82f7070a1914837805f0042463c37886ef07320e5c1378e0302ce37c4043800d05a602840f180bb0ce2395404c822714f904865fe80bf80520ce4837802100630e5405a90368037)))) (q (q (ReplayFast.packedGroup 6 0x144c80384c51c1600e401f80868083006c0168007000600245ce837b0a26401c26280190072414401fc1d91edd00f68bd8006805b001c00180090231001e0048007174d008e0048bf68043008c0048ba4803700245bf400d813e00260048b0b21fe0e5401d8339000e00b40108385016a1bbc70180871be20764080800d003603ec01f847f027603d483082571e7200f4207840d1c5206042b084d302be1354055403f81f60ce41c286ef1c0637c4080803b010e076401080b5161643fc1ca847f027603d421c8297007a07c4763403d86720e143778e03026204546cc401b801a006c004802d03f2024c0108339070a1bbc7018df1020202d4041847f027203c4094400d8036002401d8339005a0e143778e03010e07646f8805f02f605e4010918f010600a458583090006001c01f804100b2018c01e848f001901060208c64807f0ce41c286ef1c0637c4080803b010e077c0ec805f02f605e40bb8021231e020c0148b0b061200fc02c8063091e00348f8848d1dbe363c58790c90686131480386951a9213cc00b80ed0b92037a006c02106720e143778e031be2028401d80870de2017c0bd8179231e2c2c87f806b00520bdc1cb80bb0ce24844321800d013243240988b1080c7008419c83850dde380c6f880a10076021c8c790ff00520c242cb80bb0ce219d490887210ae2125202cc339070a1bbc7018df10076021c010918f01aa028419c80bb0ce248440888b5e807f02840ec803f00823a9461e404181420ce405d86712422044453e403f950a394a016c01b00120ce401d800320a2463c02f8021070a076c0bd86ef1c0637c405f802c807b3b7c6bf402d814202ec5648188801300b403480fb06e6001c19c80290036002401e8063000600fc02080fb08fe0e5412b90611e720d0c26290071c163a0c0e9803902e200a419c83850c8a1bcc24686550916016478881771fb101a600383390052006c0fc8009005a00f4049847f00d20d0c47691f3181611cc6084063996247cc55d8c0e807b000c0148339007a018c17a917b00d3000c8f98c0680c700f423f840b1d7e332c555815080833b54653403f80520ce4837402d8036002400180290672001c0168cd7198a32ac8f983850c8a3024379848d200e19540e88fa4805b000c6468007005a325c1bd802906720bdc1a184c5200e382c7b68e83046a00e401f8389221e0e0437786f3072e0e64246865500b205dc7e484f302e20f3c2e4887314063bb4059918709162ce201fc46f08ea3372016c00700063bbc64b400980463252003c009007e03ec1b98063000d002601f80f300f202dc020806900c60bdc004806d17da00b45d9406d866201e405b800303c201ac020806900c600fc18182f700922ed45ee805d0d6a19b40b584b7010e00cc0e880f9007223cc040404180f201b401f804124960e5405e8331000601a407d837300c6031c76a8bbc80db00fc02080fb06e6018c76a8b82808301a403c8063007e032c0f08003019e043c0768041066201b48f68bbc8083033c03c80cb0006078403480630d5e16d402086811475033e03c80cb000601a427d8063007e0bdc004833108fa031c5ed8baf07fe0a845de82210e8204043ab80f9055e3b52063c71b1ec200e425b8e171ffa0992004c07903c201ac034806305ee0e1410686470d5e1bc437780090b6a19f470180412022088c5218a2b019e031a065c06301962e0434080031711032e0318b8b00d20bdc8d986ef0265030e2a084730c1a15a44e740bd841a000483740b780c62dfa036cf610e3612dc0368ffd15b101b600b80391fc23b12034c023174a018e01f802300360ce4014906f072a48b464a806301f60dcc86583f708220bdc323806d1daa326a031c0f3000648b419c82f700c633141078c9e80c713ec19c8385005241bc1ca86f30caa1bbc91682f700c632848b4834319a6121438d80b5007242da031c2f7041e3212020c1e100d6000c17b8385041a191c35786f7000201043a2864520de1d5c248848f22120e347aa403f804601e40fc8093007e018c05b914500d2287408f8b6a80d310740158069017a45140118a49023e2f12034c02b00d203c4001802305ee2e3c5c48a1f144606ac27d90ef1d2a3aa432f865908da1d1484980750d02174c248848f171a100438c84430e663cac39381dd097d02de011807903f2024c01f806305ee02dc50c8b791436285c5b48b650186046c0168b7681870784036800305ee083432386af0002010420384090c8a442424891ac816f107401580b7018602f60d584fb21de3a54754865f0cb21d14701875708ee404205bc02b0006008c17b8a21171e2e245c084fb23e643bc198865922d205145c64063800607e42a08339245a018c05b91af180d02de8a2922d00520ce48f98aa9023e32ba031c339070a1bbc916800305ee018c5298c0714a230345ff84fb22d205446054063a45a00a419c91f3192900fe011807903f2024c05e8063007e2de45ba8b6501d601245bb403f80c6008c03c81f9012602f400182f7005602dc0f0803f0187008c5d240b797121a045c78b8b171a11bc74a4063804601e40fc8093017a000c03180c317b62dc40958bae80c701e401181f9012602f406981e100d60bdc14d806316f22dd45b4820f07fe357c19886b515262dda031c1e105ee00fc0118bef2046) (q (ReplayFast.packedGroup 6 0x348bd8c42805b00348bd800d005a0de4003800503f2002428c8343077a3d8474184c30ad206ec909803701c604b426c82c2806f06ec01988d500fa0d6c76e82db02e500b6006917b001a001c0028009005a0d0c01b802d000e345a01bc0c7194900b60068007000a07e41b7833f00ca0ef423e80c91f7e09440fb82c7146500360078007000a000c004802d001a00ac6038c6b00763d6413484fb041a19941988e911e9a0b2c636400d800e000c0068037157635ba01bcff5001b00b400380050006033465d8dad001a36ca016c02d08160df401b8ef5005500de170802d801e081c0038003005a32ec6d6803b006e076476f80ac806f001c00180871c061bbc117402d800600d47d7804f15fe495a00fcadf0ea20362007c007000a002403781ab004e01cc007802b0cbe1cec00f802d001243ec24685270be2356a00fc007000a00240d5802700e6197c39d806f0056007c01b836b21f60e9424691931fe500de0378007000a00240d5802700e61964701800f000614640238fad1bbe3d64666401f800e001400481ab004e01cc32f873b00de00ac1a4923908fa01bc015837d000e001400481ab004e01cc32c8e03001e000c00f80411682331474385130076021c6f881d9020235fc01b8adf1df640541d183a91c86234a020c007000a00240d5802700e6196470180031f5a333401d808703b23a946c2402d800e001400481ab00e6196c3788003005a001c00280091f5a3c346e9402d800637648898dda803f2cf47d68b46801f002400380050efa197c35181ab00560cfc020801f001e463425682791fd60d541ad8e83029600b436784c5073e012c1e484ed09e605c40bb816301b2080c30c81c8805b1df432d86f10cb2380c02a852d0edd003e3be865b0de206ac013802d0d9e003c7fd80591b1e3c346ca40598346444c6cd402d804e00b202accd72226336a00fc041000e00140fc80090efa196c378865f0e8a1cec0d580030a32150427d877904120e1c2c8806303ba015400f4041800e0014004877d0cb2380c0d580270056010402c827906b245ec02f828d021a37c202fcaab019101668bd8b190191010619f8009000e00143be865b0de2197c3a281ab09f61de41c3848d08da0de487483bd1ec2003c25b83171482151a016cd991e1a3682015c0070006343c0158007000a00240208c0500760164033833100be00b462f405f98b63184239838700be1bba016cc0500b200b2033c20d20a2317c0ec837b098a05248f0405980760164198917b018e317a02cc20d22f6317a020c009000e00143be86591c0606ac013802b00d244a41988041007e0162020c007000a00240338027008101a6033877d0cb2380c8bd8cc11be21dbc23e83bd02020764751911680cf1df432c8e031eb2322a031c1ab0ef21df432f873b041216443a286a300062b64101817900ab2934884401f8a8e18a400f402b800e000c6b7802b000e00140048055186e32946bc80270efa408432c833100bf380c01fd17b007d016665f8f0d198501066e28f0d1b9100f66e091131b8900ae00480070056001200fc569003d00ae61b8ca515f62bdc033877c8047079c6e140098012022c01192270012051a006c00d04d1008e00480070521003623a8db480130034004802322ea001c0ae8bba80470024011802b0966001c002805b170e2f545e88bd303c2357c2588bac80570de402d8007000a07e40de8a251c66041c16d80dc804700240cb8007177500365d280098012008c01a8ffb0012008c01a836f067e0c546fb849b1d92003434c802b007a0dec289839f1c1609c405785ed037e069201ec007000a325469e8f591c061bbc6c891131b2d00ae19f869902c1008e011800d80121a647e38007000a07e40e1805b02160dd4286800d01fe1ae430382fb0306133c26e84a309320a2419680af0151006e6528d751af235ec2398268801b001c7ea801b01e6344c003800500b600841c386ef1c0608747ac800c804311bc6e3401b800e00140fc805b02450026003800503f2008404980091a2a308c00d802b045a34f48c681f903c209a42368d970186367a015c01b005634c40138699007a0a341c3910503521bbc07380e91c061dbc0ec8b4f1aca2bcc04b8d4c807b02e40ad402b803600ec70b8e030dde34c48898d3680371a6406440098d32006c02d803b001200ac62f8a6518b6385c70186ef2226090c62c402b80b607e4072803d05f63a3407b83710c0e13742678089065a429c1d780411b8a35640158dc8808309a42368124807b009c02d81f90076007401e8dc51b8202c46ac403d804e00ec70b86650cb614c4038400980b607e4004402d98b6050c13440218d32008464a4023800e3452010c00d00370cfc91284a522e6003c00986950112061406c400d800e322a004c0e52009001e00d8003001a00240038021005a008c5ee919b070e1bbc701851301e63f3410a8bae805710140f94023800e401c007800d2292008603c802100060024011829b00562dc48cd8e948057006c0118021000e00ac1a1803e805701e400486651c06196c3778d5d070e2df42398b76804701e40fc8093000e0084001800d00120df4205847b1d7e03f401e8a3d16e200ac0d591f300ea2ef4182875115ba06e473888e0801b003401680070082006c01183870dde380c198803f86f6) (ReplayFast.packedGroup 6 0x19c04180270006007402980712416007a029c003003a07e40cf80d100f20324020805b00d619647018eb30ede37c41ff81d90202014c025405d804e00ec32986650e1d00760128073003a019c02e802700964944034405d9fbe01cc00e806700b601ac025805f011201e48648105080a0bdc14e866d00ba455c37681a90106039c27c847f1f1e3b4a00ec073003a1044033802700b645148bb80f108fe01e4037837100f610ec1d383a10bfa027c02f805b0a8209247c8869506fd01be04180d101490076034806f00b6019c0138541003a0292037c06f020203bc54880a680df019c02d8df10cd21c4c03183f92341018601390b10cba195432c8e030552409c789405b802e01b2005c76f010e3824005808080a70a1c8f5806080a33bcc3ba401f81d2012a00bc025002e017c0448add003d00fe00a80668017002c01f404585ee3d4200bc05b00f2020c00b80ad00b201d4014917b00820cd4022806501a2015487781ab018101168bd8041066a022402f805900520bdc2a0805300d20094028804b1dbe076470486650cce1b4c15086550dba0c2418384ff2136160c248804480a31d4423e808900be0df420b810f20fe03b42f3809b00ee119c1dc8e4302c612ac8df4017802e02b4014803b00a201cc03480ab0162015402581ab053a062c08081d90a260182028c0ad05ee01cc00b806907f2016403a80290076018c2388051009643240828ee50cca199c33484fd09fe1c3432a871316b6114c22a83970732183c32787330d8e19c438186c10502036c04a83b5066a0aa484590be80a303cc0324017815a02bc037805100e602ac049805503560a740808105009611fc0788411234a38c404d8e57002e02743b59007078902be0328abb004902b6057806680a711f41b980fb00a602b2057c0ab002902b61b982588157417c01240a9829a3ee2052c08300aa016403a8152814300b47ac802a800300046b0409f800205fa04cc00114dd025e0008c6e81170004539408980022b32042c00116e5020e0008d28810300045f3407d800236e203cc0011a2101d60008ace80e70004693406d800234aa034c0011a49019e0008b9e80cb000460e4063800234b202fc00115a101660008aca80ab0004684404d8002355a025c00119d101260008d46808f00045d840418002346a01fc00117b100f60008d7c807300046314037800235c2017c0011b1100b60008d68805700045df4025800233e2011c001187500860008d8a80370004581400f80022c1a006c00118ad00260008c8e800f00a47ac86650da6084c1fb9002800b07e400a40018002000e78c80148003001c000800d173500060108003045a00340008bf70006001c002800f001206ac00680c921d21a045108a45244228b401c80871c0a3d5a000c009000e0014006800f1d2a06ac1c3801b0dde380c00080030a26008c90e808503b20404030402386222e0a00dc007000a002400781ab0de2196c001800d172a3d5c5c582d91781000e001800d173a001c002800f001206ac011801b005a3fec32580250a05006e19e800d000e001400d80088047008c0068a4b019200aa016c023001a2fda015c11717e9008e0038005001e00240d5800d070e1bc4377865b1c0601cc0008ba71c2e2dfa007c00f0043003404f400f819a00340118b75045a003c066800d16ee2d94003800500122dec8ef86f70dde1d140104023801e03340068007000a2d945bb83f908de00240248b7b22261bbc289837b073e131406b86ce8043380c16a400fa2f60cfc0068007000a0024007801b8192031c510400f94960322006c00f003600ac010800d045a081a006c00f0036000c60d801b00560d24003800503f2024c01084c506f60e7c741800d095a3fac1e484ed02e2025a006c021003600ac007800d004630f41cf83af0d9e00e41bd84c50211008e00d800f1801003600d800d001e30fa010c01b005600340078007000a000c0048519004200bc0b78c068043006c003800503f2024c007802b00120cfc01082791fd60d541ad8e830296008c01684fb008e01ac01d8f59012209a40f0912b0cca12dc23684430d6e0cac193878f009a0f2c16b81f6805b006c0078c248047006c0158021231a00340078007000a302c63e8c7302da09a2010c01b00560084004800f001a30fc52b80a518010086007800d003630fc0108c3d0036003c0038005001201245fe4021801e310c00dc00d000e000c066801b1b5e32ec6da8473070e1bbc70190c9047d006e0668007000a07e41a1801b00660084262837b1c1608d455d81bb2426055c2e581911d9a09dc6458b5d007e0fd4701846d0ebd008600d80330376430c003800500360034066802d00760024010803704d201240114037800e00f43778e03043a021c07681d906a50086003800500360034066802d1b8a36f40108268805b00cc00381bb005a430c65e402d800e330465f8009000a07e428c91130dde2b740798c9d2366330465f85691986187430688c680370d0c066800d000e006c01b802d007e380c377838708e6346200dc00d019a001c00d8004806f001c652402d800e35d2006c00f000e0014004800d06f200b4015833f1d0645ec7b084c3006e3fac02080c7008f29440974041950604ba01bc00f005a0034015833f000e00140048037018e300201bc00f005a))) (q (q (ReplayFast.packedGroup 4 0x3ebc001802d1f6e19b40228078805b0204109807c804f03cc025401d810a403c01c4003800601540478003033e11f407c82f3039601fc09e814100be0d6c08980a90189000e00b806d003e00740fc801700060cc47b084b7012204840414003803e3d6433386550cca1b4c001802900760074183803100ad007e0fc803e803b07e400a8003002e019c00e8335008100760368f590cca1b4c0148663061205dc24691bf0049000e03c80191eb63ebc001803d00360322001c003003a016c01a836f0636013c007802d026a3da41ff808d0091007600c9019010500660058064802300ec0f0912a80170044005800300d2019c00c801d00821ce48ba8078803b000c00880690016087c00e40198006019c00e801100d211e4005840b00b601547ac86650032087c020401986e245d403c83350e850046001801d0022012c20b80e1001500460018067004e022402f805900ea002c02d801d2162196432d8e0300ba3d643b7833100aa07640db8f9900321c6c02080610a1601e2005c08300a6007c02a800b01a201e2005c00300ce009c00e84790112017c205844106d60e9476b8ff301ce01c432c8e0300160764008405380b6000c0f080530356062c033405380062e940fc8052803f007c0018066803f007c029c05b004e029200fc0690006) (ReplayFast.packedGroup 3 0x3c0158335000d006e00981f9003d003e00c837301f6102c23c8abb007a003c00d837900a1006655d8011005d004e00c801d0025007e76a8003002e00840508e932389004600580650022004c02a8ff5004a01e2008c003002e007c03684fb002218340314025a33e000c17b801700da13ec033803b1dca009a00ecf2f00a9000e0018018802b002c01d80430039000e0018082802700040344003800201a400b903901fe070c2868fc50026068491e81f704ba11fc83e83751d95000600c8025020600040418fc70049000602a801501e6016c0168049008e000c7d7800104260132016c05b09f6078403583ff004a)) (q (ReplayFast.packedGroup 2 0x385c01482130122182c2ec86650cce047436986550dba00e419a82a922de12e4183830901460e2c2488e12800b001400940198022002c0038c20801f001c0058fdf00450036003800b0019001e0038019081611e407f8abb1dae00da003c05b003211e41b9801300063c9407d8e9d0be2006c0d48b590066) (ReplayFast.packedGroup 1 0x12000403480050032000c007800d000e004c00880170016025c0458099002a021427d81e12256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25618 : (runProg 6 (evenMask 217) (s25618,get4 s25618 0) p25618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h39 h56 h71 h74 h80 h85 h94 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4276,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1212,(R Z5757 u56 56),Z1212,Z1212⟩,⟨(R u37 Z2287 37),(R (R Z6887 u18 18) u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u94 Z3194 94)⟩,⟨⟨(R Z298 u69 69),Z4584,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6093,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u57 Z2490 57),(R Z7035 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3458⟩,⟨⟨Z724,(R (R Z4900 u8 8) u56 56),Z724,Z724⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6369 u18 18) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2712 37),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3716⟩,⟨⟨(R (R Z1013 u18 18) u52 52),Z5124,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R (R (R Z2032 u38 38) u39 39) u56 56),(R Z6732 u71 71),(R (R (R Z2032 u38 38) u39 39) u56 56),(R (R (R Z2032 u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2941 121),(R Z7534 u18 18),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z3894 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5958 u71 71),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2335,(R (R Z6912 u10 10) u74 74),Z2335,Z2335⟩,(R Z3260 u128 128)⟩,⟨⟨(R u27 Z518 27),Z4652,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1536 94),(R (R Z6138 u71 71) u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2574,(R Z7062 u71 71),Z2574,Z2574⟩,Z3546⟩,⟨⟨(R u80 Z813 80),Z4929,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1787 u39 39),(R (R Z6400 u18 18) u128 128),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7263 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3780⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5235,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2144 108),(R (R Z6758 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),(R (R Z7566 u18 18) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1366 27),(R Z6000 u104 104),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2382,(R Z6956 u18 18),Z2382,Z2382⟩,Z3317⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),(R Z4712 u56 56),(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u94 Z1552 94),(R (R Z6194 u10 10) u74 74),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 Z2621 116),(R Z7135 u71 71),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3593⟩,⟨⟨(R u80 Z829 80),Z4997,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1848,Z6580,Z1848,Z1848⟩,⟨Z2806,(R (R (R Z7292 u10 10) u74 74) u128 128),Z2806,Z2806⟩,Z3820⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),(R Z5414 u56 56),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u108 Z2205 108),(R Z6800 u18 18),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3052,Z7757,Z3052,Z3052⟩,Z4112⟩⟩,⟨⟨⟨Z190,Z4532,Z190,Z190⟩,⟨(R u27 Z1395 27),Z6056,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R Z7000 u128 128),Z2429,Z2429⟩,Z3380⟩,⟨⟨(R Z668 u69 69),(R Z4804 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1597 91),(R (R Z6224 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2687 116),(R (R (R Z7174 u10 10) u18 18) u74 74),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3660⟩,⟨⟨Z934,Z5068,Z934,Z934⟩,⟨(R u101 Z1896 101),(R Z6687 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,(R Z7372 u104 104),Z2858,Z2858⟩,Z3862⟩,⟨⟨Z1158,Z5618,Z1158,Z1158⟩,⟨(R u108 Z2265 108),Z6854,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),(R Z7806 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4292,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1233,Z5773,Z1233,Z1233⟩,⟨(R u37 Z2296 37),(R Z6895 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4600,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6097 u128 128),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u121 Z2516 121),(R (R (R Z7041 u10 10) u71 71) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3465⟩,⟨⟨(R Z747 u16 16),Z4908,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u38 38),(R Z6377 u18 18),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2732 101),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3722⟩,⟨⟨(R u116 Z1025 116),Z5167,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6739 u71 71),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R (R Z7541 u18 18) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4388,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5964 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R Z6918 u18 18),Z2345,Z2345⟩,Z3267⟩,⟨⟨(R u91 Z544 91),Z4664,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1540 94),(R Z6160 u71 71),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2581 116),(R (R (R Z7087 u18 18) u71 71) u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3564⟩,⟨⟨(R u80 Z817 80),Z4935,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1813,Z6469,Z1813,Z1813⟩,⟨Z2781,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2781,Z2781⟩,Z3787⟩,⟨⟨Z1095,Z5248,Z1095,Z1095⟩,⟨(R u108 Z2157 108),(R (R (R Z6763 u10 10) u74 74) u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),Z7673,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4476,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1377 27),Z6020,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z6973,Z2392,Z2392⟩,Z3327⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4720 u56 56),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1559 27),(R (R Z6199 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2630 116),(R Z7142 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3614⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5008 u56 56),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6599 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R (R Z2829 u39 39) u56 56),(R Z7314 u18 18),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩,Z3830⟩,⟨⟨Z1134,(R Z5505 u56 56),Z1134,Z1134⟩,⟨(R u108 Z2252 108),(R (R Z6805 u18 18) u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7768 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩,Z4128⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4544,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1399 27),Z6066,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2433,Z7006,Z2433,Z2433⟩,Z3386⟩,⟨⟨Z680,(R (R Z4845 u8 8) u56 56),Z680,Z680⟩,⟨Z1624,(R (R (R Z6230 u10 10) u74 74) u128 128),Z1624,Z1624⟩,⟨(R u116 Z2692 116),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3666⟩,⟨⟨(R u27 Z941 27),Z5083,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6715,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7504 u18 18) u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z3868⟩,⟨⟨(R u85 Z1175 85),Z5641,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2269 108),(R Z6860 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3143 121),(R Z7841 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1243,(R Z5849 u56 56),Z1243,Z1243⟩,⟨(R u101 Z2311 101),(R (R Z6900 u71 71) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3225⟩,⟨⟨(R u80 Z396 80),Z4616,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u94 Z1527 94),(R (R (R Z6101 u10 10) u71 71) u74 74),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2558,(R (R (R Z7047 u10 10) u71 71) u74 74),Z2558,Z2558⟩,Z3509⟩,⟨⟨(R u80 Z757 80),Z4914,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1756,(R Z6383 u18 18),Z1756,Z1756⟩,⟨(R u101 Z2740 101),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3750⟩,⟨⟨(R u116 Z1030 116),Z5184,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u121 Z2096 121),(R Z6746 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),(R Z7554 u18 18),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4412,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R Z5974 u18 18),Z1307,Z1307⟩,⟨(R Z2353 u38 38),Z6926,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),(R Z4680 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1544 94),(R (R Z6170 u10 10) u74 74),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2585,(R (R Z7093 u18 18) u71 71),Z2585,Z2585⟩,Z3572⟩,⟨⟨(R u80 Z821 80),Z4981,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1818,Z6536,Z1818,Z1818⟩,⟨Z2795,(R (R Z7280 u10 10) u74 74),Z2795,Z2795⟩,Z3801⟩,⟨⟨(R u85 Z1122 85),(R Z5273 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2181,(R Z6771 u104 104),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7738,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4056⟩⟩,⟨⟨⟨Z141,(R Z4500 u56 56),Z141,Z141⟩,⟨(R u91 Z1383 91),(R Z6030 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2403 u39 39),Z6980,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3351⟩,⟨⟨Z625,(R (R Z4747 u8 8) u56 56),Z625,Z625⟩,⟨(R u27 Z1566 27),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2675 116),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3632⟩,⟨⟨Z918,Z5034,Z918,Z918⟩,⟨(R u37 Z1885 37),(R Z6622 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2837,(R (R Z7319 u18 18) u128 128),Z2837,Z2837⟩,Z3839⟩,⟨⟨(R u94 Z1138 94),(R Z5583 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u108 Z2256 108),Z6842,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3110 57),(R (R Z7775 u104 104) u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩,Z4148⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4560,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1403 27),(R Z6070 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,(R (R Z7015 u104 104) u128 128),Z2438,Z2438⟩,Z3432⟩,⟨⟨(R u80 Z701 80),(R Z4867 u8 8),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z6264 u104 104),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,⟨(R u116 Z2696 116),(R (R (R Z7187 u10 10) u74 74) u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3690⟩,⟨⟨(R u91 Z973 91),Z5110,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),Z6722,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2920 57),(R (R Z7523 u18 18) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3877⟩,⟨⟨Z1183,Z5667,Z1183,Z1183⟩,⟨(R u108 Z2273 108),Z6872,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3158,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4344,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1249,Z5954,Z1249,Z1249⟩,⟨(R u101 Z2320 101),(R (R Z6907 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3252⟩,⟨⟨(R Z429 u10 10),(R Z4636 u56 56),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u94 Z1531 94),(R (R Z6116 u18 18) u71 71),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u116 Z2568 116),(R (R (R (R Z7052 u10 10) u71 71) u74 74) u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3528⟩,⟨⟨(R u80 Z808 80),Z4919,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1762,(R Z6394 u18 18),Z1762,Z1762⟩,⟨Z2753,(R (R (R Z7256 u10 10) u74 74) u128 128),Z2753,Z2753⟩,Z3758⟩,⟨⟨(R u116 Z1035 116),(R Z5218 u56 56),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2134,(R (R Z6752 u10 10) u74 74),Z2134,Z2134⟩,⟨(R u57 Z2955 57),(R Z7559 u18 18),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4012 u8 8)⟩⟩,⟨⟨⟨Z88,Z4436,Z88,Z88⟩,⟨Z1348,Z5990,Z1348,Z1348⟩,⟨Z2378,(R Z6950 u18 18),Z2378,Z2378⟩,Z3283⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R Z4696 u56 56),(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u94 Z1548 94),(R (R (R Z6179 u10 10) u18 18) u74 74),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2606,(R Z7115 u71 71),Z2606,Z2606⟩,Z3578⟩,⟨⟨(R u80 Z825 80),Z4993,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1831,(R Z6570 u104 104),Z1831,Z1831⟩,⟨Z2802,(R (R Z7285 u10 10) u74 74),Z2802,Z2802⟩,Z3813⟩,⟨⟨(R u94 (R u85 Z1126 85) 94),Z5316,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u108 Z2197 108),Z6777,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7743 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4088⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4516,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1388 91),(R Z6047 u18 18),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,Z6995,Z2418,Z2418⟩,Z3372⟩,⟨⟨Z643,(R Z4783 u8 8),Z643,Z643⟩,⟨(R u91 Z1586 91),(R (R Z6213 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2682 116),(R (R Z7162 u71 71) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3642⟩,⟨⟨Z930,Z5054,Z930,Z930⟩,⟨(R u101 Z1891 101),Z6654,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,Z7360,Z2850,Z2850⟩,Z3858⟩,⟨⟨Z1148,Z5593,Z1148,Z1148⟩,⟨(R u108 Z2261 108),(R Z6848 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3117 57),(R Z7786 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4164⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4572,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1424 91),Z6080,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2462 108),(R Z7026 u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3439⟩,⟨⟨(R u94 (R u80 Z711 80) 94),(R Z4888 u8 8),(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6362 u18 18),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,(R (R (R (R Z7207 u10 10) u18 18) u74 74) u104 104),Z2700,Z2700⟩,Z3696⟩,⟨⟨Z995,Z5119,Z995,Z995⟩,⟨(R u101 Z1995 101),Z6728,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R Z7529 u18 18),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3883⟩,⟨⟨Z1201,Z5700,Z1201,Z1201⟩,⟨(R u37 Z2278 37),(R Z6882 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3181 u30 30),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4280,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5769,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2290 37),(R Z6889 u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u94 Z3202 94)⟩,⟨⟨Z317,Z4588,Z317,Z317⟩,⟨(R Z1470 u30 30),Z6094,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2493 57),(R Z7036 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3460⟩,⟨⟨Z735,Z4904,Z735,Z735⟩,⟨Z1712,(R (R Z6370 u18 18) u104 104),Z1712,Z1712⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7214 u10 10) u18 18) u74 74) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3718⟩,⟨⟨(R Z1014 u52 52),Z5125,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z6734 u18 18) u71 71),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2943 121),(R Z7537 u18 18),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3906⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4368,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5959 u71 71),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2336,(R (R Z6914 u10 10) u74 74),Z2336,Z2336⟩,(R Z3262 u128 128)⟩,⟨⟨(R u27 Z522 27),Z4656,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1537 94),(R Z6146 u71 71),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2578 116),(R (R Z7083 u18 18) u71 71),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3550⟩,⟨⟨(R u80 Z814 80),Z4930,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R Z1788 u39 39),Z6454,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7264 u10 10) u74 74) u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3783⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5240,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2145 108),(R (R Z6759 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2976 121),Z7646,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4033 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1372 27),Z6005,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2385,(R Z6957 u18 18),Z2385,Z2385⟩,Z3319⟩,⟨⟨(R u80 Z596 80),(R Z4716 u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1553,(R (R Z6195 u10 10) u74 74),Z1553,Z1553⟩,⟨(R u116 Z2623 116),(R (R Z7136 u71 71) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3595⟩,⟨⟨Z830,(R Z4998 u56 56),Z830,Z830⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6594,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2819,(R Z7310 u18 18),Z2819,Z2819⟩,Z3823⟩,⟨⟨(R u85 Z1131 85),Z5466,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2209,(R Z6801 u18 18),Z2209,Z2209⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7758 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩,Z4116⟩⟩,⟨⟨⟨Z191,Z4536,Z191,Z191⟩,⟨(R u27 Z1396 27),Z6062,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2430,(R Z7001 u104 104),Z2430,Z2430⟩,Z3382⟩,⟨⟨(R Z669 u69 69),(R (R Z4809 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1598 91),(R (R Z6225 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2688 116),(R (R Z7176 u10 10) u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3661⟩,⟨⟨Z935,Z5070,Z935,Z935⟩,⟨(R u101 Z1898 101),(R Z6710 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2886 116),(R Z7387 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3863⟩,⟨⟨Z1167,(R Z5634 u56 56),Z1167,Z1167⟩,⟨(R u108 Z2266 108),(R Z6855 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3137 121),(R (R Z7807 u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4296,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1234,(R Z5784 u56 56),Z1234,Z1234⟩,⟨(R u101 Z2304 101),(R Z6896 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3211⟩,⟨⟨(R u80 Z390 80),Z4604,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u94 Z1483 94),(R Z6098 u128 128),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2537,(R (R (R Z7043 u10 10) u71 71) u74 74),Z2537,Z2537⟩,Z3477⟩,⟨⟨(R u80 Z751 80),Z4909,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1737 u38 38),(R Z6378 u18 18),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2734 101),(R (R Z7232 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3724⟩,⟨⟨Z1027,Z5176,Z1027,Z1027⟩,⟨(R u57 Z2067 57),(R Z6742 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),(R (R Z7544 u18 18) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4396,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5965,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,Z6920,Z2348,Z2348⟩,Z3268⟩,⟨⟨(R u91 Z548 91),Z4668,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1541 94),(R Z6162 u71 71),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2582 116),(R (R Z7089 u18 18) u71 71),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3568⟩,⟨⟨(R u80 Z818 80),Z4940,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1814,Z6471,Z1814,Z1814⟩,⟨Z2790,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2790,Z2790⟩,Z3789⟩,⟨⟨Z1111,Z5252,Z1111,Z1111⟩,⟨Z2160,(R Z6765 u18 18),Z2160,Z2160⟩,⟨(R u121 Z2980 121),Z7675,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4480,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),Z6022,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2395,Z6976,Z2395,Z2395⟩,Z3337⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4724,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1560 27),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,(R Z7143 u71 71),Z2639,Z2639⟩,Z3615⟩,⟨⟨(R u65 Z866 65),(R Z5017 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1859 108),(R Z6605 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2830 u39 39) u56 56),(R Z7315 u18 18),(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩,Z3833⟩,⟨⟨(R u94 Z1135 94),Z5518,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u108 Z2253 108),Z6826,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7771 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩,Z4132⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4548,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1400 27),Z6067,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2434,Z7007,Z2434,Z2434⟩,Z3388⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R Z4855 u8 8) u56 56),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R (R Z6232 u10 10) u74 74) u128 128),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u116 Z2693 116),(R (R Z7182 u10 10) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3668⟩,⟨⟨(R u27 Z945 27),Z5102,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1936 101),(R Z6717 u18 18),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2915 57),(R Z7506 u18 18),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3873⟩,⟨⟨(R u85 Z1176 85),Z5644,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2270 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3144 121),(R Z7842 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1244,Z5860,Z1244,Z1244⟩,⟨(R u101 Z2313 101),(R (R Z6901 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3234⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4620,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u94 Z1528 94),(R (R (R Z6102 u10 10) u71 71) u74 74),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2562 u52 52),(R (R (R Z7048 u10 10) u71 71) u74 74),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3512⟩,⟨⟨(R u80 Z760 80),Z4916,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1759,(R Z6384 u18 18),Z1759,Z1759⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7251 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3754⟩,⟨⟨(R u116 Z1031 116),Z5185,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2112,(R (R Z6747 u71 71) u128 128),Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R Z7555 u18 18),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z5975 u18 18),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨Z2367,Z6929,Z2367,Z2367⟩,Z3276⟩,⟨⟨Z560,Z4684,Z560,Z560⟩,⟨(R u94 Z1545 94),(R (R Z6171 u10 10) u74 74),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2586,(R (R (R Z7094 u18 18) u71 71) u128 128),Z2586,Z2586⟩,Z3574⟩,⟨⟨(R u80 Z822 80),Z4988,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1819,Z6545,Z1819,Z1819⟩,⟨Z2797,(R (R Z7281 u10 10) u74 74),Z2797,Z2797⟩,Z3805⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),Z5290,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R Z2193 u44 44),Z6773,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7739,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4064⟩⟩,⟨⟨⟨Z156,Z4504,Z156,Z156⟩,⟨(R u91 Z1384 91),(R Z6032 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2404 u39 39),(R Z6981 u128 128),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3352⟩,⟨⟨Z628,(R Z4776 u8 8),Z628,Z628⟩,⟨(R u27 Z1570 27),(R (R Z6209 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2678 116),(R Z7158 u71 71),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3633⟩,⟨⟨Z920,(R Z5038 u56 56),Z920,Z920⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z6624 u104 104),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2839,Z7338,Z2839,Z2839⟩,Z3840⟩,⟨⟨(R u94 Z1139 94),Z5588,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u108 Z2257 108),Z6843,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3111 57),Z7782,(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z4152⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4561,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1404 27),(R Z6071 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,Z7022,Z2443,Z2443⟩,Z3433⟩,⟨⟨(R u94 Z705 94),(R Z4876 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z6284,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,⟨(R u116 Z2697 116),(R (R (R Z7203 u10 10) u18 18) u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3691⟩,⟨⟨(R u91 Z980 91),Z5112,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1940 101),(R Z6723 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2921 57),(R Z7525 u18 18),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3879⟩,⟨⟨(R u85 Z1187 85),(R Z5668 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2274 108),(R Z6873 u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3160,(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4355 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1251,Z5955,Z1251,Z1251⟩,⟨(R u101 Z2322 101),(R (R Z6908 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨(R u65 Z443 65),Z4640,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u94 Z1532 94),(R Z6130 u71 71),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2570 116),(R (R Z7054 u18 18) u71 71),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3530⟩,⟨⟨(R u80 Z809 80),Z4924,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1765,(R Z6395 u18 18),Z1765,Z1765⟩,⟨Z2760,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2760,Z2760⟩,Z3763⟩,⟨⟨Z1036,Z5222,Z1036,Z1036⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6754 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),(R (R Z7560 u18 18) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4444,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1357 u74 74),Z5993,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2379,(R (R Z6951 u18 18) u104 104),Z2379,Z2379⟩,(R Z3285 u56 56)⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4700,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u94 Z1549 94),(R (R Z6185 u10 10) u74 74),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2613,(R Z7128 u71 71),Z2613,Z2613⟩,Z3579⟩,⟨⟨(R u80 Z826 80),Z4994,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6577,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2803,(R (R (R Z7286 u10 10) u74 74) u128 128),Z2803,Z2803⟩,Z3816⟩,⟨⟨(R u85 Z1127 85),Z5340,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2198 108),(R Z6796 u18 18),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7747 u104 104) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4096⟩⟩,⟨⟨⟨Z186,Z4520,Z186,Z186⟩,⟨(R u91 Z1389 91),(R Z6048 u18 18),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,Z6996,Z2420,Z2420⟩,Z3373⟩,⟨⟨Z644,(R (R Z4795 u8 8) u56 56),Z644,Z644⟩,⟨(R u91 Z1590 91),(R (R Z6221 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2684 116),(R Z7165 u71 71),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3644⟩,⟨⟨Z931,Z5060,Z931,Z931⟩,⟨(R u101 Z1892 101),Z6666,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z7365,Z2853,Z2853⟩,Z3859⟩,⟨⟨Z1154,Z5595,Z1154,Z1154⟩,⟨(R u108 Z2262 108),Z6850,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R Z7790 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4168⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4573 u56 56),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1427 91),Z6082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u80 Z2465 80),Z7028,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3441⟩,⟨⟨(R u80 Z712 80),(R (R Z4894 u8 8) u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6363 u18 18),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),(R (R (R Z7209 u10 10) u18 18) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3708⟩,⟨⟨Z1006,Z5120,Z1006,Z1006⟩,⟨(R u101 Z1996 101),Z6729,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2934 121),(R (R Z7530 u18 18) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3884⟩,⟨⟨Z1202,Z5705,Z1202,Z1202⟩,⟨(R u37 Z2281 37),(R Z6883 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3183 u30 30),Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4284,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5770 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),(R Z6891 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u94 Z3203 94)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4592,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6095,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u57 Z2497 57),(R (R (R Z7037 u10 10) u71 71) u74 74),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3462⟩,⟨⟨Z739,Z4905,Z739,Z739⟩,⟨Z1726,(R (R Z6371 u18 18) u104 104),Z1726,Z1726⟩,⟨(R Z2722 u21 21),(R (R Z7228 u10 10) u74 74),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3719⟩,⟨⟨(R u116 Z1019 116),Z5152,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R Z6736 u71 71),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u121 Z2945 121),(R (R Z7538 u18 18) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z35,Z4380,Z35,Z35⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5961 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2341,(R (R Z6915 u10 10) u74 74),Z2341,Z2341⟩,Z3263⟩,⟨⟨(R u27 Z531 27),(R Z4659 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1538 94),(R Z6150 u71 71),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2579 116),(R (R Z7085 u18 18) u71 71),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3551⟩,⟨⟨(R u80 Z815 80),Z4932,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1791 u39 39),Z6458,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7266 u10 10) u74 74) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3784⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5244,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2154 108),(R (R Z6761 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),(R Z7661 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4468,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1374 27),Z6006,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2388,(R (R Z6958 u18 18) u128 128),Z2388,Z2388⟩,Z3321⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4717 u56 56),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1554 27),(R (R Z6196 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2626 116),(R Z7139 u71 71),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3596⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4999,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u108 Z1853 108),(R Z6597 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2821,(R Z7311 u18 18),Z2821,Z2821⟩,Z3824⟩,⟨⟨(R u94 Z1132 94),(R Z5469 u56 56),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2222,(R Z6803 u18 18),Z2222,Z2222⟩,⟨(R Z3074 u52 52),Z7761,(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4120⟩⟩,⟨⟨⟨Z192,(R Z4539 u56 56),Z192,Z192⟩,⟨(R u27 Z1397 27),Z6064,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2431,Z7003,Z2431,Z2431⟩,Z3384⟩,⟨⟨(R Z670 u69 69),(R (R Z4822 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1606,(R (R Z6227 u10 10) u74 74),Z1606,Z1606⟩,⟨(R u116 Z2690 116),(R (R Z7178 u10 10) u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3663⟩,⟨⟨Z936,Z5074,Z936,Z936⟩,⟨(R u101 Z1899 101),(R Z6713 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u116 Z2892 116),Z7395,(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z3864⟩,⟨⟨Z1168,Z5636,Z1168,Z1168⟩,⟨(R u108 Z2267 108),(R Z6857 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3138 121),(R (R Z7817 u104 104) u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4299 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1237,Z5800,Z1237,Z1237⟩,⟨(R u101 Z2307 101),(R Z6898 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3219⟩,⟨⟨Z391,(R Z4608 u56 56),Z391,Z391⟩,⟨(R u85 Z1487 85),(R Z6099 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,(R (R (R Z7044 u10 10) u71 71) u74 74),Z2541,Z2541⟩,Z3483⟩,⟨⟨(R u80 Z753 80),Z4912,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1749,(R Z6379 u18 18),Z1749,Z1749⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3743⟩,⟨⟨(R u116 Z1028 116),Z5178,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u57 Z2070 57),(R Z6743 u71 71),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2949 57),(R (R (R Z7545 u18 18) u104 104) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4400,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5966,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),Z6922,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3270⟩,⟨⟨(R u91 Z550 91),Z4672,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1542 94),(R (R Z6166 u71 71) u128 128),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2583 116),(R (R Z7090 u18 18) u71 71),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3569⟩,⟨⟨(R u80 Z819 80),(R Z4962 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1815,Z6481,Z1815,Z1815⟩,⟨Z2792,(R (R (R (R Z7271 u10 10) u74 74) u104 104) u128 128),Z2792,Z2792⟩,Z3791⟩,⟨⟨(R (R (R Z1116 u18 18) u21 21) u30 30),Z5253,(R (R (R Z1116 u18 18) u21 21) u30 30),(R (R (R Z1116 u18 18) u21 21) u30 30)⟩,⟨(R Z2168 u74 74),Z6769,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2981 121),Z7735,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),(R Z6026 u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z6977,Z2398,Z2398⟩,Z3339⟩,⟨⟨Z621,Z4728,Z621,Z621⟩,⟨(R u27 Z1564 27),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2646,(R (R Z7144 u71 71) u128 128),Z2646,Z2646⟩,Z3619⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5019,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u116 Z1860 116),(R Z6607 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7317 u18 18),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,Z3835⟩,⟨⟨(R u94 Z1136 94),Z5529,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u108 Z2254 108),Z6839,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3105,(R Z7773 u104 104),Z3105,Z3105⟩,Z4140⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4552,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1401 27),Z6068,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,(R Z7008 u128 128),Z2435,Z2435⟩,Z3390⟩,⟨⟨(R u80 Z699 80),(R Z4861 u8 8),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R (R Z1629 u16 16) u30 30),Z6258,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u116 Z2694 116),(R (R Z7185 u10 10) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3670⟩,⟨⟨(R u27 Z954 27),Z5105,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1937 101),Z6719,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2916 57),(R Z7507 u18 18),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3874⟩,⟨⟨(R u85 Z1178 85),Z5650,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2271 108),Z6869,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),(R Z7847 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4312,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1247,(R (R Z5886 u10 10) u74 74),Z1247,Z1247⟩,⟨(R u101 Z2316 101),(R (R (R Z6903 u10 10) u18 18) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3237⟩,⟨⟨(R u1 Z417 1),Z4624,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u94 Z1529 94),(R (R (R Z6104 u10 10) u71 71) u74 74),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R (R Z7050 u10 10) u71 71) u74 74),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3514⟩,⟨⟨(R Z776 u71 71),(R Z4917 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1760,(R Z6389 u18 18),Z1760,Z1760⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7254 u10 10) u74 74),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3756⟩,⟨⟨(R u116 Z1033 116),Z5190,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2117,(R (R Z6748 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R (R Z7556 u18 18) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1332 u10 10) u18 18) u30 30),(R Z5976 u18 18),(R (R (R Z1332 u10 10) u18 18) u30 30),(R (R (R Z1332 u10 10) u18 18) u30 30)⟩,⟨Z2376,(R Z6931 u128 128),Z2376,Z2376⟩,Z3277⟩,⟨⟨Z565,Z4688,Z565,Z565⟩,⟨(R u94 Z1546 94),(R (R (R Z6177 u10 10) u18 18) u74 74),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2592,(R Z7109 u71 71),Z2592,Z2592⟩,Z3575⟩,⟨⟨(R u80 Z823 80),Z4989,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1822,Z6547,Z1822,Z1822⟩,⟨Z2800,(R (R (R Z7282 u10 10) u74 74) u128 128),Z2800,Z2800⟩,Z3810⟩,⟨⟨(R u85 Z1124 85),Z5296,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2194 u44 44),Z6774,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7740 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4080⟩⟩,⟨⟨⟨Z161,Z4508,Z161,Z161⟩,⟨(R u91 Z1385 91),(R Z6045 u18 18),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2406 u39 39),Z6992,(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3353⟩,⟨⟨Z640,(R Z4777 u8 8),Z640,Z640⟩,⟨(R u27 Z1572 27),(R (R Z6210 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2679 116),(R Z7160 u71 71),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3635⟩,⟨⟨Z922,Z5040,Z922,Z922⟩,⟨(R u101 Z1889 101),(R (R Z6625 u104 104) u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2840,Z7353,Z2840,Z2840⟩,Z3841⟩,⟨⟨Z1140,Z5591,Z1140,Z1140⟩,⟨(R u108 Z2259 108),Z6846,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3112 57),Z7784,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4156⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4564,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1421 91),Z6077,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,Z7024,Z2449,Z2449⟩,Z3436⟩,⟨⟨Z706,(R Z4882 u8 8),Z706,Z706⟩,⟨Z1659,(R Z6355 u18 18),Z1659,Z1659⟩,⟨(R u116 Z2698 116),(R (R (R Z7205 u10 10) u18 18) u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3692⟩,⟨⟨Z985,Z5115,Z985,Z985⟩,⟨(R u101 Z1941 101),Z6725,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2924 57),(R Z7526 u18 18),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3880⟩,⟨⟨(R u85 Z1189 85),Z5696,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2275 108),Z6876,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3170,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4356 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1253,Z5956,Z1253,Z1253⟩,⟨Z2329,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2329,Z2329⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4644,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1533 94),(R Z6134 u71 71),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2571 116),(R Z7058 u71 71),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3543⟩,⟨⟨(R u80 Z811 80),Z4925,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1773,(R (R Z6398 u18 18) u128 128),Z1773,Z1773⟩,⟨Z2762,(R (R Z7259 u10 10) u74 74),Z2762,Z2762⟩,Z3775⟩,⟨⟨(R u85 Z1070 85),Z5227,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6755 u10 10) u74 74),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),(R Z7564 u18 18),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4448,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1364 27),Z5994,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2380,(R Z6953 u18 18),Z2380,Z2380⟩,(R Z3288 u56 56)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4704,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 Z1550 94),(R (R Z6186 u10 10) u74 74),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2616 u52 52),(R Z7131 u71 71),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3589⟩,⟨⟨(R u80 Z827 80),Z4995,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u108 Z1846 108),Z6578,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2804,(R (R Z7290 u10 10) u74 74),Z2804,Z2804⟩,Z3817⟩,⟨⟨(R u85 Z1128 85),Z5357,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2201 108),(R Z6797 u18 18),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7754,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4100⟩⟩,⟨⟨⟨Z188,Z4524,Z188,Z188⟩,⟨(R u91 Z1391 91),Z6053,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2425,Z6998,Z2425,Z2425⟩,Z3375⟩,⟨⟨(R Z665 u69 69),(R Z4802 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1592 91),(R (R Z6222 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2685 116),(R (R Z7166 u71 71) u128 128),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3645⟩,⟨⟨Z932,Z5065,Z932,Z932⟩,⟨(R u101 Z1894 101),Z6682,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,Z7368,Z2855,Z2855⟩,Z3860⟩,⟨⟨Z1155,Z5596,Z1155,Z1155⟩,⟨(R u108 Z2263 108),Z6851,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3123 57),(R Z7795 u128 128),(R u57 Z3123 57),(R u57 Z3123 57)⟩,(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4576 u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1446,Z6083,Z1446,Z1446⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7029,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3443⟩,⟨⟨(R u94 (R u80 Z713 80) 94),(R (R Z4898 u8 8) u56 56),(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6364 u18 18),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),(R (R (R Z7210 u10 10) u18 18) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3713⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5121,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 Z1998 101),(R Z6730 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2938 121),(R (R Z7531 u18 18) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3891⟩,⟨⟨Z1203,(R Z5713 u56 56),Z1203,Z1203⟩,⟨(R u37 Z2284 37),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3192,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4288,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5772,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2294 37),(R Z6892 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u94 Z3204 94)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4596,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6096,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u57 Z2499 57),(R (R (R (R Z7039 u10 10) u18 18) u71 71) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3463⟩,⟨⟨Z742,Z4907,Z742,Z742⟩,⟨(R Z1734 u38 38),(R (R Z6372 u18 18) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7229 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3721⟩,⟨⟨(R u116 Z1022 116),(R Z5153 u56 56),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R Z6738 u71 71),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2946,(R (R Z7540 u18 18) u104 104),Z2946,Z2946⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4384,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5962 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R (R (R Z6916 u10 10) u74 74) u128 128),Z2342,Z2342⟩,Z3265⟩,⟨⟨(R u91 Z541 91),(R Z4660 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1539 94),(R Z6157 u71 71),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2580 116),(R (R Z7086 u18 18) u71 71),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3563⟩,⟨⟨(R u80 Z816 80),Z4934,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1812,Z6459,Z1812,Z1812⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7267 u10 10) u74 74) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3786⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5245,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2155 108),(R (R Z6762 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R Z7662 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1375 27),Z6010,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2389,Z6972,Z2389,Z2389⟩,Z3322⟩,⟨⟨(R u80 Z608 80),(R Z4719 u56 56),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1558 27),(R (R Z6197 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2627 116),(R Z7140 u71 71),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3613⟩,⟨⟨(R u65 Z859 65),Z5000,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u116 Z1854 116),(R Z6598 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2827 u39 39) u56 56),(R (R Z7312 u18 18) u104 104),(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩,Z3825⟩,⟨⟨Z1133,(R Z5490 u56 56),Z1133,Z1133⟩,⟨(R u108 Z2250 108),(R Z6804 u18 18),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7762 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩,Z4124⟩⟩,⟨⟨⟨Z193,(R Z4540 u56 56),Z193,Z193⟩,⟨(R u27 Z1398 27),Z6065,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2432,Z7004,Z2432,Z2432⟩,Z3385⟩,⟨⟨Z671,(R (R Z4834 u8 8) u56 56),Z671,Z671⟩,⟨Z1615,(R (R Z6228 u10 10) u74 74),Z1615,Z1615⟩,⟨(R u116 Z2691 116),(R (R Z7179 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3665⟩,⟨⟨(R u27 Z938 27),Z5075,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1901 101),(R (R Z6714 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2898 116),(R Z7502 u18 18),(R u116 Z2898 116),(R u116 Z2898 116)⟩,Z3866⟩,⟨⟨(R Z1170 u21 21),Z5640,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2268 108),(R Z6858 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3142 121),Z7834,(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1242,(R Z5839 u56 56),Z1242,Z1242⟩,⟨(R u101 Z2310 101),(R Z6899 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3221⟩,⟨⟨(R u80 Z393 80),Z4612,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u85 Z1493 85),(R Z6100 u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2547,(R (R (R (R Z7045 u10 10) u71 71) u74 74) u104 104),Z2547,Z2547⟩,Z3508⟩,⟨⟨(R u80 Z754 80),Z4913,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1755,(R Z6380 u18 18),Z1755,Z1755⟩,⟨(R u101 Z2738 101),(R (R Z7248 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3746⟩,⟨⟨Z1029,Z5181,Z1029,Z1029⟩,⟨(R u121 Z2093 121),(R Z6745 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R Z7552 u18 18),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z3995 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4408 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5973 u18 18),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),Z6923,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3271⟩,⟨⟨(R u91 Z555 91),Z4676,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1543 94),(R (R Z6169 u10 10) u74 74),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2584,(R (R Z7092 u18 18) u71 71),Z2584,Z2584⟩,Z3570⟩,⟨⟨(R u80 Z820 80),Z4979,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1817,Z6483,Z1817,Z1817⟩,⟨Z2794,(R (R Z7278 u10 10) u74 74),Z2794,Z2794⟩,Z3792⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u30 30),Z5255,(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨Z2170,Z6770,Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z7736,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4052⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4492,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1381 91),(R Z6029 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6979,Z2401,Z2401⟩,Z3341⟩,⟨⟨Z622,Z4732,Z622,Z622⟩,⟨(R u27 Z1565 27),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2674 116),(R (R Z7146 u71 71) u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3620⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5029,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6612 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2834,(R Z7318 u18 18),Z2834,Z2834⟩,Z3837⟩,⟨⟨Z1137,(R Z5568 u56 56),Z1137,Z1137⟩,⟨(R u108 Z2255 108),(R Z6840 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3106 57),(R Z7774 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4144⟩⟩,⟨⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u27 Z1402 27),(R Z6069 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,(R Z7014 u104 104),Z2437,Z2437⟩,Z3401⟩,⟨⟨(R u94 (R u80 Z700 80) 94),(R (R Z4864 u8 8) u56 56),(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨(R u94 (R u80 Z1635 80) 94),Z6260,(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,⟨(R u116 Z2695 116),(R (R Z7186 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3689⟩,⟨⟨(R u91 Z967 91),Z5107,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1938 101),Z6721,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2917 57),(R Z7522 u18 18),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3875⟩,⟨⟨Z1181,Z5666,Z1181,Z1181⟩,⟨(R u108 Z2272 108),Z6871,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,(R Z7852 u128 128),Z3155,Z3155⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4332,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1248,Z5953,Z1248,Z1248⟩,⟨(R u101 Z2317 101),(R (R Z6905 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3251⟩,⟨⟨(R u1 Z424 1),Z4628,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1530 94),(R (R Z6114 u18 18) u71 71),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R (R Z7051 u10 10) u71 71) u74 74),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3515⟩,⟨⟨(R u80 Z805 80),Z4918,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1761,(R Z6391 u18 18),Z1761,Z1761⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7255 u10 10) u74 74),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3757⟩,⟨⟨(R u116 Z1034 116),Z5196,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2122,(R (R (R Z6750 u10 10) u18 18) u74 74),Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R Z7558 u18 18),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4432,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1344 94),Z5982,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2377,(R Z6949 u18 18),Z2377,Z2377⟩,Z3280⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4692,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u94 Z1547 94),(R (R (R Z6178 u10 10) u18 18) u74 74),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2594,(R Z7112 u71 71),Z2594,Z2594⟩,Z3577⟩,⟨⟨(R u80 Z824 80),Z4992,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1825,Z6562,Z1825,Z1825⟩,⟨Z2801,(R (R Z7284 u10 10) u74 74),Z2801,Z2801⟩,Z3811⟩,⟨⟨(R u85 Z1125 85),Z5310,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2195 u44 44),Z6776,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7742 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4084⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4512,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1387 91),(R Z6046 u18 18),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z6993 u104 104),Z2414,Z2414⟩,Z3359⟩,⟨⟨Z642,(R (R Z4780 u8 8) u56 56),Z642,Z642⟩,⟨(R u91 Z1584 91),(R (R Z6212 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2680 116),(R Z7161 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3641⟩,⟨⟨Z929,(R Z5052 u56 56),Z929,Z929⟩,⟨(R u101 Z1890 101),(R (R Z6627 u104 104) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2841,(R Z7354 u104 104),Z2841,Z2841⟩,Z3854⟩,⟨⟨(R u94 Z1141 94),Z5592,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2260 108),(R Z6847 u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3116 57),Z7785,(R u57 Z3116 57),(R u57 Z3116 57)⟩,Z4160⟩⟩,⟨⟨⟨Z289,Z4568,Z289,Z289⟩,⟨(R u91 Z1423 91),Z6078,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7025,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3437⟩,⟨⟨(R u94 Z707 94),(R (R Z4885 u8 8) u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6361 u18 18),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2699 116),(R (R (R Z7206 u10 10) u18 18) u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3694⟩,⟨⟨Z989,Z5118,Z989,Z989⟩,⟨(R Z1957 u104 104),Z6726,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2929 57),(R Z7528 u18 18),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3881⟩,⟨⟨(R Z1199 u71 71),Z5699,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2276,(R Z6877 u128 128),Z2276,Z2276⟩,Z3172,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R Z5957 u71 71),Z1254,Z1254⟩,⟨Z2332,(R (R Z6911 u10 10) u74 74),Z2332,Z2332⟩,(R Z3259 u128 128)⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R u94 Z1535 94),(R Z6136 u71 71),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2573,(R Z7059 u71 71),Z2573,Z2573⟩,Z3545⟩,⟨⟨(R u80 Z812 80),Z4927,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1786 u39 39),(R (R Z6399 u18 18) u128 128),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2771,(R (R Z7262 u10 10) u74 74),Z2771,Z2771⟩,Z3776⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5228,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R (R Z6756 u10 10) u74 74) u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7565 u18 18) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4456 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1365 27),(R Z5998 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2381,(R Z6954 u18 18),Z2381,Z2381⟩,(R Z3289 u56 56)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4708,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u94 Z1551 94),(R (R Z6193 u10 10) u74 74),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R Z2618 u52 52),(R Z7132 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3591⟩,⟨⟨(R u80 Z828 80),Z4996,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u116 Z1847 116),Z6579,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2805,(R (R (R Z7291 u10 10) u74 74) u128 128),Z2805,Z2805⟩,Z3818⟩,⟨⟨(R u94 (R u85 Z1129 85) 94),Z5358,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u108 Z2203 108),(R (R Z6798 u18 18) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7756,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z189,Z4528,Z189,Z189⟩,⟨(R u91 Z1393 91),Z6055,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z6999,Z2427,Z2427⟩,Z3378⟩,⟨⟨(R Z666 u69 69),(R Z4803 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1596 91),(R (R Z6223 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2686 116),(R (R Z7171 u71 71) u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3652⟩,⟨⟨Z933,Z5066,Z933,Z933⟩,⟨(R u101 Z1895 101),Z6683,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,(R Z7369 u128 128),Z2856,Z2856⟩,Z3861⟩,⟨⟨Z1156,(R Z5613 u56 56),Z1156,Z1156⟩,⟨(R u108 Z2264 108),Z6853,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),(R Z7796 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4180⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4580,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1468 u21 21) u30 30),Z6092,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z7030 u128 128),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3456⟩,⟨⟨(R u94 Z717 94),(R (R Z4899 u8 8) u56 56),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6368 u18 18),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),(R (R (R Z7212 u10 10) u18 18) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3715⟩,⟨⟨(R (R Z1012 u18 18) u52 52),Z5122,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R (R Z6731 u10 10) u71 71) u74 74),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u121 Z2940 121),(R Z7533 u18 18),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3892⟩,⟨⟨Z1206,(R Z5749 u56 56),Z1206,Z1206⟩,⟨(R u37 Z2285 37),(R Z6885 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u94 Z3193 94),Z4272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25618 ok25618)
