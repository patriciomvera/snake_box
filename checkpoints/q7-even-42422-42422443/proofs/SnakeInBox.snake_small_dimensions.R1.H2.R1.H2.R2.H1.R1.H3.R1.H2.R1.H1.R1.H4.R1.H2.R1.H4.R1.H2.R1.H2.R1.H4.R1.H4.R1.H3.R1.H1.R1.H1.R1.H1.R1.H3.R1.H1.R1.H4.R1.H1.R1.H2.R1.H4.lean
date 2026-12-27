import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s20679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822131141761518780444) (lf 57349) (lf 57349)) (node (lf 4362461225) (lf 1071955128611618852) (lf 4362461225) (lf 4362461225)) (node (lf 122610177982622) (lf 130856782774366) (lf 122610177982622) (lf 122610177982622)) (lf 3162371)) (node (node (lf 221195) (lf 9150611973642008690728) (lf 221195) (lf 221195)) (node (lf 855787295844221082) (lf 103363220307976) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500754985) (lf 9445732885811436437596) (lf 66527500754985) (lf 66527500754985)) (lf 3547567)) (node (node (lf 51131384569869) (lf 9371810782835944980538) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151800) (lf 8559982881516640485388) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1958121) (lf 3359103)) (node (node (lf 11342766243) (lf 990866692798906376) (lf 11342766243) (lf 11342766243)) (node (lf 1098999269653364932) (lf 882783596853936142) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599003) (lf 14228676692))) (node (node (node (lf 1335431) (lf 1144000075715575836) (lf 1335431) (lf 1335431)) (node (lf 1482805) (lf 1044938479656304700) (lf 1482805) (lf 1482805)) (node (lf 15504023779) (lf 999889283538305060) (lf 15504023779) (lf 15504023779)) (lf 3293453)) (node (node (lf 9961593097067773902854) (lf 9298023798844391161900) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 68723839311917) (lf 891787497708011528) (lf 68723839311917) (lf 68723839311917)) (lf 7449976939) (lf 3342667)) (node (node (lf 52228882915343) (lf 9372062987713613070400) (lf 52228882915343) (lf 52228882915343)) (node (lf 125908377182341) (lf 1071933684510441484) (lf 125908377182341) (lf 125908377182341)) (lf 2056439) (lf 1026927927625547800)) (node (node (lf 1044936279962468488) (lf 891811141905858572) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510272537) (lf 122056126218266) (lf 6510272537) (lf 6510272537)) (lf 114852675792886373586534460) (lf 1144050654123114616))) (node (node (node (lf 11074117765) (lf 774711501327269928) (lf 11074117765) (lf 11074117765)) (node (lf 1466535) (lf 1071977664975962163) (lf 1466535) (lf 1466535)) (node (lf 125909316706469) (lf 1062958370958917674) (lf 125909316706469) (lf 125909316706469)) (lf 3195173)) (node (node (lf 14429659287) (lf 7084387489496965791790) (lf 14429659287) (lf 14429659287)) (node (lf 106115557073053) (lf 9445624753240890982408) (lf 106115557073053) (lf 106115557073053)) (lf 1639370194860933164) (lf 3408231)) (node (node (lf 6509797401) (lf 138555109113976) (lf 6509797401) (lf 6509797401)) (node (lf 876623) (lf 8191345237617185357836) (lf 876623) (lf 876623)) (lf 16980582645) (lf 1026927928028200990)) (node (node (lf 33538124898317) (lf 1062947927880466446) (lf 33538124898317) (lf 33538124898317)) (node (lf 16846135515) (lf 14764703786) (lf 16846135515) (lf 16846135515)) (lf 70927023726687) (lf 9150341748868272947224))) (node (node (node (lf 11208351879) (lf 8412553059507934543912) (lf 11208351879) (lf 11208351879)) (node (lf 12953526453) (lf 6936606350433440595976) (lf 12953526453) (lf 12953526453)) (node (lf 61029942616135) (lf 8560289157077627813956) (lf 61029942616135) (lf 61029942616135)) (lf 3326257)) (node (node (lf 85232590957989897410068490) (lf 9150620984139798331438) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341855) (lf 7231763265011608305676) (lf 8523341855) (lf 8523341855)) (lf 69826438291503) (lf 3359091)) (node (node (lf 88255274378863047984037892) (lf 9127780360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430150867) (lf 107761669537806) (lf 14430150867) (lf 14430150867)) (lf 2023655) (lf 1116987274916986924)) (node (node (lf 129753983254668) (lf 16577839214) (lf 129753983254668) (lf 129753983254668)) (node (lf 138553297944788) (lf 129755526299716) (lf 138553297944788) (lf 138553297944788)) (lf 70927023808577) (lf 9150449835259330035736)))) (node (node (node (node (lf 155655) (lf 7084333436405832597532) (lf 155655) (lf 155655)) (node (lf 167130062766124) (lf 107764152565802) (lf 167130062766124) (lf 167130062766124)) (node (lf 70925010329693) (lf 140753058660456) (lf 70925010329693) (lf 70925010329693)) (lf 3547567)) (node (node (lf 1269899) (lf 783720899605282860) (lf 1269899) (lf 1269899)) (node (lf 35738222026805) (lf 122054918258696) (lf 35738222026805) (lf 35738222026805)) (node (lf 1621361843598311464) (lf 9445795936206219739228) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3260741)) (node (node (lf 121508719730829) (lf 117660629778496) (lf 121508719730829) (lf 121508719730829)) (node (lf 1597507) (lf 7305649320498383061004) (lf 1597507) (lf 1597507)) (lf 2105581) (lf 3539327)) (node (node (lf 15503581351) (lf 1112516660436992008) (lf 15503581351) (lf 15503581351)) (node (lf 103367511432038389123694614) (lf 8560136005003482988558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17114816699) (lf 16644595832))) (node (node (node (lf 1597603) (lf 7084306415907579953182) (lf 1597603) (lf 1597603)) (node (lf 846777897163571364) (lf 1044942877702815812) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8634112179769926238370) (lf 8191345250811324891172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244303)) (node (node (lf 783713206178758790) (lf 954857685445673004) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 95509714830349899516968988) (lf 1071931485487185928) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7449960547) (lf 3227993)) (node (node (lf 855771350710796430) (lf 14362083414) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 8560136003903971360780) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056403) (lf 774704907143184412)) (node (node (lf 90068884478223274941366282) (lf 1071955127001006092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8120868889) (lf 140747824168986) (lf 8120868889) (lf 8120868889)) (lf 139105067049149) (lf 6346382606463792283672))) (node (node (node (lf 1006706695) (lf 7084333443002902364200) (lf 1006706695) (lf 1006706695)) (node (lf 2023615) (lf 1062977067421630568) (lf 2023615) (lf 2023615)) (node (lf 134705812644005) (lf 1071984262045827114) (lf 134705812644005) (lf 134705812644005)) (lf 3375401)) (node (node (lf 1253401) (lf 864786792409727022) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 8560289124092278980616) (lf 139100905971885) (lf 139100905971885)) (lf 15906726117) (lf 3178861)) (node (node (lf 1297089471254331416) (lf 9150548947436481200212) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1925315) (lf 9445723834631716569100) (lf 1925315) (lf 1925315)) (lf 16980549861) (lf 864783496760524840)) (node (node (lf 3020201997) (lf 16577232932) (lf 3020201997) (lf 3020201997)) (node (lf 14967070875) (lf 15972810794) (lf 14967070875) (lf 14967070875)) (lf 141304358756543) (lf 7822194189957278826520))) (node (node (node (lf 7305658333200028598407) (lf 864783493874843688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953526441) (lf 9445363544462503018504) (lf 12953526441) (lf 12953526441)) (node (lf 131407277777063) (lf 8191345269503022563398) (lf 131407277777063) (lf 131407277777063)) (lf 3522869)) (node (node (lf 8043618172539944263818) (lf 837768493180338228) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114341567) (lf 90169349013516) (lf 17114341567) (lf 17114341567)) (lf 13503584176538449985582) (lf 3252619)) (node (node (lf 125905692598437) (lf 738665109102297096) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430134419) (lf 127552879132686) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950943288) (lf 878307492130979886)) (node (node (lf 3154468879) (lf 84665818234906) (lf 3154468879) (lf 3154468879)) (node (lf 138553297895580) (lf 122059079008326) (lf 138553297895580) (lf 138553297895580)) (lf 70926889394241) (lf 136349643374616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864776896805077020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 434227) (lf 127550328561706) (lf 434227) (lf 434227)) (node (lf 8657838175) (lf 1153006175592464410) (lf 8657838175) (lf 8657838175)) (lf 3227913)) (node (node (lf 1206988891270258698) (lf 9371729710346070769708) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33539064504365) (lf 140746616209416) (lf 33539064504365) (lf 33539064504365)) (node (lf 16712016103) (lf 9445795942803289505896) (lf 16712016103) (lf 16712016103)) (lf 3211591)) (node (node (lf 990895282651873420) (lf 139650862661696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 8781388846397831544844) (lf 1614019) (lf 1614019)) (lf 811091) (lf 878294296514854936)) (node (node (lf 7046766629) (lf 1153057303420731400) (lf 7046766629) (lf 7046766629)) (node (lf 1108007568553951382) (lf 8117459183229922230286) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701) (lf 116561319559252))) (node (node (node (lf 2483101701) (lf 9150449838557864919070) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675319574692) (lf 990900777659367494) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 59930430971941) (lf 8781650068370359042084) (lf 59930430971941) (lf 59930430971941)) (lf 3162395)) (node (node (lf 9530605704) (lf 1116987273641721900) (lf 9530605704) (lf 9530605704)) (node (lf 103916399665325) (lf 8117414143935113560072) (lf 103916399665325) (lf 103916399665325)) (lf 16846266603) (lf 3277149)) (node (node (lf 999903581552427150) (lf 16643981408) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12027736546106338197510) (lf 8560172032700990390284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1728691) (lf 963877533110681628)) (node (node (lf 1417261) (lf 806234502782550030) (lf 1417261) (lf 1417261)) (node (lf 1549304248285167640) (lf 120957285662756) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 139104664527069) (lf 7084261376612771282968))) (node (node (node (lf 4764852231) (lf 9150368779262130241576) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361316282518) (lf 1071986465699643500) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307497435301) (lf 8560181066288524214332) (lf 130307497435301) (lf 130307497435301)) (lf 3195179)) (node (node (lf 12349284502) (lf 11677728814) (lf 12349284502) (lf 12349284502)) (node (lf 9298023808194401697964) (lf 8781695088973470040072) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 130307900350637) (lf 3342701)) (node (node (lf 2885984291) (lf 1144050653250650208) (lf 2885984291) (lf 2885984291)) (node (lf 128657491771530) (lf 8707908114877520871436) (lf 128657491771530) (lf 128657491771530)) (lf 16443547829) (lf 783720902490964012)) (node (node (lf 7315234829) (lf 13288128563) (lf 7315234829) (lf 7315234829)) (node (lf 68725987057749) (lf 127555966140476) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099734106302) (lf 6641611576436974796824))) (node (node (node (lf 1188972292462395396) (lf 9371810772940340330536) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16711622825) (lf 7231763262812585050120) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266394310) (lf 9445723866517553774662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522871)) (node (node (lf 1946378253) (lf 9298023803242437673012) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 120955675049996) (lf 17114325167) (lf 17114325167)) (lf 17114718439) (lf 3539321)) (node (node (lf 6641602578041397330052) (lf 98415417835528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6241820741) (lf 9445426598155821203470) (lf 6241820741) (lf 6241820741)) (lf 1121531563521933496) (lf 1116999921649516590)) (node (node (lf 131404458745999) (lf 1071941381091909658) (lf 131404458745999) (lf 131404458745999)) (node (lf 69825364418591) (lf 140750776959046) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002361) (lf 954846690329395224)))) (node (node (node (node (lf 1335429) (lf 10469769244) (lf 1335429) (lf 1335429)) (node (lf 1482931) (lf 135805658841130) (lf 1482931) (lf 1482931)) (node (lf 1056865) (lf 8781650062872800903194) (lf 1056865) (lf 1056865)) (lf 3178765)) (node (node (lf 11611119757) (lf 7084387488397454164012) (lf 11611119757) (lf 11611119757)) (node (lf 35738221977645) (lf 6936714436824497684488) (lf 35738221977645) (lf 35738221977645)) (lf 136904835899561) (lf 3342663)) (node (node (lf 6375596059) (lf 9298185939426093072448) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 891789696731267084) (lf 1613893) (lf 1613893)) (lf 2056437) (lf 13087473688)) (node (node (lf 128104447385737) (lf 98415686270988) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510272597) (lf 10335109146) (lf 6510272597) (lf 6510272597)) (lf 68726792364093) (lf 138551552344160))) (node (node (node (lf 4630814725) (lf 1116979577060327454) (lf 4630814725) (lf 4630814725)) (node (lf 1515687) (lf 1062958375723958342) (lf 1515687) (lf 1515687)) (node (lf 107598678076773038304280612) (lf 999906875724562474) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 945853788618670227) (lf 7084360467899201519662) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100906021021) (lf 8707745983091911983112) (lf 139100906021021) (lf 139100906021021)) (lf 1941613) (lf 3318163)) (node (node (lf 4362330137) (lf 136354743648356) (lf 4362330137) (lf 4362330137)) (node (lf 126457193447558) (lf 8191246158425383026700) (lf 126457193447558) (lf 126457193447558)) (lf 8121131109) (lf 878300893987373086)) (node (node (lf 7315234859) (lf 1112492471583473678) (lf 7315234859) (lf 7315234859)) (node (lf 6241869851) (lf 140748495257636) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131228) (lf 7084306412609045069848))) (node (node (node (lf 10134560903) (lf 7084360464600666636328) (lf 10134560903) (lf 10134560903)) (node (lf 4362543145) (lf 1153057310265835630) (lf 4362543145) (lf 4362543145)) (node (lf 8707908163813707907236) (lf 8560280149878373056580) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 138550143057966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592287) (lf 9445804897225986129928) (lf 4362592287) (lf 4362592287)) (lf 16980484269) (lf 3285391)) (node (node (lf 1351717) (lf 806221308240166920) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 84671925010446) (lf 7449862223) (lf 7449862223)) (lf 974951) (lf 11543863340)) (node (node (lf 130304812884133) (lf 15839158380) (lf 130304812884133) (lf 130304812884133)) (node (lf 12839492374438441861148) (lf 108864805060676) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841401) (lf 9297942723055982067736))) (node (node (node (lf 11342651529) (lf 136350717116456) (lf 11342651529) (lf 11342651529)) (node (lf 67623924883483) (lf 9445372551661757775880) (lf 67623924883483) (lf 67623924883483)) (node (lf 9076870067985174806694) (lf 8707908146763358076998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195197)) (node (node (lf 51129237069837) (lf 9298185932829023305780) (lf 51129237069837) (lf 51129237069837)) (node (lf 8657575997) (lf 130851279847436) (lf 8657575997) (lf 8657575997)) (lf 131407411994799) (lf 3391869)) (node (node (lf 8412526040113556504708) (lf 891811141637423112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 134705007206597) (lf 8560027918612425900046) (lf 134705007206597) (lf 134705007206597)) (lf 8389615675) (lf 105562445185088)) (node (node (lf 130854635823246) (lf 891811143516471332) (lf 130854635823246) (lf 130854635823246)) (node (lf 122610245099679) (lf 130856648556636) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751809) (lf 1116976278525444120))))) (node (node (node (node (node (lf 155653) (lf 711654509474201628) (lf 155653) (lf 155653)) (node (lf 4362444841) (lf 1153019921904435236) (lf 4362444841) (lf 4362444841)) (node (lf 139652943790238) (lf 140752387571806) (lf 139652943790238) (lf 139652943790238)) (lf 3227907)) (node (node (lf 352267) (lf 9371972902526925963304) (lf 352267) (lf 352267)) (node (lf 1126004373065261234) (lf 107761266884616) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66527500738601) (lf 8707908158857985982556) (lf 66527500738601) (lf 66527500738601)) (lf 3178821)) (node (node (lf 103914386186381) (lf 139650460008506) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750441922748) (lf 8707556834106585333772) (lf 140750441922748) (lf 140750441922748)) (lf 2105583) (lf 3383707)) (node (node (lf 11745435815) (lf 999873890375589896) (lf 11745435815) (lf 11745435815)) (node (lf 134155184283844) (lf 891790796242894862) (lf 134155184283844) (lf 134155184283844)) (lf 16980598971) (lf 14362894422))) (node (node (node (lf 1597575) (lf 9298275991627431346204) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337380) (lf 1071960072789655603) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15772459235) (lf 1062939679261016100) (lf 15772459235) (lf 15772459235)) (lf 3326221)) (node (node (lf 9961593105863866925062) (lf 136350985551916) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 68723839311901) (lf 999873890375516168) (lf 68723839311901) (lf 68723839311901)) (lf 7315742819) (lf 3162451)) (node (node (lf 122606218076303) (lf 9372081002112122585152) (lf 122606218076303) (lf 122606218076303)) (node (lf 125358554259650) (lf 1152998479011069964) (lf 125358554259650) (lf 125358554259650)) (lf 2023651) (lf 1116999920173121560)) (node (node (lf 1044936279962452104) (lf 999897532962947084) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8120885273) (lf 127553684439066) (lf 8120885273) (lf 8120885273)) (lf 141304224768221) (lf 1144050657881211000))) (node (node (node (lf 13221601413) (lf 8412490009113151242280) (lf 13221601413) (lf 13221601413)) (node (lf 1466519) (lf 1071977669606621276) (lf 1466519) (lf 1466519)) (node (lf 130307766132933) (lf 1062970465587003434) (lf 130307766132933) (lf 130307766132933)) (lf 3227941)) (node (node (lf 14429642899) (lf 9150422825756193669166) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 8560280116893024223240) (lf 139101174472877) (lf 139101174472877)) (lf 1639378441399517228) (lf 3424615)) (node (node (lf 6510092317) (lf 139654620758136) (lf 6510092317) (lf 6510092317)) (node (lf 876635) (lf 8560280119092047478796) (lf 876635) (lf 876635)) (lf 16712114405) (lf 774711504212951080)) (node (node (lf 59927477723179) (lf 1071955127135223822) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832853147) (lf 14898937898) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634747966) (lf 6420241640352802766872))) (node (node (node (lf 13355835527) (lf 9297996775047603634216) (lf 13355835527) (lf 13355835527)) (node (lf 12416622761) (lf 8190984947447971807240) (lf 12416622761) (lf 12416622761)) (node (lf 108203214755541699262988326) (lf 8707863109667572662340) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375413)) (node (node (lf 102815008792731) (lf 9298194936729743179822) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 7305550241306580729868) (lf 12953575611) (lf 12953575611)) (lf 13503584176538450182222) (lf 3424627)) (node (node (lf 125905424130211) (lf 16577003528) (lf 125905424130211) (lf 125905424130211)) (node (lf 14698586323) (lf 108861181181966) (lf 14698586323) (lf 14698586323)) (lf 2023639) (lf 1116999921515298860)) (node (node (lf 129754989961356) (lf 17180917811) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510666338460) (lf 130855037943876) (lf 121510666338460) (lf 121510666338460)) (lf 70927023611969) (lf 116558433779736)))) (node (node (node (node (lf 286727) (lf 7084360458003596869660) (lf 286727) (lf 286727)) (node (lf 167130062766120) (lf 108863664209962) (lf 167130062766120) (lf 167130062766120)) (node (lf 6510338141) (lf 130857722298476) (lf 6510338141) (lf 6510338141)) (lf 3383707)) (node (node (lf 1155085) (lf 8412499018511429255212) (lf 1155085) (lf 1155085)) (node (lf 35738222026797) (lf 127552476479496) (lf 35738222026797) (lf 35738222026797)) (node (lf 1621361843598295080) (lf 9445804943405474496604) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3293509)) (node (node (lf 103364630364300) (lf 12885688384) (lf 103364630364300) (lf 103364630364300)) (node (lf 565315) (lf 8117306059743079727116) (lf 565315) (lf 565315)) (lf 2105577) (lf 3309953)) (node (node (lf 8486285992611741450374) (lf 1062947927477813256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609976631495) (lf 8560172033800502018062) (lf 122609976631495) (lf 122609976631495)) (lf 16846250171) (lf 16913031292))) (node (node (node (lf 7158066364012550996100) (lf 6420241643651337650206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759972) (lf 1071964475467087940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1876069) (lf 8707854084876131860516) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 1171597) (lf 9150539918246993887276) (lf 1171597) (lf 1171597)) (node (lf 106115557187757) (lf 1152996279987814408) (lf 106115557187757) (lf 106115557187757)) (lf 7449960491) (lf 3277145)) (node (node (lf 999886538786652302) (lf 126458199326806) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 7305793435686459179020) (lf 1630279) (lf 1630279)) (lf 2056371) (lf 878300893853155356)) (node (node (lf 90068884532267570048622602) (lf 1153019920293822476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8120967193) (lf 103365099356196) (lf 8120967193) (lf 8120967193)) (lf 141304224719069) (lf 7084252369413516525592))) (node (node (node (lf 4764803079) (lf 95668786282536) (lf 4764803079) (lf 4764803079)) (node (lf 1368215) (lf 1071984266676387944) (lf 1368215) (lf 1368215)) (node (lf 128108474179749) (lf 1153049056546455594) (lf 128108474179749) (lf 128108474179749)) (lf 3457321)) (node (node (lf 204809) (lf 8486367060699206123566) (lf 204809) (lf 204809)) (node (lf 139100905971869) (lf 8781650052977196253192) (lf 139100905971869) (lf 139100905971869)) (lf 16980484331) (lf 3195245)) (node (node (lf 1297089473536049180) (lf 1117009263874277460) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1925339) (lf 8560289126291302236172) (lf 1925339) (lf 1925339)) (lf 16980549845) (lf 13087604776)) (node (node (lf 7315234853) (lf 417834) (lf 7315234853) (lf 7315234853)) (node (lf 14698569883) (lf 17180917802) (lf 14698569883) (lf 14698569883)) (lf 140204578824415) (lf 7895981166252251250712))) (node (node (node (lf 1122313) (lf 8412580081105698816040) (lf 1122313) (lf 1122313)) (node (lf 12953526425) (lf 78074452492296) (lf 12953526425) (lf 12953526425)) (node (lf 128108608413863) (lf 8560280150977884684358) (lf 128108608413863) (lf 128108608413863)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 9297996781644673400884) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 9395585036) (lf 12819325103) (lf 12819325103)) (lf 16040943847) (lf 3375481)) (node (node (lf 125906229469349) (lf 806234502379896840) (lf 125906229469349) (lf 125906229469349)) (node (lf 1744981) (lf 129751902421006) (lf 1744981) (lf 1744981)) (lf 1153058410315284712) (lf 11678081070)) (node (node (lf 7449468971) (lf 846761396367941658) (lf 7449468971) (lf 7449468971)) (node (lf 69825498701911) (lf 127556637229126) (lf 69825498701911) (lf 69825498701911)) (lf 70926620958785) (lf 138548666662936)))) (node (node (node (node (lf 1106053) (lf 9150449837458353291292) (lf 1106053) (lf 1106053)) (node (lf 483379) (lf 127555362160682) (lf 483379) (lf 483379)) (node (lf 8657838173) (lf 8560136011600552755226) (lf 8657838173) (lf 8657838173)) (lf 3260681)) (node (node (lf 9887652997285959254020) (lf 6862999537914772619308) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33539064504349) (lf 8559982879317617229832) (lf 33539064504349) (lf 33539064504349)) (lf 15638257833) (lf 3227975)) (node (node (lf 120958896808076) (lf 1116998268757999680) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630403) (lf 9445471633052583362572) (lf 1630403) (lf 1630403)) (lf 811059) (lf 878300893584719896)) (node (node (lf 57727112224777) (lf 806222408020246540) (lf 57727112224777) (lf 57727112224777)) (node (lf 1108003719927611542) (lf 9445723835731228196878) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727732019261) (lf 1117009268907638868))) (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123072213014) (lf 999907980940656710) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 57731139018789) (lf 9445804912619148918820) (lf 57731139018789) (lf 57731139018789)) (lf 3195163)) (node (node (lf 5570256915) (lf 8486529189186280128556) (lf 5570256915) (lf 5570256915)) (node (lf 103916399665309) (lf 8560136001704948105224) (lf 103916399665309) (lf 103916399665309)) (lf 16040943843) (lf 3342685)) (node (node (lf 2080612377) (lf 16912449632) (lf 2080612377) (lf 2080612377)) (node (lf 127008023044231) (lf 8707745985290935238668) (lf 127008023044231) (lf 127008023044231)) (lf 9224480056518695862450) (lf 107212853477404)) (node (node (lf 3020251173) (lf 98415820488718) (lf 3020251173) (lf 3020251173)) (node (lf 1549304248956256280) (lf 127554355527716) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 139104664527037) (lf 86871619387416))) (node (node (node (lf 4764917767) (lf 9297942731852075089960) (lf 4764917767) (lf 4764917767)) (node (lf 4362543157) (lf 1112519965682810988) (lf 4362543157) (lf 4362543157)) (node (lf 134705543946405) (lf 8117459212916736180292) (lf 134705543946405) (lf 134705543946405)) (lf 3244331)) (node (node (lf 101165338640520) (lf 125356003328046) (lf 101165338640520) (lf 101165338640520)) (node (lf 9298010295745849426076) (lf 9445777875628221857800) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 139104127639725) (lf 3162479)) (node (node (lf 2886000675) (lf 1144052852273938528) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 9445777877827245113356) (lf 6375989319) (lf 6375989319)) (lf 16443416757) (lf 878297596391964716)) (node (node (lf 59926403915789) (lf 15570722920) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725987057693) (lf 129754989428796) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099733975230) (lf 7084333434206809341976))) (node (node (node (lf 1188972293469052934) (lf 11275075624) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16711622809) (lf 8190993954647226564616) (lf 16711622809) (lf 16711622809)) (node (lf 9076870068535266394278) (lf 8560289158177139441734) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)) (node (node (lf 4093878299) (lf 9371810779537410097204) (lf 4093878299) (lf 4093878299)) (node (lf 17114325151) (lf 122055186694156) (lf 17114325151) (lf 17114325151)) (lf 16040911023) (lf 3187075)) (node (node (lf 8412526040113757855906) (lf 846751500763291656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7852499029) (lf 738668407033200654) (lf 7852499029) (lf 7852499029)) (lf 1153058410315186360) (lf 1144009972192886830)) (node (node (lf 104465350049934) (lf 90163376373796) (lf 104465350049934) (lf 104465350049934)) (node (lf 105785658228184424664186958) (lf 122060555403356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17249067261) (lf 9150539907251877609496)))) (node (node (node (node (lf 1597573) (lf 139648446742556) (lf 1597573) (lf 1597573)) (node (lf 1532083) (lf 140746078707754) (lf 1532083) (lf 1532083)) (node (lf 6913040483) (lf 9445804907121590779930) (lf 6913040483) (lf 6913040483)) (lf 3195149)) (node (node (lf 774704907278172292) (lf 9297996777246626889772) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35738221977629) (lf 8781388844198808289288) (lf 35738221977629) (lf 35738221977629)) (lf 16712016041) (lf 3162443)) (node (node (lf 2080563215) (lf 9298194946625347829824) (lf 2080563215) (lf 2080563215)) (node (lf 1459212463387459588) (lf 999876089398771724) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2007267) (lf 954870333587488792)) (node (node (lf 828755251310133384) (lf 135799081615372) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120885333) (lf 107762474844186) (lf 8120885333) (lf 8120885333)) (lf 114852675792889672658419772) (lf 139647305891936))) (node (node (node (lf 9463472261) (lf 6420241649148895789096) (lf 9463472261) (lf 9463472261)) (node (lf 1515671) (lf 1071965574978715718) (lf 1515671) (lf 1515671)) (node (lf 128108474425541) (lf 1044942872669356074) (lf 128108474425541) (lf 128108474425541)) (lf 3244321)) (node (node (lf 1237015) (lf 98967723868206) (lf 1237015) (lf 1237015)) (node (lf 106115557138605) (lf 8781532959386884407304) (lf 106115557138605) (lf 106115557138605)) (lf 68726792478821) (lf 3342687)) (node (node (lf 6509813785) (lf 139653278580836) (lf 6509813785) (lf 6509813785)) (node (lf 1035945575395639430) (lf 8560181039900245147660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121131061) (lf 864777999202385950)) (node (node (lf 33538124898341) (lf 882803942785318926) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376087579) (lf 12616957994) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345131196) (lf 92369177608216))) (node (node (node (lf 11208302727) (lf 8412526037910170271784) (lf 11208302727) (lf 11208302727)) (node (lf 8120705081) (lf 76974940848136) (lf 8120705081) (lf 8120705081)) (node (lf 9003074083391570215076) (lf 8707854102468317904964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 139649654702126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358271) (lf 78074720927756) (lf 8523358271) (lf 8523358271)) (lf 139104127590573) (lf 3309935)) (node (node (lf 29140078370853) (lf 806222407751811080) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989263) (lf 90169483231246) (lf 6375989263) (lf 6375989263)) (lf 974935) (lf 13087637548)) (node (node (lf 130303739076749) (lf 16577822828) (lf 130303739076749) (lf 130303739076749)) (node (lf 12839492374438441811996) (lf 120959433146436) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841377) (lf 98966247473176))) (node (node (node (lf 756688309476966532) (lf 139649252048936) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 94905178124558541550665770) (lf 84671522357256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 8560289170271767347292) (lf 1908841) (lf 1908841)) (lf 3277117)) (node (node (lf 4093878285) (lf 864793389479493690) (lf 4093878285) (lf 4093878285)) (node (lf 8657575997) (lf 140746884644876) (lf 8657575997) (lf 8657575997)) (lf 140203773485231) (lf 3416479)) (node (node (lf 8412526040113757855876) (lf 1112497968739041288) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 120960574963908) (lf 8707601871202370748430) (lf 120960574963908) (lf 120960574963908)) (lf 8523833403) (lf 1116998270033264704)) (node (node (lf 1071961176664227982) (lf 990882084149420068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 140202699612319) (lf 140752253354076) (lf 140202699612319) (lf 140202699612319)) (lf 17249050817) (lf 6420178592157042720796))))) (node (node (node (node (node (lf 286725) (lf 7084306414808068325404) (lf 286725) (lf 286725)) (node (lf 1369129474180087848) (lf 103358119960618) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1144036915530088606) (lf 129757942218856) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3252619)) (node (node (lf 1155211) (lf 7084333445201925619756) (lf 1155211) (lf 1155211)) (node (lf 1126004372998078618) (lf 108860778528776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1621361843598311524) (lf 9445777921807710224476) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195205)) (node (node (lf 121506572230797) (lf 1135009369001033786) (lf 121506572230797) (lf 121506572230797)) (node (lf 140750441922744) (lf 738667307521572876) (lf 140750441922744) (lf 140750441922744)) (lf 17248919785) (lf 3408255)) (node (node (lf 15503532199) (lf 1112511162878771208) (lf 15503532199) (lf 15503532199)) (node (lf 1761367) (lf 1044913185855193102) (lf 1761367) (lf 1761367)) (lf 17114816747) (lf 1138784))) (node (node (node (lf 1204363) (lf 9372062967922403770396) (lf 1204363) (lf 1204363)) (node (lf 11363716799950966136882) (lf 1071960077420576828) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15772475619) (lf 8117450188125295378468) (lf 15772475619) (lf 15772475619)) (lf 3162383)) (node (node (lf 9961593105864873598986) (lf 139649520484396) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 68723570810925) (lf 1044909887320309768) (lf 68723570810925) (lf 68723570810925)) (lf 8255283307) (lf 3424599)) (node (node (lf 122606218043535) (lf 14227865684) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561454579844) (lf 7231970430594467725324) (lf 116561454579844) (lf 116561454579844)) (lf 2023603) (lf 711654512359882780)) (node (node (lf 32438747504683) (lf 1044933529236733964) (lf 32438747504683) (lf 32438747504683)) (node (lf 8120967253) (lf 129752707727386) (lf 8120967253) (lf 8120967253)) (lf 139105067180253) (lf 1144052856904466556))) (node (node (node (lf 13221798021) (lf 9150359772062875484200) (lf 13221798021) (lf 13221798021)) (node (lf 1564839) (lf 1153042462899437660) (lf 1564839) (lf 1564839)) (node (lf 130307766132901) (lf 1153042459476590634) (lf 130307766132901) (lf 130307766132901)) (lf 3309861)) (node (node (lf 14429708439) (lf 9297996778346138517550) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472861) (lf 8707854069482969071624) (lf 139101174472861) (lf 139101174472861)) (lf 13429788191944845590572) (lf 3457383)) (node (node (lf 6510092313) (lf 139654889193596) (lf 6510092313) (lf 6510092313)) (node (lf 12175328519692063621130) (lf 8707854071681992327180) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114389) (lf 878296496611885096)) (node (node (lf 59926403964941) (lf 1153019920428040206) (lf 59926403964941) (lf 59926403964941)) (node (lf 14967070931) (lf 15570108458) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634616894) (lf 7084324427007554584600))) (node (node (node (lf 13355901063) (lf 9371783751342576058408) (lf 13355901063) (lf 13355901063)) (node (lf 12416622745) (lf 8559919828922833928200) (lf 12416622745) (lf 12416622745)) (node (lf 128108608643271) (lf 8781650085962545086532) (lf 128108608643271) (lf 128108608643271)) (lf 3391797)) (node (node (lf 6862900449933387776138) (lf 9298276001523035996206) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 8559928838321111941132) (lf 12953575599) (lf 12953575599)) (lf 13503584176538450182190) (lf 3473779)) (node (node (lf 99517413531813) (lf 693629112828510216) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295916691) (lf 120955809267726) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 878300895061114926)) (node (node (lf 1062952877763625100) (lf 17180917879) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 138553297944732) (lf 140750642741316) (lf 138553297944732) (lf 138553297944732)) (lf 70926889590881) (lf 117657945423896)))) (node (node (node (node (lf 286739) (lf 7084387479601361141788) (lf 286739) (lf 286739)) (node (lf 167130062749736) (lf 120952453488682) (lf 167130062749736) (lf 167130062749736)) (node (lf 8657838175) (lf 140753327095916) (lf 8657838175) (lf 8657838175)) (lf 3178761)) (node (node (lf 1206980094170578948) (lf 8486285994806401679404) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35738222026781) (lf 129751499767816) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257893) (lf 8707908159957497610334) (lf 15638257893) (lf 15638257893)) (lf 3342661)) (node (node (lf 120956816408716) (lf 136352327729216) (lf 120956816408716) (lf 120956816408716)) (node (lf 581699) (lf 8191093036038052151308) (lf 581699) (lf 581699)) (lf 140753462198504) (lf 878287699444989976)) (node (node (lf 1384489) (lf 1071955126732570632) (lf 1384489) (lf 1384489)) (node (lf 122609976533143) (lf 8707745986390446866446) (lf 122609976533143) (lf 122609976533143)) (lf 16846119099) (lf 17047249022))) (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (node (lf 1098981675520925874) (lf 1153029268759904324) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 59930162520133) (lf 8781641061171104284708) (lf 59930162520133) (lf 59930162520133)) (lf 3293455)) (node (node (lf 1171593) (lf 963864884700430380) (lf 1171593) (lf 1171593)) (node (lf 106115557187741) (lf 7231970428395444469768) (lf 106115557187741) (lf 106115557187741)) (lf 16040960235) (lf 3178845)) (node (node (lf 999903581552459926) (lf 136353804124246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736550504854511682) (lf 8117450174931155845132) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1859795) (lf 878307490923020316)) (node (node (lf 90068884532266470469812234) (lf 9529876494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1549304248956272724) (lf 107763145932836) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304224653533) (lf 85772107743256))) (node (node (node (lf 1543626759) (lf 8412499016312405999656) (lf 1543626759) (lf 1543626759)) (node (lf 2023591) (lf 1153049059969204328) (lf 2023591) (lf 2023591)) (node (lf 134706081079493) (lf 1153052355081388074) (lf 134706081079493) (lf 134706081079493)) (lf 3522857)) (node (node (lf 466969) (lf 9298023799943902789678) (lf 466969) (lf 466969)) (node (lf 139100905906333) (lf 9445732839631948070920) (lf 139100905906333) (lf 139100905906333)) (lf 15906726061) (lf 3244397)) (node (node (lf 1297089473536049176) (lf 1117010363385905238) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1794187) (lf 8707863078881247084556) (lf 1794187) (lf 1794187)) (lf 16980549813) (lf 107213658783784)) (node (node (lf 4094009357) (lf 1466410) (lf 4094009357) (lf 4094009357)) (node (lf 16846119067) (lf 107764756545596) (lf 16846119067) (lf 16846119067)) (lf 140204578693311) (lf 774702705234247704))) (node (node (node (lf 9740061028098481635332) (lf 9150449844055423057960) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711688377) (lf 6051171642093026263048) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526599) (lf 8707854103567829532742) (lf 131407143526599) (lf 131407143526599)) (lf 3424567)) (node (node (lf 8043618172539877081226) (lf 864790090944610356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 107761535320076) (lf 12819325087) (lf 12819325087)) (lf 17114718443) (lf 3408249)) (node (node (lf 125905424130181) (lf 1112479277041090568) (lf 125905424130181) (lf 125905424130181)) (node (lf 6241820755) (lf 130851414065166) (lf 6241820755) (lf 6241820755)) (lf 9445854497302812360888) (lf 95666840535086)) (node (node (lf 7449468943) (lf 846775146571595802) (lf 7449468943) (lf 7449468943)) (node (lf 53332690001951) (lf 129755660517446) (lf 53332690001951) (lf 53332690001951)) (lf 14167680482238421270592) (lf 139648178307096)))) (node (node (node (node (lf 1138821) (lf 9298023790048298139676) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 129754385449002) (lf 417827) (lf 417827)) (node (lf 794717) (lf 9445624763136495632410) (lf 794717) (lf 794717)) (lf 3293449)) (node (node (lf 10537246853) (lf 7084360466799689891884) (lf 10537246853) (lf 10537246853)) (node (lf 68723570860085) (lf 8781343808202534502408) (lf 68723570860085) (lf 68723570860085)) (lf 16712016101) (lf 3260743)) (node (node (lf 1302559) (lf 1135012667535917120) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 846753699786473484) (lf 1728707) (lf 1728707)) (lf 111830139851395718072385586) (lf 864774700667502616)) (node (node (lf 7046766601) (lf 806229005090111500) (lf 7046766601) (lf 7046766601)) (node (lf 1108007568553853078) (lf 8707908115977032499214) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889492573) (lf 136348770959456))) (node (node (node (lf 2483134469) (lf 10603986974) (lf 2483134469) (lf 2483134469)) (node (lf 1515699) (lf 1044943977214443590) (lf 1515699) (lf 1515699)) (node (lf 64328745918533) (lf 1062952873400696874) (lf 64328745918533) (lf 64328745918533)) (lf 3277083)) (node (node (lf 10403111059) (lf 9150611975841031946284) (lf 10403111059) (lf 10403111059)) (node (lf 103916399599773) (lf 8781496930589865377800) (lf 103916399599773) (lf 103916399599773)) (lf 16846282987) (lf 3162463)) (node (node (lf 4362330141) (lf 17046683744) (lf 4362330141) (lf 4362330141)) (node (lf 126458200121538) (lf 8781532961585907662860) (lf 126458200121538) (lf 126458200121538)) (lf 2007157) (lf 1026927927893983260)) (node (node (lf 4094009387) (lf 135799215833102) (lf 4094009387) (lf 4094009387)) (node (lf 1794139) (lf 129753378816036) (lf 1794139) (lf 1794139)) (lf 139104664395965) (lf 711652310450946072))) (node (node (node (lf 4765048839) (lf 9371729708147047514152) (lf 4765048839) (lf 4765048839)) (node (lf 3825639465) (lf 1153051258992459884) (lf 3825639465) (lf 3825639465)) (node (lf 9003074085041039229124) (lf 8191246189211708604484) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309867)) (node (node (lf 101165338640520) (lf 126455514972206) (lf 101165338640520) (lf 101165338640520)) (node (lf 9298023808193998979228) (lf 8781713103371979554824) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16980484325) (lf 3211631)) (node (node (lf 15235063971) (lf 9372081032898448162936) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 9445795892225754628108) (lf 7449731143) (lf 7449731143)) (lf 991351) (lf 864785695783780396)) (node (node (lf 59927477723149) (lf 16577790056) (lf 59927477723149) (lf 59927477723149)) (node (lf 12839492374438441861204) (lf 130854501072956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881518900173848766) (lf 95667712540696))) (node (node (node (lf 1188972293469052932) (lf 125355600674856) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1531963) (lf 8559928836122088685576) (lf 1531963) (lf 1531963)) (node (lf 9076843046387410583718) (lf 8707863110767084290118) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)) (node (node (lf 6241361947) (lf 139650057355316) (lf 6241361947) (lf 6241361947)) (node (lf 1581121) (lf 127552744914956) (lf 1581121) (lf 1581121)) (lf 17114718383) (lf 3219847)) (node (node (lf 8412490009117514285188) (lf 846775145363636232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327672045637) (lf 6936714440123032567822) (lf 64327672045637) (lf 64327672045637)) (lf 8523849851) (lf 1144021519413788718)) (node (node (lf 130854635823270) (lf 98417296883748) (lf 130854635823270) (lf 130854635823270)) (node (lf 105784551419033653416149022) (lf 127558113624156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305) (lf 963853889584152600)))) (node (node (node (node (lf 1138823) (lf 1116978477548699676) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 140749501890602) (lf 1466531) (lf 1466531)) (node (lf 7181475939) (lf 882795691481841700) (lf 7181475939) (lf 7181475939)) (lf 3244301)) (node (node (lf 1171471) (lf 105564659515436) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 9445471630853560107016) (lf 68723839311925) (lf 68723839311925)) (lf 1117020816129425576) (lf 3195211)) (node (node (lf 4228112399) (lf 9371981922920320254016) (lf 4228112399) (lf 4228112399)) (node (lf 1459221259480481796) (lf 1044912086343565324) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2007251) (lf 83572212629528)) (node (node (lf 1044936279962468516) (lf 846775145632071692) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839167513) (lf 108861986488346) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658288700) (lf 139651063988320))) (node (node (node (lf 11074084997) (lf 7084324435803647606824) (lf 11074084997) (lf 11074084997)) (node (lf 2023609) (lf 1153030368271532102) (lf 2023609) (lf 2023609)) (node (lf 130307497681093) (lf 1071964470836232234) (lf 130307497681093) (lf 130307497681093)) (lf 3277089)) (node (node (lf 5838725143) (lf 9150395804158429397038) (lf 5838725143) (lf 5838725143)) (node (lf 106115557138589) (lf 8560181037701221892104) (lf 106115557138589) (lf 106115557138589)) (lf 68726792429613) (lf 3457381)) (node (node (lf 6510092319) (lf 136354877866086) (lf 6510092319) (lf 6510092319)) (node (lf 647235) (lf 8707754992490189996044) (lf 647235) (lf 647235)) (lf 8389566565) (lf 13087522846)) (node (node (lf 24741897609229) (lf 891811142040076302) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967087323) (lf 13153894442) (lf 14967087323) (lf 14967087323)) (lf 9335178535360133824700) (lf 7895963151853741735960))) (node (node (node (lf 13355786375) (lf 9297969753449839362088) (lf 13355786375) (lf 13355786375)) (node (lf 8120639529) (lf 6051162634893771505672) (lf 8120639529) (lf 8120639529)) (node (lf 9003074085041038983332) (lf 8781641078763290329156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244337)) (node (node (lf 85232590957989897477251082) (lf 954858784957300782) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341883) (lf 6051171644292049518604) (lf 8523341883) (lf 8523341883)) (lf 1135037413930598572) (lf 3342703)) (node (node (lf 55528894308389) (lf 9127223304) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731087) (lf 9529802766) (lf 7449731087) (lf 7449731087)) (lf 2040055) (lf 94567328907308)) (node (node (lf 130304812884109) (lf 15972810803) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510733455517) (lf 122058944790596) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841345) (lf 105563317338136))) (node (node (node (lf 106507) (lf 1026913080728879144) (lf 106507) (lf 106507)) (node (lf 94905178124557991190806554) (lf 90169080578056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 8707863122861712195676) (lf 66527500755045) (lf 66527500755045)) (lf 3309885)) (node (node (lf 6241361933) (lf 9150449853951027707962) (lf 6241361933) (lf 6241361933)) (node (lf 1056833) (lf 7231817308207136849932) (lf 1056833) (lf 1056833)) (lf 1144045712696983726) (lf 3473789)) (node (node (lf 3154452519) (lf 990866690986631176) (lf 3154452519) (lf 3154452519)) (node (lf 134155184283858) (lf 9445471634152094990350) (lf 134155184283858) (lf 134155184283858)) (lf 17114833147) (lf 1135014321366990912)) (node (node (lf 3154485289) (lf 1062947929356861476) (lf 3154485289) (lf 3154485289)) (node (lf 140202699579551) (lf 127558247841886) (lf 140202699579551) (lf 140202699579551)) (lf 17249018049) (lf 7084261378811794538524))))) (node (node (node (node (node (lf 90119) (lf 94568469331996) (lf 90119) (lf 90119)) (node (lf 167128854790184) (lf 103366105989162) (lf 167128854790184) (lf 167128854790184)) (node (lf 6510338141) (lf 130857453863016) (lf 6510338141) (lf 6510338141)) (lf 3318163)) (node (node (lf 1171595) (lf 95669054717996) (lf 1171595) (lf 1171595)) (node (lf 1548349) (lf 120955406614536) (lf 1548349) (lf 1548349)) (node (lf 1621353597059760168) (lf 8781713149551467921500) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3227973)) (node (node (lf 121508719730843) (lf 9298185936127558189114) (lf 121508719730843) (lf 121508719730843)) (node (lf 140750441906360) (lf 7231862344203410636812) (lf 140750441906360) (lf 140750441906360)) (lf 1941737) (lf 3441023)) (node (node (lf 15503515811) (lf 1044933528968298504) (lf 15503515811) (lf 15503515811)) (node (lf 6376054855) (lf 7231970431693979353102) (lf 6376054855) (lf 6376054855)) (lf 17114816731) (lf 1597536))) (node (node (node (lf 1597587) (lf 9372080982320913285148) (lf 1597587) (lf 1597587)) (node (lf 103916265447589) (lf 891820490371940420) (lf 103916265447589) (lf 103916265447589)) (node (lf 15504007331) (lf 8707745998485074772004) (lf 15504007331) (lf 15504007331)) (lf 3211535)) (node (node (lf 10671480967) (lf 7896161321232462676012) (lf 10671480967) (lf 10671480967)) (node (lf 95507501207548606221221916) (lf 1062924286098227208) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 7315742763) (lf 3211609)) (node (node (lf 122608365592719) (lf 139652204838996) (lf 122608365592719) (lf 122608365592719)) (node (lf 125357547602052) (lf 7305757406889440149516) (lf 125357547602052) (lf 125357547602052)) (lf 2056419) (lf 878294296783290396)) (node (node (lf 90067113590792198824411146) (lf 1062947927746248716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510256153) (lf 130852219371546) (lf 6510256153) (lf 6510256153)) (lf 139105067180221) (lf 5829873772398985314328))) (node (node (node (lf 1105927) (lf 6641611585233067819048) (lf 1105927) (lf 1105927)) (node (lf 1564823) (lf 1071978769118249054) (lf 1564823) (lf 1564823)) (node (lf 134705812644037) (lf 1071978764487606314) (lf 134705812644037) (lf 134705812644037)) (lf 3326245)) (node (node (lf 14429642887) (lf 105564793733166) (lf 14429642887) (lf 14429642887)) (node (lf 103915996946589) (lf 9445723832432693313544) (lf 103915996946589) (lf 103915996946589)) (lf 1639378441399468076) (lf 3309929)) (node (node (lf 1297071879068287000) (lf 963886874932985940) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1794243) (lf 8781641047976964751372) (lf 1794243) (lf 1794243)) (lf 16712114357) (lf 783718703467708456)) (node (node (lf 4094009381) (lf 12013830180) (lf 4094009381) (lf 4094009381)) (node (lf 16846151899) (lf 15838576682) (lf 16846151899) (lf 16846151899)) (lf 141304358985951) (lf 94568200896536))) (node (node (node (lf 13356032135) (lf 105564391079976) (lf 13356032135) (lf 13356032135)) (node (lf 16711622837) (lf 8781280757807751200776) (lf 16711622837) (lf 16711622837)) (node (lf 131407277777095) (lf 9445804930211334963268) (lf 131407277777095) (lf 131407277777095)) (lf 3473717)) (node (node (lf 8043492070650799079562) (lf 7084387492795500675124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 84671790792716) (lf 12953575583) (lf 12953575583)) (lf 13503516619794991923246) (lf 3539315)) (node (node (lf 95119098552453) (lf 806229004821676040) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698602707) (lf 122055320911886) (lf 14698602707) (lf 14698602707)) (lf 8658034793) (lf 864786795295408174)) (node (node (lf 1433647) (lf 738675004706947098) (lf 1433647) (lf 1433647)) (node (lf 1135028616763703452) (lf 120959567364166) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590849) (lf 10201333784)))) (node (node (node (node (lf 548883) (lf 105563585773596) (lf 548883) (lf 548883)) (node (lf 1466419) (lf 120958292295722) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 140753461313646) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 1206988890263601156) (lf 9150368781461153497132) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 68723839311931) (lf 130851011411976) (lf 68723839311931) (lf 68723839311931)) (node (lf 128108608659625) (lf 9445804944504986124382) (lf 128108608659625) (lf 128108608659625)) (lf 3162439)) (node (node (lf 120958896808090) (lf 138551351017536) (lf 120958896808090) (lf 120958896808090)) (node (lf 680003) (lf 8707601870102859120652) (lf 680003) (lf 680003)) (lf 1007733) (lf 711652313336627224)) (node (node (lf 2751766537) (lf 1153019920025387016) (lf 2751766537) (lf 2751766537)) (node (lf 1108007568553951430) (lf 8781532962685419290638) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9372081034554964132026) (lf 963886881576763476))) (node (node (node (lf 872488965) (lf 864777996316704798) (lf 872488965) (lf 872488965)) (node (lf 1098979476296319140) (lf 990900775847247923) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930430971973) (lf 8707863092075386617892) (lf 59930430971973) (lf 59930430971973)) (lf 3326223)) (node (node (lf 1155209) (lf 9150548925446248644652) (lf 1155209) (lf 1155209)) (node (lf 139101174472891) (lf 7305757404690416893960) (lf 139101174472891) (lf 139101174472891)) (lf 15906726115) (lf 3195229)) (node (node (lf 999903581552459918) (lf 139652339056726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027664488512300269574) (lf 8191237151226128269324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859763) (lf 954870333855924252)) (node (node (lf 90068884532267569981440010) (lf 12013649934) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1549291054145634328) (lf 108862657576996) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224522429) (lf 702645111196188696))) (node (node (node (lf 2617368583) (lf 8486285992607378423848) (lf 2617368583) (lf 2617368583)) (node (lf 2023575) (lf 1153057309863182440) (lf 2023575) (lf 2023575)) (node (lf 134706081079461) (lf 8560172059089269456956) (lf 134706081079461) (lf 134706081079461)) (lf 3162411)) (node (node (lf 10268885128) (lf 9371810776238875213870) (lf 10268885128) (lf 10268885128)) (node (lf 7084401006900703232156) (lf 8707908112678497615880) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 139104127639781) (lf 3309933)) (node (node (lf 1297089473536032792) (lf 1135043453861691488) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1925259) (lf 8781650055176219508748) (lf 1925259) (lf 1925259)) (lf 16443547861) (lf 1116999921246863400)) (node (node (lf 7315365933) (lf 12616958003) (lf 7315365933) (lf 7315365933)) (node (lf 1810525) (lf 108864268189756) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334) (lf 9150359763266782461976))) (node (node (node (lf 1188963496369373188) (lf 9298023796645367906344) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416524441) (lf 639585916695986184) (lf 12416524441) (lf 12416524441)) (node (lf 131407143297191) (lf 8781641079862801956934) (lf 131407143297191) (lf 131407143297191)) (lf 3473719)) (node (node (lf 1286173) (lf 9150449850652492824628) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 108861046964236) (lf 17114325179) (lf 17114325179)) (lf 16040943791) (lf 3449251)) (node (node (lf 125906229502117) (lf 74770213584904) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132995625029) (lf 140747018862606) (lf 51132995625029) (lf 51132995625029)) (lf 1153058410315284664) (lf 107214061436974)) (node (node (lf 61026049810447) (lf 891811142845382682) (lf 61026049810447) (lf 61026049810447)) (node (lf 69825498701855) (lf 130855172161606) (lf 69825498701855) (lf 69825498701855)) (lf 14167680482238152835136) (lf 7896161310237346398232)))) (node (node (node (node (lf 1204357) (lf 9371810766343270563868) (lf 1204357) (lf 1204357)) (node (lf 417811) (lf 130853897093162) (lf 417811) (lf 417811)) (node (lf 8657838173) (lf 8707854079378573721626) (lf 8657838173) (lf 8657838173)) (lf 3326217)) (node (node (lf 11610988677) (lf 9297969755648862617644) (lf 11610988677) (lf 11610988677)) (node (lf 68723570860077) (lf 9445426594857286320136) (lf 68723570860077) (lf 68723570860077)) (lf 15638241449) (lf 3293511)) (node (node (lf 2080595983) (lf 1144019866924875840) (lf 2080595983) (lf 2080595983)) (node (lf 1859779) (lf 882782497342308364) (lf 1859779) (lf 1859779)) (lf 2023669) (lf 10201686040)) (node (node (lf 89464347826474012186542088) (lf 806234502648332300) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9076798001593970114710) (lf 8781695092272004923406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889492541) (lf 136352529055840))) (node (node (node (lf 4630618117) (lf 139648580960286) (lf 4630618117) (lf 4630618117)) (node (lf 1564857) (lf 1112516664597741638) (lf 1564857) (lf 1564857)) (node (lf 59930162274341) (lf 990899676335603754) (lf 59930162274341) (lf 59930162274341)) (lf 3178785)) (node (node (lf 14161240211) (lf 6862999539014284247086) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021037) (lf 8560172030501967134728) (lf 139100906021037) (lf 139100906021037)) (lf 1126030764565946594) (lf 3277151)) (node (node (lf 6509813789) (lf 126459138850916) (lf 6509813789) (lf 6509813789)) (node (lf 117661100425350) (lf 9445615748240659480588) (lf 117661100425350) (lf 117661100425350)) (lf 8389599349) (lf 783713205909569566)) (node (node (lf 3020251149) (lf 846775145766289422) (lf 3020251149) (lf 3020251149)) (node (lf 6376104027) (lf 130852890460196) (lf 6376104027) (lf 6376104027)) (lf 139104127525053) (lf 6346436649659320827928))) (node (node (node (lf 9597689991) (lf 6862999535715749363752) (lf 9597689991) (lf 9597689991)) (node (lf 8120639541) (lf 1153052358504087662) (lf 8120639541) (lf 8120639541)) (node (lf 9003074085041039229092) (lf 8560181070686570725444) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326251)) (node (node (lf 12349284488) (lf 136351119769646) (lf 12349284488) (lf 12349284488)) (node (lf 4362592315) (lf 9445795890026731372552) (lf 4362592315) (lf 4362592315)) (lf 15906676909) (lf 3244399)) (node (node (lf 1017911383462019235) (lf 135802302988339) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5302181903) (lf 9445804899425009385484) (lf 5302181903) (lf 5302181903)) (lf 1040503) (lf 878307491996762156)) (node (node (lf 103915460010125) (lf 15838576691) (lf 103915460010125) (lf 103915460010125)) (node (lf 12839366271999406669852) (lf 140750105870396) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105473) (lf 7822203197156533583896))) (node (node (node (lf 11342520455) (lf 126455112319016) (lf 11342520455) (lf 11342520455)) (node (lf 33539064422427) (lf 8781289765007005958152) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266164902) (lf 8781650087062056714310) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875)) (node (node (lf 33537051025421) (lf 1135006070466150452) (lf 33537051025421) (lf 33537051025421)) (node (lf 532541) (lf 129751768203276) (lf 532541) (lf 532541)) (lf 140203773485287) (lf 3375485)) (node (node (lf 8412526037914533249156) (lf 882803942382665736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510330785989) (lf 7231862345302922264590) (lf 121510330785989) (lf 121510330785989)) (lf 8389615723) (lf 13087801408)) (node (node (lf 130853629116558) (lf 882803944261713956) (lf 130853629116558) (lf 130853629116558)) (node (lf 140202699612375) (lf 129757136912476) (lf 140202699612375) (lf 140202699612375)) (lf 17249067201) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204359) (lf 1134992876326617116) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 990895278289027123) (lf 1466515) (lf 1466515)) (node (lf 7181492323) (lf 990882084149346340) (lf 7181492323) (lf 7181492323)) (lf 3260685)) (node (node (lf 9961448981879698046982) (lf 9150449846254446313516) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35738221912093) (lf 882780298319052808) (lf 35738221912093) (lf 35738221912093)) (lf 1925227) (lf 3244363)) (node (node (lf 6375596047) (lf 9298276011418640646208) (lf 6375596047) (lf 6375596047)) (node (lf 11953940565910645915652) (lf 1062926485121482764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007219) (lf 107212585041944)) (node (node (lf 1044928033423917192) (lf 882803942651101196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8120967255) (lf 120956614574106) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672121417788) (lf 1135043458626453624))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (node (lf 1564851) (lf 1044956071842349148) (lf 1564851) (lf 1564851)) (node (lf 130307497681061) (lf 999907975236206634) (lf 130307497681061) (lf 130307497681061)) (lf 3293473)) (node (node (lf 10671562903) (lf 9297969756748374245422) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472885) (lf 8707754990291166740488) (lf 139101174472885) (lf 139101174472885)) (lf 1639378441399517284) (lf 3359079)) (node (node (lf 4362313753) (lf 139653412798566) (lf 4362313753) (lf 4362313753)) (node (lf 745551) (lf 9445624755439914237964) (lf 745551) (lf 745551)) (lf 8389566517) (lf 86870747512862)) (node (node (lf 59926403964965) (lf 1044933529370951694) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832853203) (lf 13288128554) (lf 14832853203) (lf 14832853203)) (lf 2089087) (lf 756688306724732952))) (node (node (node (lf 10134610055) (lf 7084387486198430908456) (lf 10134610055) (lf 10134610055)) (node (lf 8120639513) (lf 630578717441228808) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 9445723865418042146884) (lf 1892455) (lf 1892455)) (lf 3309873)) (node (node (lf 85232590957988797898440714) (lf 1116988373153349678) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228243487) (lf 639588115719241740) (lf 4228243487) (lf 4228243487)) (lf 1957999) (lf 3482023)) (node (node (lf 88253503491431971867082756) (lf 12013600776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102157552558725185994768402) (lf 103363622961166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2089207) (lf 107213927219244)) (node (node (lf 129754989961380) (lf 15973376110) (lf 129754989961380) (lf 129754989961380)) (node (lf 139103053717661) (lf 127556503011396) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808609) (lf 864774697781821464))) (node (node (node (lf 122891) (lf 1144006672785342504) (lf 122891) (lf 122891)) (node (lf 138001394393243) (lf 9127149576) (lf 138001394393243) (lf 138001394393243)) (node (lf 57731273498665) (lf 8781650099156684619868) (lf 57731273498665) (lf 57731273498665)) (lf 3350935)) (node (node (lf 6241624093) (lf 9298023806540972556346) (lf 6241624093) (lf 6241624093)) (node (lf 106115624304824) (lf 8191048000041778364428) (lf 106115624304824) (lf 106115624304824)) (lf 1958125) (lf 3539325)) (node (node (lf 6912548903) (lf 990890333439754248) (lf 6912548903) (lf 6912548903)) (node (lf 134154714497220) (lf 846754799298101262) (lf 134154714497220) (lf 134154714497220)) (lf 16980599019) (lf 1144019867797536832)) (node (node (lf 4362461229) (lf 1071946878650048548) (lf 4362461229) (lf 4362461229)) (node (lf 139652943790294) (lf 129757271130206) (lf 139652943790294) (lf 139652943790294)) (lf 1157564759124410560) (lf 86871887822876))))))
set_option maxRecDepth 524288 in
private def p20679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158c1ca47f7862236c2292c5251a7d126624c87f68f2b0c443ca4db586d60f8a35bc6d90d6d36ce342860e9b6301141bc84530651369e1e08da68db71ae436d4daf8876111c2994605806e074c21b860480b3016402d82509b5b12842744dab8d9a130230bc67f0c2d36a62b3893082f7032c20a814e82e7012c3a9401982f600640b94da7877e14ca6d2c0370c09368e00d83508ce308cc34086708c671bd43194da183c605ea192c31106492c560e88b149b3f06540394d9d8c1e186e37a861a9b3705a40cf4d9985fa2f5a61ac1d1036e30d26cbc311008a0c9a6cac02f1af52c560dc8b148d631ac436c86889b270ef41f14d918b0e174a6c7c02f032a023c66a820c9b1b33541044d8b8c361bd43078753819601ba3a2c7450eae08043a94d8981562be26c3c41707b136162cb85991725360e31e81469b030bdc1044d7f81562db2361c6ef0d85198633f86609afb0d842994d7b832a32e26bcc02102e91b2e36586f51a9d35de21584c09aeb00dc21786049ae710541eb4d71832a35be06580729adb046420780cb029135ae01183508c23079c10440758dd21844039c075000201ca6b4c3711a15325e64b826b048e0bfa6b3c6110dd21972687cccf085e343a6b0c3111ac20f826b2c37906ee12d26b1c61f0c7a053a6b0c37906ee357a1c9c3ff0ac603141c946a58dde1a92141c21b050518c631886f30c6d357e25a83509a13158c68444b5896a12cc2994d5d85ee052a6adc02706a1160e2c182829ab30c5c2994d57881e032c0a748638dea355a33cc6f50cf12176431828910b9355e36584c29aab10241ec4d5399a61b2233dc6d90cf535460e781cd1679188e33f86228c7b1b6431e4d4f8cb60822327c64f0de61962357c6f50d5d353636186ef0e0d352e2b183929a930ef42014d478a9616ea6a2c02f011d350e1a081d4880b158c2af84049a83158c2af83fe9a7f090429784728d8f1b1c18e4d3d805e01c231ac6d90c6934ee01f807a9a73017419c4d378fda0eac4a141d59a66023a080c59903aa04042618c9f012134d610f821d005534ce64f84c29a63063c0af4cd9805e065466c4d2f88ce0ce232fc6b90cbd00960128017013534b664f84c08d9f1ae43674d2b84de0352694c34b0801349e27683509a4b030c1c84cef8abe0bbc67745d38abe174a691c2b70b0616ea116c21904ca08b2690c1511939189631286f30c191a8635083448adf15742b74cb58dd218422b9c55d0ae51c561a684030e2a0ffa3bcc6270e7f1bd4365473b8aba32d238ec27319691c56044808705ce0314094470f8e1e1de439f871c8e1f1cec38787148e77051439d4d1f85d217dc1824d1d817e034268dc089010e346611d823702511c0e05f8129046e0342380c7030e01345e2ae82710ad934561dd812101b5344e12383048ebb1db40d2875c9a23189c342c6f50d09343e366831c9a1b328c30c4d0b8616341601b8d05011934261b083929a0f0c2c0478d058636340e311867f0d19340634986e90c5119ce38186728e1f04f4387473f8272051439f4cff95da03c45cd4cf981e22e9a67bc54909aa16e267ac2e706091dfe0428cf487070e0c67b877e8cd30bbc67c46098c1219a2112c211044933f62af857d0b9d33ee04380850161192e36f864a99f302243cdc21b0b120a123bfc77f0bd61e6a39dc13b0e7508c610c823099ef177c2f0877899eb13640f14cf38abe0ba42e8412f8cca1bb2095c12b048e04ba678c61b0dea18e2293c5270b711b1636f86c48dc315742a382670ad9182e30586e10a29199637d866499df16242e9466b8c1619ac11946bf8e061afa0b6c21b02d908ae10c822a845f08641174ced8af209ee109827a82db16240b641f98afa17420fbc1f7048a07e2674c26f19d133ae3e783a50f9133a606080d299cf0d841bf4ce58786039a114c2190451201640288590526217a671c56301820d841c847f78aba150c3fb428184360a0222ec561030e109c23944598a3214a41be430788b2146c22e40d786e22d92067c0d70476033a181c307046e0c0a363c68b090e181e30386c699bf333c66886cd8d9a1a1e37486868f4309b42b946a78d0a1bd4353479580860c9a19cc31306711dee2ae82710ae50e0e3d087950bc61dea1bdc56309da0d441b383f70b0e0e4412385d283470dec28e8382833f067c11c81a28fef09c42b847f399be1fcc3fb83990ff13386139857299bf1fbc3fa839b0fe11fbe1cf83a50fdd33760c4842108e5336e2a1856a99b3023c66bc20719ab186c37a865a8353020c0d44cd38de6193a668c30b085e00cc18e4605811e187430286870639333e21784c0999b187c665c6d90d613326185843700720c72663c5490a6519563038654998b12b41a84cc38d16191635c86448ca31bd43284cc180a232fe0f680a2997b028c650cca10ca132ee1e48350993b00d464e808f80fa023a65cc04b00e132de25581eb035132d62a0856e814701fc0514cb384d60c12347c6f30d1d32c625384c0995f08cc33187030cd532b632786f30c3132ae02880a29953020c05183410351329e30c8ca58de61892651c6f30c61328637a8626993f1b3c35c8620993b058430e86438dd2190a64dc561030a09420b6c2ef0509058e0b1816d0055326613780c10726034c02e8338992f09ac06a4c95830a11ca649c0c10721) (ReplayFast.packedGroup 6 0x3a860178e9f81fa023274ec3c301d537466e8860c9d37004430e4e998a5a12da74bc4b1095e3a561bc83770a653a4e0df84a70862130474886478c8e1b42690c1bd1a413a460a881609d1f1cfc2604e8d805e3a2e2608e89993e023a743c13504113a1665286589d07108419c4e8183d232946698cbf0016399a6afc3131abd343e1858d0e9cff0f24098470980661c2273ec1b906ae1c2a350c62f0d4134460198357196e344418e4e7b82c239e600580709c73079c71c4e77870e0fd2661ccc302c139260dc8e48884f00cc1b884270d620c6a73ac61700e139ce1e383c51cad39c601c8437063d39be253866c9cdb01441ab80a0868b1a4c1a24e6b8c5e387a714c0cb1c5139a60f680a49ccf129c0dc81a89ccb129c0d4458381d6160c0734cbf86ba32fa731c2570aa9398612581f48b130f941f1854b0afe14ca177c58905de174272fc3c302620bb40754e5d8396392a34ac6ab0d29396e22c84b69cb30f341e58e57887a11342994e558e7e392a729cdc91c3e18bc359432f87320cba728c117196d38a60248e289ae7112c0bb442786e235ca0abc187084e055a727c4371c95393631180929c97128426046a786361a9c1d74e49894e333a723c3590cd9391670480929c870bac1414e0d81fa3832720c39d029138fe092812704a138f61b48d4a9a2b34540b94cbd82e6012c1a98387197938ee1de83e09a2b183c30d8d149c7304540544e3782320eec06d4e35895606a2030c05f00c209426bac3551ae938ce70283509b1701246c546358772045c31a80da9c1b0c347064e31804205da717c4b5197538b66ce81729c5732840524e29823e103c70f8e278292389631e862a9c4718346528e1e9c43019c1284e1f86b6047c0504e1d80a20d5c08b80f11c370284653808c9977022465d458385da160a6b4c0cb1ad1386601b842f1c2f38240464e1583d205446544e1383b6010404d4e118392023a133c54704cd383e2218d3e9c0f381c655492b870e11844954e0d86e21b92705c037039210cc0478e099a060c72703c6270c36023a702c4b1095e14ca701c387065d36f625581511b7938066d3853309620d426ffc24703f137f618883509bf714b41c84df99b821894036426784ce15ba6fbc4511b2d37d626783509be70f2c2994df185d6160a198c00b06611b9e31086190caa32943734def8016028a6f6c03502a2024c656855a9bd71b146f4c6270c36024235ec04508a20ca234dc42108e510e621c86bd0d351b160f48caa84671b141194de7995a06a26f2c361072137061ae8dc09bc7154c1164de18772037a6e4c3b71b91377e3468ddd8c4602326edc43306391ade1fa86b70d29376622684dd0a960ca26ebc68f0c19375601986870e11374e005809e9ba3329405046358c6a18ac0504dcf86d60c6a6e6c1510351372e23383349b93101c1eb4dc78a9e115a6e2c05d0055370e2ca84c2997b1834347832e8e1707a465e870a9b83012465f4dbf86e20c7a6dec1ef035136ee03181e7015136e601b870986e20c6a33bc6770e1136de1a183d888a711042298532801f328c1dc80db001e19b26bac46106611a5e36d86969ad301240374d15805e0232685c037063534161c386e8996f01240504c9983a2351258ac04901451fbe03180a88e17129c37dc1e903551be62c482ef05051a060f68caa8243048434086f580120282379c4a103da13a2377c0631a5d1ba6028832e8dcf028c00581a88d831b0435c859c8d8f0c2c36346e580fa3412371c36119311b7e0e78b148db301f46b446d3861635d234ec07d1a15181618586048d03020468a456987561fba0d3c083034d06b604181ac88c71564231431b86160c6a0d7c083035d06ae04181aa8ab7020c65b431f86160c7a18ec30b063909f6109827c8713156c1c445558aaa15a22e2c5570b89170e2ab85c281c3020407040d98102036206fc08101bd037604080dc865b0c341964331861a0cc206dc08101b5029603f80a484470844111409f80fe027a050c07f01410cbe186832e811b01f4046409180fa0242049c07d0125160e10d85828cef1a0433b464d8d02193233fc6ef0d39180e37786028caf19fc32b46478cfe191a317c67f0c5d19be37a866e8c831bd432046bd8dbe1af235cc6fb0df119d637d86748d6b1ae4385467d8d7219f2355c6d90d55004637480108d531ba435446938dd21a4a1afc6f306bd19b6379866c8c031bcc30046a38de61b4a34fc6f30d69145637385148d3b1b8c28a469b8dca14521afc6a306bd0d1634f83448cdf1a741a2466d8d360d12119c66f0465180e33682328023180c00846018c0200426d8c089010e04aa655c35700fe32aa69fc03f064d1c762ae871c9a4b0da469241f98abe07e2672c08919c933862ae8ce099b7157466d47a18aba1e8266ec56119b903a604480e881cb022407240eb811203aa076c08901d90cd618983348153021c05445cf8abe173a142c21b050917462af85d081cf0224073409b810a026a2b8c55d0ae115b62ae856c8ad715742b545d58abe175205cc21f017111d62b0847488f3158423c44718ac211c264ac561192911ce2b0847288ef158423b433b86260cea19bc313066d10a618b842886470c44191432986220ca2193c311064d055e10e81569927158c649438f8ac60e3a1cbc563072d0e462b18390872b)) (q (ReplayFast.packedGroup 6 0x3bde07e80909deb081c12c82089de704246ed4ef1820a026a777c1510ab5384601a8e109ddb16d42994ee980c600aa772cdc103da3b02105c19504153b0674282069bb701046ed4e6b85ee03fc0bd4ddb83ae026a6d2c4ab1b49376665a8d6e9baf092c0cd41bd895605440de84e70aca06a265cccb9014537460288d749b6b37440374d898bc624326bcc0131af132e631686db09d12e56010845d0671195e27385658cae1b72238c42108e10cfe0258cb91bae35d206dc117029618e431b8633194a029404f833f0012036a244c0f901b5113e0f480a2887f113c21f8532890b15943708489090a06342158018883705fc20d846293c3018c236833884ff02241e6827f172902861ab80a08df7129c66f46e9836e023a34ccd0500a239ac34c433d877203d406d40a18d1e329402886e901420e1476040d3867a034c547803f064e1bec4f08bee8df7034c37d8a8e93c3017419c8421091a11cc64a824b0472034469d46e583a2023a069c6e515f20cf4021808501a6277c4f08795064a02ac2a7837716da0d6c60083bd1bfa38142118c0b0b1204240828bd5174e2f2417b8d43822e374a372c02f0dca023430f863d0c3a32d40658d431b3e301a6a1c50b181e1d7617e8edc8dcb034c07780f101f62e9c5ea83c307ca16442db8c0b179207146a1433d81a62f8c19e8bef06a630041de86e515f200dc3ae8a8f00961d4c307861b0d0a023418d8d7f81de36d23aec33d17de1bee1ab80ad16d91b9619e8bef06ae35fa19ecbe301a60cf454780cf0066032c37d8af90dca301c0ca80730c1e184c342863d19a2376c6058bb71c2602ac0778109020a2db45ea8ba705ee045c0a346e581961b9237dc33d151e2f8c06780cb0dca301c019819500e6183c30d8ee9011d1b962858c0f09b310643f3433d815a017419b831317c6034c1a08b6d06b630041de80af15f200dc19e83e107c61644077808d0c4219543728c0b0a1213642658c0f179207dc1a88419036e1d7437d46e583a2350a19ecbe301a60d6c60083bd067a0dac673854b07ca03bc3724d158b0a21da069cbf901a62fbc1ab8b6d015a02ac5478af9082700bc07e8d1481a7104c600835b16da02b42098c0106b62db40698d88999b0d84439c0c50721034e0698a8f17f200bc07e887306d6104c6008dc917f1034e2098c0117f22a3c1ad8b6d199a302c6ec8a8f00c637dc1918339176e10f42218c0708e632540c9824b0472034c696c0cb0f753336772802d068233345f18323008601142158af9176e074c07e8d2d012533361ad8ccd16d93b961ad8b6d064a37665f18ccd9b120dc4017831b0d12332c3b0c0fd1b91104e5fc8413181637643b08ccd15f23b941928be29dcb0dc47624ccd8ec202bc1928be306e233326eec0fd07b221ce6ee86b28ec300b4605887306e22f8c021804515f21d845db487398163b9401d88729dcb2be47768bb7008a2f8c772894c9ddb2be4016876183a60d043b04dd98826302c5fc83410346376419b838b06fa153c1938795005a011457c8bb703a61d866a1859512721d82775c50b180d37660d1801300ce0c9c2a7837d0a5a0e2c19a848d08e51d86603850b181d104e3b08be317922fe40d1841290e72a3c067841501961fc2209c3710a12303c2098ccd015e2be401b81b710e5333654780cf0fc7032c3f14873867e03f466680928ec337dc5db8507180e06445e481b30a12303c5fc89df13c2104c2b388730ec2132469f819f107d1d867758dfd002a1d846ec856a9dd70f14739832309ba152c1be48739bee2edc2838c070322135c69f819f10e53ba60db8bc89dcf34340464ee5838a2f22771cccd012138860328e209d4704147514d2b80f234aa770c5c109c522c60218328915322c41d488a89dbf00cc6b44edd8832053a76dc31306a13b660788eb29c63018c19b4d5b8182352a5cacd5b01d52e360098e3096f70e145bcc3570dd122860f682069137226c5bb8b79085e2dea44dc89b086610dc5ca489b971a10c45c548998212026a44bc3391a95225602283289127224c45088970512226a449c89311320a5444a4893851e0a744494ed7806601ba76ac037011d3b4e4d8804912d53b46019803113ed04866518ca506b60482767cdb31971385e01b8e169d9b030c0154ecb8aa608ba764c049013d24b64968ec90fce0e7c3f44ec987460e84498492d92521f941d5892c9d8f2bd45ef8ec583a22532731c53b1cc5341e30486fe929b00dc683494b809201c24a4c0650671251e217843113ed1fce1048e85195515a63f98569128e0e841ce894a928f25241d3894c8ad30ea42b483a3128d016602c807a9d8707442614ec1822a100237ac6f501b5333666683d69ba706e40f482090cb619643288ca51ba6399a75fc0f103a2024275ec0371d3d34ce69980928d630c6c35883d69d7706dc0d34eb98c4218b4047800101413ade25381ac9d6b03e4759c03701193ac60bf847f032d3abe2798ead831211ca2c0c3c901d115fe2bf858106a13aae009802102f136960f581aa927b01746974939806a10c474549378616369243cc5750b8521de69385d085970b2c1164875926e21e443b847d10e924de49c8483090224da49cc93d08fe24e2754c57d0ba535561db8d549d4f0ef41a84d299a520ffc17985d08ccf192c3334ea5877a1002751c3c307c5) (q (ReplayFast.packedGroup 6 0x25a2508c219043a147c297845502ed2836125823901a10eee1c383ba940b073c6c049ff8d1e35d24f5c11913d527ee25381bf1b9927ce21784a7037227cc0028d2493e739246a98e66834f06d40d34969895625a24f8c209022a36ea4f5c0f31ab927a60f887ee93cf1b3c4e749d193ae00aa4e7c1b919610f5e1dc83d6939732d478d49ad935a131a1ebc0f507ad260e17e841102950fd60f581b913050eee08c83bb07e926b610681ab8e7e196a0d3c2f701e609dc10481ab0cb103a608283c301d1020604081a69307082c6a98e4e92e710dc0e584c092df16241a8496983d6139a4b2c2e705fd255e17e820c8dfb03c407e8b9e8cf7086410e81788c03048c10bc0a9003e03b210ac5610ac6018c19d42138126340c18d420b82a238d20d3c3bb0cd9057e0258d7481c30eec08c80dc81bf086410d82d2811b087c10d80ea80233aec00881b1006e023c31086550cfa023437e80df1bc213fc51140df842602344e88343002206c401b808f0c32328c10b830b00fa085430080470c4219540d381e70152045407080ad0c8a037c0ec820b020e057a105c9651a0a279a0afc0df0b6e0f0c1f2408d802206c401b808f0c42191404681b103b2082a06fc037002206c4047861d0d0e188433e80df143e02b43848de112e5037e01b830b00fa085410b80110362023c30c8601008e187c31e86210caa191410981d90cf63434105855b034e079c05680a9022a057c09180df1a0a25920afc15f1a0a13fc4ff415f81fa25a44c1815f081608040a5420b815a082a33dc011036200dc04786210c8a27ec6828df2841f0dc44a6420b93e634144b7408d84162812008c011011a26b2105c0370cf5037e4fd8d0d13cd02361058f2f13d2082c0438037139e0234310867d1bc200dc04686191946085c107821312ae272c26e85a50b6235641a883b50786037c4f549cf841603ec4e749e9841600dc50f8ecb011a18743438dbf006e023430f8ccb0c4219f46f089cb09ba14242c88bd7082e3cb24e5c49f13a22812105c20b0856283470b89cb13d2274425584ff01e227c24f4c0f113d1272e21585b7006e34041b5831f0d1a188c4e54a0d9e66082e01b830b00fa28342db84dd1422142424f834b13a2286c17e8a4113d203c4783808d192a04543108047015a02a432f896f03ce082a520c10707c9283601b8f310c42187432a868706360dc410a8a0d036e156c27f8a4094231374283849f13a228426f9c0ad12f90f361e68df29e5f10ac01b831d0d1a188c7974f33885600dc7048f31806e1ba475e8a0c9e5f3cbc04749d18426085401b81b713a21ba2797c1cd036e281250fc037143e19ee0e68de10cf6023a796c37107b50ece2b383b29e53006c01481709e0f085c109803701e23b9c06c4227844e0062782c563018a094216ac2d101c60b52765c0fb01fa287a75dc0111359330e01c8cc29cfb176c782463581ea18d2385c1b90e15003e040800e9be306cc6f84e2b83de38aa244c0f909111a661ab86989273074c49c4ded80a239f26d5c1b71bd934c60198752820301f408046e38ac61b8a682c0311a6104be12b812e8df70d5c682435f83721bea187c30f06bd0b6e16d8f06883711fc20d4d259b560c72093c12705e202a2656c043064909961328eca8597153416549dd818234224ebc5631a491bf61098215095606b2325c64b0df9274665681ac8ca70bf41044011813a194c4ae89d70022274469c84ff0a1227744f181ed05fa1064468890b03123ad617281fa93971ba44e54011806e0c2c03f8217042a014400849d793ae3ad401b8213042a023c31086551d6e272a75ac1c51395194e185803700fe085c10a8049002300443298ebb13953a6e1db83f49b7f10ac6df4de1839a3ca2686c0f91d6a343410b82131bc1325610b8215006e3a6c759448f8842123c64a4ebb842608540f48eba9aff342c6bf8eb29e57010c04d4d31842a0844698415f842a084401a815e9e53084c10880fb05ee0a9a76bc04b1dad393e0e58e4e9a030f0c08383e6998301441ab8d0119813c9e32186529bab375430e4f2586d6253270fc0491c3d1b6607e86d88b3b182c37b859c9e4707443694f2186a2356618a8d589bb3376430e4e238092388c3a9473b832a1cec6684f1f83b6137278ec5450ad53c6e036800b02c1112e2258d969b3b00bc6ca8d9d0dc93c6618683b706a619b278bc04b1c053c5622183269e27012c30c868f1c0539d601f83249987330c18e4e47831e06cc02480311be201c270ac36b1a1537c63068ca50c1e194470a4ca983d232a239dce750d1919de1b0838e8b870edc723457b8392024a16ec2b71be109ee16e857b04f619dc2e1412f8e7604bc7314e0386a6380a788c0c101a13c3e27d83509e1b15e42ce45398a72120c2aac25d0aa93c2e24d877a8e7714ec111422b8a9a08aa2fcc5f904da1cea784c5410ad53c1e2ee85c58aea1712175c2eb05093c162ba82db0cc6182438086ff0b8a102c2ce41ab99a6328c0d581a70686003406f4e2b86ba38ac6de4cb986ba32e2244c3b9091234340484f038aa6339a2a8c2630aa205ac1174603809a013c301470f9b621c3a33dc67b0c3d3c0665a806c9dff07140494deb836e37aa66ac20d19aa0242680cd011ae91aee31786ba9dfb06140ce4efb85820c0a77cc0a51d0a082273bc3b71ced) (ReplayFast.packedGroup 6 0xc3433649b996ea26e44db8452995300040028ca882c3072c0b04fbf9c961de43404fbd80863c527ddc1b112993b0e2508ec29f7314b428d837c9f6f18946cf4e6986ba39a276ec2fd01963b726c1cd830c5502d603280b5066e03146724fb5866a3ece4a48de49d77074475d4fb1806a023a6e8cdd10d2e3ebe23084a106aa139a681cd0302e93eb627a82f185e2174222dc5490a4e116a7d5c8b515d93ea62988d4a922b17642ef89149bbf090c2988390863f00dc6ef831e960f3ea45f08431160d3ea62178433161d3e9e1ab8ec19d82028a406c1e9101a113a7b5cf6b0c5113e627c81890849394e3b080fd1ca61acc0008fa58c463a7a17dc42b1161053e17d814e9f4700fc69f83250a9e3e8621184569b0f07440f48d868227044c2c041af994206ba7cfc1dd11313e766528cbe9f373a5c6fe4f8983d606dc7c482fd1b193e6600980670d360c9a7cbc5450ae13e3609184029eb31c2401980491eb135960428cad0aaf35947c6434383a23bdc310861f0d9e332c6e183430aad3e560dc81e91b8606ac3294e2d9a7e371c73a44bb805e10e671686e4883b107425d857708713e4e01780929b6f040c6ed4b79822e39b2262cdb709891ade1ad83870d6e2de25cfc5e7173d199e1118667032d3e4624a8cda895f114469f40f781ee2d62214c4af08513e3e0e28dee9f1b0c447534db58092045c31a80031b690da61b480c301713e260db8ef69f0f018c19c4445831e3e2204ac241046a3e1c04a8445034135ae0438d6b01513e2e002855a812b087410c81db1c2602540bc4f89809237c44a54f87843a086402081db02e13e160db8dee9f0706dc5094ee9810e087410f83131dd13e062568ea69eff07a44fa4f7d83d228527bdc55b03d6193e32782069ef307240db89f480af021c02b49959326045c4ca4f778372266a742c9a7036e285273ec53f1cfa088a507cf7703d607b44d9467f948607ac507436d86da19fa406ce850409202e10d8219101a202a7bbc9c303d2285a4cec99d036e0734503499d848208fc11a8243133606d44ce4f75838e06cc5034f7385ee1d5a3fdc0990ff527ee65089fa8f571eac09d813310211eae3ef81370f553dc604c88089ecf26340c78a009e373a145024eb78086076c482403b810a00ea6e2c0850622010c69a4d738436087c78d49a3848208fc11a82431ecd00ee01d8814932b045410d821f1326265408f80ed0792268a482c21d043211440bc48fb843a08646b94815843a087c1898dc4811b0414046405780ae3ada406c815052a203247bc107011923b629f8f0c8137077404d408d87860232474c21b043223b44748905051223da474c21b04320a3c14e88e891db086c10c88ed11f60a5448a4f6f993e392a4e8c0630626021c7188b9513a10f6e07f83da9d3314a474c4425884a11ca4ffcf3f1e5e00044ff86c89edb18747b5ccb51a613da609180a89ccb0f2409184009c9b39343684345861a0edc1a28f16897f165425f43db8b320f6a36bc585096d0cc6250835509ce1b5436b86510d260cc47324f579c0a3d5a75bc311007e34d2356c6c90981003e00786ac8caf12ac32b820a890310c42404e918a5216ea0dfc1bf1d21070e0e18eb69ecf276c4ec8250965310cc641499b9336266412848b586e22bc2459c0f3165112064598843090222d260bc0fd182d294e5288a5304a13d960788ba49ec716dc5204eed8b5e2902267c5a91dd906b628d84b681bb133c1f040d981b20374006834303593cce07e8bf69cff39fc0754d7f9e6618643418d7e9ec30dc45fa4f5f80ba0cda7aec0b706fd0f9e1a583e69bdf12ac6f74f5b86b636d260bc0f1182d3d6634686170ea53d5e2db84dc9eab03ec5ea4f53823e39b27a8c2670ade150c0bb4d01820e03ac15b8d009e9f09cc68e4def806e37ba7a6c24f047a03427a5c219043a05c27a4c0fb15013d1e1b58e3a9e8b03f45434ab181f603f4558419383263a427a1c00b1a613ade13b8eb7001a03627a0c5d9025d16f61ef85bc9e4f3c9c7484f3f8942343a79ec59104253cee2cb8d249d133a24260433b80ba0cea79cc5290b713cde4c4898704a112fe25084be9e6b10dc2178bb29b6b01246da4f33877a0282744c0371d1137be1ae81ef0dcf1b9c0474d87811e188430c8655194a37bc73246fb8c521a4c37d49838c361a146bf455781fa155a08cc0f10232260a2abc5951b0d084e01b83e107ca0dac077821289c7155c2ac84e294830f0c52044e588360b6c27243bb881e0eea720c3991c813cc607881488c030f243004f2f8942333a040c35301013cb60ca833e9dcf03c47738e36862f0c5c0aa802a9e370f0c0764e3781e238da783ccd70dc93b3e14782089d9710ac49b4ebb839206dc6114e79806633440ca8ece9cdf12842734e6189562a9a724c1cf0b32131a71ac0831cdd37ce2538b209b9b17d40fc49eb8942170a318c0f31b9a18c44f5466d89420d543364cc38066332421b81cb031e1a3466186171cf137861dc84268bab0ba42ea4dcd84ee03826dfc68d0c2e35ba6ddc5af1ab9360617b8d049abb0ef41f245ed85fa17042f64d53839e1664692c4a1098534367798a809a0b07ac0da82089a070b1c0bb4cb1848e398264accd31ccd2e7e14e812e9447086410e8176867b000c19e422982ca098c1638228943f127c2614a1b88c2)))) (q (q (ReplayFast.packedGroup 6 0x1dcc3ba8d3491bf17642ed88de911f26ac6a2898e9117087410c8179111e224401685d9011e26aa441c23f0a5617440c6824103f608d40cd8d3f1a7202bc18281e11102283c4358883110a223c44885e11405220e507887d086e222a440c241047e08d41218a531402270c51d89fb142d21f64dd86cb144d21ae4e086cb14712176249852490b700f4511485788563e82405c1eb1399201625384a1142d1b2e028835703da3b02222c21b0432217410d8219051e0a7442b405789fe015a0f9c65f12ad039617e883c80af27dc02b8501048208d40728fe31492140c0d08b07032a28e40f989fd015628540188445138107ce52a8241047e08d410e8219008205c47748a1503ae07cc4e081e906022f4c17c88488a63273c3bc844e81cb08d412089f70a02068402b84df0a5e147c11f821b0432140c2b686cb01560c140728fe108ae21d43ca84f1128e220c435887d1102216c43085df051209ec4c7835f1459039611a823f060a09040d0852b0a3e087410d821902b201047d08171142202640eb85bb01ca263c5eb819505ee2012072c243043e086c11f80e504320bf42988597101623fc14988f08a6314ac2988a071372350c4f646cb8a0614045268235048227dc0d08057047e087410c80ab137e0c1417e8ca900823e840b88a130856075c0f486cb144132a6297851f1fc2115c5d9886b0f2a10dc5144b0784820cac11a851f0ada0684297824108ea147c12180ab00d221d46e2845493ef02bc02b49958982241e2158d3e80af140c27f805713b2241c0c68995139a26bc0f482070cb6196430d8651194a32a24cac241047e08d41218994920f015c27f8503120e2764120823f046a0874121821913ee00f40bb842b160e26564d58993132a0bf46e9899a960f27347ea89ae93ef140402b84ff120e276428f852f08ae34fc4fb8bb31362265c4a38fd513e927de280805709fe140c48389d90a3e14bc22b8d3f046a08fc18289f7160e26fc51484371fcb3f545094b0783223f924fbc51f0a5e115c4d589a5160e064417e886a92331b947d8803713ed241e28184ff00ae140448389a714923f8c4e08f7d19b1241e11a824103422464483895912b625c47eac9cf0d921b446528cd30c4632a665486e4920f241c4c98c990c421b3c4e789b2920f241c4d28c990c421b3c4e78a12920f06540d58a1d120e2662747cec1040e0d04747865a835707a44e781ab040d246674689191eff10ac120823f046a090c79b8431085e25ac42289769d1b10ac4df8431085e26c442289ba9233274c2158431085e2464422899f19b207a45044919932e3dfc66c4845808a288a02bc4ff00ad13ce307861b0dd1015e48c85010a5e147c120823f046a140c2b6805708aa13cc05681a114223f840f08843108a251c4208305149a17ac41e44f3815a006c009851f0a0214bc02b8455046a140c2b68087048206847468fd510ea38c427584f306a202a41fc8dde9fcb251c0f088429d1b14044e940578a0208d4120805703423a340228fe103c220fa746c0571232140477483271d1a129c4b88a13133236745054e8d8a02090411a80570342140c2158fe5130e3a344d24fe59dd2015c11f8235060a257c0ca8fe513560bf44334fe59b3a363c17e8a3c923314044d3850314aa02b44c58a49120f0bf46c7427b910221f444185df04f523e6295851f047e08d410d8219050e165c18085bb123223e414489069fc713fc4c54fe19dde090411f823504863cdc0c8896a9f43010451148fb937623ec4d846cb8b2e0be436584c693f707a44fd86c48b6311342d84381862a0c441f283809f2b13247d04c43892e0c14122819c85cb0b941824ae785d2174a37ec6fd15ce2bc2582c4a71f292b9e07a8ae690ab072c42a4865836e310a42ac1b91609069643281a510a91cee39d83049fbf0d2426e4fdd8dee3c327edc25d02fa065a7ecc5e50bb620927ebcbd3036a2c7a7eac47b08ea21d2609c3c307c1209e2ef8826903f207440f85d9104122ce60988b31601304e07880fb182539fe09480e59cfe03926ebc26f1a5601e46eb4d8b805e362a35bc11f08160edc35b4fa589ea07d2359cfa50d6535562ca8d5481bb3a5c06e88b09fa700cc65e4f5b823e3d6a6bfc3bd1afd3a861e18eda9c1300cc7048d449ac73a8407e8d629f5b231c790c8d10bc6236a115c11f1cd105960b2822a9ce716142e74e4d806e39347974cc5810e3312036c03100d938ce21b843118b11316357873f0989064e0188192868b0d4c1a2433393ae00ac19980c70729035603580d48e77091411b819a8c8f00cc39d41bf837e191c4e745b1862239cc71944d19ce613446fe45a58b4a132c2d88f20824303c409086191db123ae0178cbc91cf16147d645a18a96339a0f8c1f101510d961b2836301d5167e241815d173d08ae131822a8a1f167c28785a0852f0a9414b88e685170a2c150829911d53806188843d1c013f4601f8fcf80ba01ea777c18f032a2eca61ac1cd186924562f0891491db0a544764081861a0202379c35d0de538f60d98eee91f7011447d4905808a2412061c0c31c79121623d84848b130d2c2c44fcd8b0a0d427e5c6270c3638427e4c19500e93c060c7802f193b384464e861d00163c02771c4151dc5362e6c58ea09f8f0dac7294fc58a9e0df27e1c1e90dcd3f0601b8e1c8cdb) (ReplayFast.packedGroup 6 0x6f414a821f13810a560de803b02fa11ec120823f00ae07ec28f823504860a540ca80490eca294c10fc5090ada087a14ac1bd007605f423d8241047e015c0fd851f046a26344c581ed052714242b68168837b00ec0be847b00ee015c0de8293052a26347bf895905f3128426086c90da232943118cbf0002023a14ac19500921d944d48a0f19b10a4e4e1895b1d1a264c0dfcf6f1a8906f601d817d08f6015c25c8077048208fc0fd852f0a3e06f47d08041085611545078f4b1b8a075c02381bf12b609ee0ca884a837f06fc4c6897112ea0d74740870b0d92196476784c6837f065474741bd88f6015c7f081bd037e10c45008ed30ec906fe02b84b908f6147c29784571fc2283c42641bd897211ec28f852f08ae270c4ad84a119be1e544dd403b935e015c120852f08f21494283848d08be01dc0df803b10b634fc12e8a511efa269c4fe835d037a285212ec05704ba26a45008a2b086e19ec50b425d83da0d7425084e70daa186c39f8919132e393c4cf41bf80ae1494283850b091a117c03b81bf131a263c4c581ed06ba128427382ff0daa256439f8fa10f2a25ac7278976837f08fc29580570a4a142c2e8850700ee090411a8243052a294c52b81bf1352351430c8ca50c421b3c5078805162a3b246e1835b022a0a4a0dfc5250a16295c11f85070486090411a8a530a561744246849104363e843ca8f6714023b44515843711f221840df827a82fb01dc02b8241047e08d4121817d04ba142c2848a4b137e3cdc52481ed06ba37040248ec10c4e18b47f0861b0e7e197c1048d45134a3e84020842b14263d2c263870b03ae0a3c5104295809207b43b282950412063c17c42ff89420fd422589771f1e25c217ccdc10c4e18b430d873f0db6351417c82fd14050be617c84a10de60bfc4d58d771f410bfe2ee8d2485f329544d382f900822f4c0eb8f4a84bb08fc29580570ba205f412081fb046a090c12e8a4b137e3cdc52681ed1b8218b432f8f210411097617f825c87eb25ac01a81d51f62188432f86db0412177437943419316263c295851f047e08d44ba83010b761da217fc507047e015c03b824103f6283c17f898d131e262c4b88e810cb2194a17fc507047e14ac02b85d1052a082410382f5031e0bfc6e086270c361cfc7d68a551406392c42b888e85ff082417a823f0a56015c2e88fad14ad0a56024823f0a56174412082350486196c32c873f194a370476480a314a6295c08a834106b6370c149ca471a92290a12ec23f046a0c144e28057047e14ac2e8824103f6283c7d6417d9a7205f412e85071a72015c4408057141e141c2858d39048208fc0fd8293138227144d889bd13660d541fa8e3d1376334c3288d3f0d921b5421584951b5a237c263429380ae283c283850b1a720d7414989f9141628e451e83f51c7a3a0451386510d92196469f86d5041210ac6d685dd098d0a4e02b8a0f047e14ac28585d10a0e09040fd8cab0c5a197c10480af03c2224444485e314aa280c4fd8a1c84bb015c52589bf146a2ecc5098e3d0caa18b4340417d9a7201ac03b8241047e015c0fd8235007a216c7a584d708fa05f452589bf142228840f6832505ee0bfc295851f0436086445c88c1052a0a4c46685bd101105f60ac8241047e07ec295851f046a086c10c850b092a0c042dd817d04ba212445c88c11196233412a853f0aa9097610d821904ba096422288bf118a239447182890a761382222c2590436086422288e1118622f40bf828f0a7e199a222c21b0432179c5cf8bd7051e22da12ec84710a22e7c429417d82fa08042228a2503da26da0bec23f0a56174410d821902fa2484479892312022474438825d0a6e155614a84e182fe199a0bec6ad02fa246c48f84e1122a295a0bec17d043608642aa88ef11fa095429f82950ccd155629b8fdb0bb2193437885548d5b086c10c885910be21b443782951e8111f603b885b007a3d2c26b842b02b2075c23e844b00ae1ab44e189c111f6264c4d984ab1d111ab602b86ad142e28547df8a0a8d5b015c33d89a9134e12ac74086ac8cf7015c7ea8a511bde2f8223ec9bf14923f944d241679176231c46d88d911a2094c73e407780ae217411a824102ce068469c818d047e07ec28f80770a12345c33d821f941e05a646a888711ae135c23e88d280ef059c02b8235048206840ce823f03f614bc28f86cb08aa0c440b48057043e283c3a8807702c51b2e02b818d02ce08d412081a110ba34e433d8d3f0d9621f44358f2f13fe1b444de866111411b2e69f8241047e08d41218a53145610bc49b80af135119ee52589bf0d9628d20b3c05710ba0634295851f048208fc11a8243092e126c28585070ba2220c0cc816714a6295c4c6867b060216ec51282f90b2e248c48a891e8cf719ec4d48d450c42197c50782068cf701040eb867a8ed30be42cb88cc82cf015c42e84970936142c28388830432059c19c8eab008e066411f852b0ba2063411a87651382256c3b983010ed11dce0eb8993141e335c64c4769938a2704295851f0b7626dc17c859711d2248c2ef891e8ecb07b41ae8ec082cf0634283805710ba11ec24b849b0a16220c0cc886b0942090411f81fb048601a429585d1141e05640c6823f046a0864103865b0c361cfc2618167010a010469a83050ee21d945cf876882cf222c0b3888f11be)) (q (ReplayFast.packedGroup 6 0x9c1fd8d2684ff0e0427a82e90bee0c1468d823b19660aec16182c1055609fc2e983fb07fa180469383e50d621cc438683a10e651ac605586fc84ff13b42e5827f02590e0617485f7060a09b465982bb05860b042ea85d10d620fec1fe8519070215a2358c5850b0e0ba42fb83051a360d422b7c26d1a3d0c06136856e857717dc181426184c20aec18042518ac2062412846ad9a32259234bcc5b1c66309233fc625129503ee17b80fb19a9113e0e881e91b0e129c002800103523284227467b9e4e38f2336c1e903da30f2333c0af0caf195c75d8b1f03662c3a32bcebb10a9193e01b86e48c9b07647ab43c19cea0ddc1bc8d3f00ba00fc1a683c10aaa205474185328653336c78e83288c8f10cc36345e786ee16f66d3896e8aab158c2b083348a5f36cc6cf452b833e1eea270c1c91e0112d64a889530bce245a23ecda706ee12d46fe4131847608dc098446f88ae07647ef44578b4e16cc6ac421d836608720fdc18f006207ea22ac57f1a8d1116122823703410fd625381b91a1d0ed61fc887286830b9c0984331894224e217cc1d105f10bfe0e5818f1dc90bee0838e9c85b30f141a84295852a204c40b85df10210a5614a88250bc6207214ac5e10bd62082149c0490c8d09ee0f489f284bb0ddc700406780ce11bc19c421f88c208760f58656843711840f583308433193c71e41fb8092252c3128cbe83eb0f741ef8d60837b34fc2108e2c834b06dc7c586e8833b00dc07c83b90d6105f618b853282d3084416c8caf02d105de136856c82e30ba46c841698a7e0a7411140df84de375c03c8d2b02b2092c097847b0341031e0638ecc812b0d8444b40779c26114435e8e9707be3c7a02bc36b05f500ee03b803b012a015c0d985071425015e04a805700ee141c5d9409580ae00ec4d181cb037227d202bc0df00ae0254283807700763e0c4d240578076015c045816880af037c02b803b0362090411f8235043a090c10c8171092e05dc0bc4171807606c4120823f046a0874121821902e205de0208f77134d015e01d81b1048208d40d0805681bf00ec0d8803d1e96066403b803b1f0602bc4d24077807611ec03b8177036e13fc2928a1701be34e40568a0b198226ca06fc03b036205dc03b8f79120a06dc504808b133a11ec12082350432068400c842b09aa385c07780de82ef01dc045803b02d30744742407788f6090411f8235048601dc0b48177133600ec0d88241046a02bc0d0805713e905de0bb81b9007505de01d81b1048208d44fe89a700ae02bc0d0416980ee05a44fa8999015e02520b4c47b00ee13fc2928169135205dc69c80ad1342264c1aa846100a235d434b896882ef11ec03b84ff02d226a40f589970a1226ac11a851f0ada08fc29585d1007606c412081f5043608640d089590032065426a81a510a21764429416988f608d428f85090ada08fc27f824103ea02bc0d080951402280c7f081eb0ace214203bc0771eea00ea03bc23500ee142411f803b0362086c10c830505a2135423d807709fe149411a824102b2067428f85090ada21d203bc03b00ee06cc50a4077839600ea02bc52f0a3e087410c81710032011422a403b807602b402b816900ee141c5258509046a147c2b68525048226340d0819502ee21d20b4c0770a0e274c11a824100ee141c01d80ad034208fc28483050a3e15b402b85250436086443a84d709aa0b4444981f5140e07ac0b4417789ae20fa0b3c02f1e5901de03b89a2820300dc79f407780ee00ec02b852b048208fc11a824303ea201405681011352266c0f581670a16174418289ab05fa194c46788c90cb6176c431416792b2090411a81a104f62692080c03b047e015c12081f5015a201411a810102ce26344b881eb02ee142c29281a11efe261c7c384c112f21b243518fae82ef263c1a0865311ee196c4b3861b1d7d059e080803b047e015c12081f5015a2014295852f096e01dc64c86210c32187c367865f0c7a130421581670a16277c11a823f060a01f4043824302fa06340bb8351076a0ef41e1866d025a1fbc5198a3d023227ba0bec80b040d05de00d8745144607820b3c8051932188436784c10856195430c807d010e090411a821d043214940d08f87043e06f45098a351c7a19b45d983b51b4605da080c03b00ae09040568805046a05f4080834302ce142c29281a11f0e3bdc310861d0d9e1a1c260842b1efe03f40fd821f9476367452541fb837a284c6d587091766211451441bd805e3cb466c81eb1415059e295851f0b7208d411f83050ba209040fa821914ae28740f580fd1b56059a0bec03b00ae02b44bf867f193233643108a3f0cbe142c3298a4480ef02ac01dc241047e015c0fd851f046a090c01d817d08f6283c03b81bd0526294a0dec07700ae00ec0be81bd1a72087c507847b048208fc0fd851f046a33041498a3880ef015c03b803b02fa06f469c821f141e0a5405784b908f614bc28f82ff1e5e0fd422a8a2710b6118412e43f58942265217fc6c90da21a8c7ce86231f5e000404789a0852b090411f81fb052a216c21580af13523f5450b4295897211ec297851f08ae28040c884311099087e01d81bd1a7205f403b8241047e015c0fd89bd141e015c4e18461109e22340c889b110b610ac26b89c11f5e395436a41bd807605f423d8241047e015c0fd851f046a) (q (ReplayFast.packedGroup 6 0x15f46ac401b84aa0a7460685070052006c0138a6900662d4c14e8b55051a3cb427f8b56804f00a414e828d068e05940b4802715ae365430789830c363af464440278052382c01d829d051a009c14f8fdf0512115c0b384ff14b10a7e01b842b063a1a3431186170dd235ec5554165807600a414e802706922b4c5278c9102d2115c26e842b02ca312a14ec01b053e0a740dc8b22853f074414ec0270eb500a6189802917e10a6e0db803703d2381a0e1c357089d05e63198651038505a60b4802717ae0c0c7b940a184d20b92014c029068e0c440568787081e10540bc8c5f1726320401b80a10c321ba462242998f12096e1cf878283af1c641d5878882f300a4056831117ca0d1c4c186270d222dbc1ab80511cda0cbc09b869c804f006c57d8179068e009c0eb829906d6340414c825b04a90a667dd8254851f3b5430e8cb5006e05ca0ebcba90362095476a861d0d0e3854078825503ae2fec1a383e302f20d1c16683e083af006c1e7810d04b61cba0bccbd706060bdc3bb402995f6006e057802902f21ddc05584ff0a0e006c14f83130e963bbc1474179805205e40ee829a82f300a405580af04aa0c4c28384ff0eb60a3c0ff820300662dbc5f8867f195500a6057829d181a0a6400d817903ae00a20bcc0ab015e0a6400d8c0d053a0d1c013831317ae073c3ab809902f203ac2c182750efa16641f28d85188a37b46384179815e0a6400d829d181a2f5c0e7875701321cb40558255062603cc54b8c1518222dc40248f6b0d8900a63ab81b91795006e1a483470052006c1818ddb03ae0af415682c51e5205e41348305049208fc17484450b1e11246ac429f84d21cea14ecc0d05320564057825505ee2f5c6ed8db71de603bc0558a9106120c4c5f8804b1cf22dbc4f189e517522fec03f835716f2045c1dc8db50c6a189c688814501661abc3378435083a0f6214dc2f717ad0a6605782551772303421b8cc90d16279c6618aaa851f2b0453c8ad319822b62146c31317e10a264c88ad708de2a7213fc7910f26098618a831307560e7c38d8d5b0f1d096e1b88bfa833b0dc40ce425586222f92129c23b1a25094634a83ae845b00fc1e28d3f1f8a0c92114c51d1d2108960db81eb19b1088e1f683ef125d08461e3843e82df19b45c74169839a2f5a0b2c1b71c1105760e8876503da0004783415b8afa15042f885ba825f09a468f40df99d60e9c1d588aa81a30f247c640bb8bfa02ec18040bd8a1e341c11140bb8a8e150c47a893b0422037c13980bd1222056c43d825502ba04bc6708491127e15640bf82e511b6034406780bb00d61924758415b9e1604be05e85fd122102f62a388f50a82251429a8253053a089406f812f19c202f424d887a817b198c35f815b106e037c0978ce10a8225142a388f504a6150c49d851d02ba124449f8559083605fc19581691ab602f4497415b9e9e037a097c12f106e04f449a412f8a6a15044a2854711ea0a7412982250c121bfc2eb80df04e61514493851f0a3a157405f812f11da240c1768935073224bc6ad8e210672326c12882bb10f504be2a289270a8225141e8893481bf1fb42a28927074e24d203cc91101be23d40b7812f114a01e4143815b128a0a8c147881b120608b4114851910f6080472188da82b70b2c0b2881b10f60a3413f4079825e229406f88f502de250c49a80790592378c0ad4079825e22944a180df11ea01e437686b9122224d42f589450bfe14dc5eb82b1058e240c40d83d31e1904be0b7894301be23d403c86ed0d721bac3398911126a17ac12d812f128a17fc29b8bd704c2206c159890305ae15e467681b90b3509861e9850f040612f443d8551127504be165812e84b70a8414f89450596206a0b7cd37126901e649a8261122224d42f5807910f605bc10188a480f30e7c03c892e81bf250c49a80df02b70e94493407980f233a206fc943122224d41d587ed0bd6037c1cf892f0182398c14c853b04b6056c30486ff0286105440d82891a5625142ff887b1e1a2f5c1018903056a22920adc47b0f1a088c0ac819110f609bc77e86e281bf244449a80df025f050c40d40df9286096c29d82990dda1994111815907561fb411085eb01be21ec097815b1276229426b809903c10a6614d829d10362514144c3a5124e0e7c1ef854b051105be1d28539124e24ec0b7826482cb0b240b2426187561fb205dc0bb017e0984335428986fa0d84497412f91ea05744a18483051204bc2f589348513167c4a282890532240c45282dd0577080446d427f8402240c16e88da84c30b7c41b41719f9a21da030c061015104ce1f28458804709fc17485f705760b04130802303ba075c04282e90bee0c14136823b196605c409985d10a52161c2c28381080104ce17485f719660c1411d826904da02140b883f70a0213c46938311060e21d45d9839707421ce4099871287430e843a7871107561d321d0c15d0e8204cc39043978e4e1cac0ae873482e317dc0b88ae70a52161476d83971259008e17485f7060a09a413f8cb307421ac40b88ae70baa161427a8d271ad6008c00d807b01611ac617485f7196609fc182823b04d209b41d086b107ef0fdc49646b18d620d2468a46b188020d4418a83808743007400a807b19f50e0676d8d4a84ff0aec16082ab0bee0ba4182823b1a360e0413f8e7f0682) (ReplayFast.packedGroup 6 0x149a073c9d707220f2c073433d8c3618cc19e8e9e8b170f3c7a241bb95662ecc0dd8aa48a1f162c2c64283889a143a140c2830b160a02287ce050a1d19be00b83268b1b163416f466d9c9e1de4734466b9ee22212334cd5303da1b443308a048ccb064421889ac809b01345c8433b9c6a186477f409580ba0cec04a8e748cc7078c06f4649970a07ac5cb464783ee0784443463586c20f82026cc6d0dca186465286210db6197c517804d18d916ae0e885ab011d18c66538e688c1335445e981d1164d17f636f8c351fad13a62e084e88b5718842d586188bcf064474945458bce2ef2244c5e718810136518804c81f303e424480030a8901360268c6e80570cdc5ca802a8bf3032401e84028ba739d469f844d0ba60df22bdc0350af5179e0f6835d095606dc22b86e70c4e179a2fac0331c4516ae32f86db194a013218ac10507863a8c18a83e4880706647e740238942008a18ac5ab080501a6121824100d20c52298c5310d92002c64a45e7800232fa1a2c3711ca5020e2538083068917860658a8e82c30644218816086e73bbc1b945d386c23d7a29cc3b70a71173e0178ddc8b7b3c4c64c413182623472132c6bb1d3508be132822f00f508ce2338fb31b9505fe22c82ca809b074425081ed06ba0be40ae8cbf0de61a047348ef509ce05fc20d804d05c208ca2d2c1eb036e115c6a74587823233c476c4583806e37722b2ce730b9e161c16f443f887e2c42274c1eb095613a471e4559839a363476a44e98aca13a206fc0df0b050a062ac828101120b7a15aceef056908b61de822c843f06cc10f457f99b615fa165c56305950b0633482c0835706e40d5453f8076169205ec53f017903ee0e680fa81bb0d2c06e41bd837a34e211ec23d049a06821b4c07906d2167e498890b0bc201e2100c9351266176449841ff9e060f820fec1fd04021d0c0ff87468403080c100875083fb1d543a481fd0ecd160e45487cc84230f14108422784d2089a2bfc6e10ef6006225ac6e11a2e00621b4c5df1b1100ae1b4802a8523207c7ec882710450a2e25a8915129e177448942638516224c13188f1052223fa145c2f50516224a2bcc625014515662c682828aa3376474f40398072191a2a3c6390c6e18cc65286f48a8b002470d453583922d6a1b9c53514c90db61b9836c81ef03dc5af427f886609fa113c1d9044d14ee207863082970bf41048e39029514e607e8ee283e707cc31045359dde064452e451f84d2310a287c0891cb20b7a26ec3030732227225ec235048206847a544478c1e186c22344b1836e29fa16cc45705b111be2278bbc88af186c32881a488ab03f45fc444985362f22223c6e9186d11161de8f9a87b712c41ed436786ce0e3a21fc1b31641087610e8b1e85e70bcc0f8441d94fa383c5da43818d020e043134029805210160f08758804b04141e18f6307ca134c012858288073d742c14277832a09da06cc1b501b109de0c88a7c81b3045c13b80f301b10f6e1e382de80af015c1ed43fb96962d347078a6287ef39ac5e943ef94f636dc540424f8d322bca124c24f049204a420243ed822e2e921bdc65106f50f4e1d28c1c87a30c0c1cc890a877719445c28e3d172d0ed61db86a11ea50eae2018f0507fd0e9e34081ed1e350e960f58e66874338f45e2439985ee36621cbc6511c7a2a921c0c6511c7a2c721bdce3d14fd006e00d8df486a3006c2de4171803605c21a4c01b08a9031e00d80c6868f006c662433380360cca197c01b1e1d0c5600d8d348627006c2bf431180363a9a184c01b1c5d0c1e00d8cba8603006c69342e980360dea0b1c01b02c50b7e00d83508057006c01541bb837636f216ec379088e22c210dc1b904350b6636a896883eb006c3fb8087064e0c9422081f50bcd0b5e71f8060843307ac0c781b3043105d60ba801902aa154c299422f8aa608ba09ac7ab027a04e409a87ae8597153c6be42c99ebe34e469f8e75091e338c7e842c7921a242c1cf8908858b01441ab863500063872160c01b05de3e0467742bd8be207e215dc01b1b223f342e9412d825a018215acad103222a6a159c0f11bd22de20c5c05b03150ac61fd8d9085430cdc7cc83348533371c1934261810e07da12dc0f3174d040e081809a83af2bdc0dc8aea804f07b401b8e06804739c436689728037006c3bb878700461e240eb878706260e943c089dd04b5008e09e81450e7a3d3c38c401b8046006c17485f5196600ec13080268037008c3c3878d0bf6006c2ef85f90f11008e3c580230bee1e2c0118787054217f414c42618a96150413042a3959e2acc2cc8ac284ff00dc722426184fe09841d483a70f2d098638f82610e450a861a3831506260e3c14fcd4b018a100a14bc34b1a5109861d2826085130c5416c40779d6e01da131c2a1052d05be1a983ba825f0d9c1da40bb85d23732011c591004500a604286568047006c05d816f00520ba468f82391f4a008c09782630bca0a22011c029003602ec0114263853e1dc205dc02904c615bc05d402980521dda14fc76303fa1d3a14ec24504720c12131c78b0036176c3c3422f84c608ba146c5410afa16e2144c75f0e9a07f43b74023804605ba12ac54b06fd05be0b782550f3a17643cc42558bbe17943d2416f8f3e1e8c2ed879682d30bcc0fc416582de19b40f58b8080530bf400d40278abe))))) (q (q (q (ReplayFast.packedGroup 6 0x31d20a8c78512660c4c67b85b90a960c8a09bcac5130225f42d541339f961a02052c2f7038e0812005c039000202bc0058137026607ec0998105014a045408f8ce5151202dc6c982551ab9029653f81051c5602940d882751de2005c74e4137815e04cc0fd8a7b022e39a41bd8626826729f41308bac823700c4024818f1bf102961ae84ab03de05440d780a48017010c7de80cf00163bc40ef80cd01b3158c2ae892c819b0234656837700860c9c21d84cf0d95002e0678cad00860c9c2158fbd05ba11ec26f81f70016033406c88990362046c53d82ff1749046e08b8e2b178e0bfc53f40d983be2f4c0f681cb110d033623d82dd1f7a033c6568043064e10ac0058bab02120ddc21d89c71392369c6d784cf0265002e26f81f706d60a1c11881df1e560f7c06681ed05ee071c00580771749033605181ed0fb21f0c15287d08147032c53e4077850e045c07986eb0d5a19aa005c1ed0d9a0bdc0f6835d0942073c1d382091df2196c32c865d023e045c08e811b0e7e19e465286a30d52131c05186f309c6139c2cb85930b8a013c38287070cea1b0c352827d08c6144428983890c0603341d883af04ae04dc15340018016000426f80af019e0e840fb8b5d03d61f52000c075015e0004779807701b20414709826115662a9456782f71d02196468240d99de609845598a93022e39a431386330ca2036455240779de62adc6278dc105ee18b432f8d051875010617b811701e601da000c0af00ea3bcc02081a7020a3bc470981b1072e09840008a8c872f137c0b285a3155a2ae43668a9e834f3bcc1cb81ed04c22a0453d81a714fd0e5e2d18a8280ef360c734407589be02bc03a842103da0e5c6e0862d0cbe0eec7798a3718a201dc5028c7887773bcc4ea8077180a0e9c5e843979de626245598abd00ee0e9c5674075815e137c21081ed1de633042d1897b155e01dc55f8a050cb23a04550400b89be002c0578397176629d40c780cb00ea01ca1cbc0af033e0e5c0c880cf0f760e860658a6a872f02bc0cf8a6d01963bbc06787ba80eb0eec307400b801602bc03a8bb303f60e5c5528085036638ac08f811715920094549439783f62adc567866d0046045c1b58ea3152501d61cb80750d2a29fa1cbc07514f90096012831080eb032c77780751b8106ee32883a08017137c057800b08420e5c5d981fb00863e7c55e86810c4e19440dd439788061a5466081fb1541002e05784df0842002c5d98397157a0bfc63c4397976607ec5d98681072e189a005c403001633040fd8abe880733045d743bf809215e46984261809209821d9ce0f016100e601c8af081830ce47da8013064900e601c80c101610e0620c83b28667092c239894884c33dac6e0421f8b7e2ce2060cadb0666141c199821f1a72119401e84031ebe137c0f68261192614a41df81f7096e0b7c0448db101810986232845f04c207b41ae84df0622127c27386dd0c5e39a408a86d71a91087e199821f15de15c4579421f84c207b426f83bd05be142c24f848f043e2cfa199cadb007a137c2468f5f1a7211740fb8381066602246d881ed01831cdc08f80c08703155469c84df04c20e02246caef19822bd2130c4df04c207b43b54381877a149416f8425047209140c28a0d00b100062508d0f199e00047ce86c8843b0ef46a08d971cea0ddc22985c7091a0ffa01cc0390161030608b8afe80732b6c01c8507007203040f6835d1a721004285845f070217fc1ae821c8bff12840e584e70daa1b7439f866112e6194c59b438183da0d745878b130942139c36e86610cce194a10fc2fd0832242c37388d0818300e4285821f0a1607b41c08b3d01822d521c0c1ed0396137c323421f83da2c2458980c185fa199c3f9403989be030456e8ae50322087c04a8d3915c2117c01c421f95ca2b8c1aa821f15bd002e0c881cb001600043b240c18702030457a8ae903221a545778d3908be00e458b40c18702137c04a80c0801706440f681cb00150e066608381176516fe5a58dd11699168e6e080cb1f6d01d603a86288693364c1a48d5c8b3f364c6ae854b19ce05a2246cd09018a3522200cd3f091a34e20b4c169080115c637d8680891f01443408cb90c5216fc3498b7b07fd01e616380790bc6167a210c0850f2a010c15083250a9e158c5ca8377018e0e4418884c91f2a108c01d850d1de6114c2c485c70b4604146a48d190d5a15c42ff40959a7234fc2478421012a3f42005c765040e002c371865a8deb1e541508043064a05fe7dc817e82d305a41ff46f183da374457b46ed85fa1692375c7fb10551b9e17282391d691b2e1e186ca8dc719040b046df86e20eba366ca051d021962365c10507c90db61b687068d8f045c79840f9822e03e235ec93d037903065848b3b0d2a2c6204acf5f1e22030411c8473012900ae043802b13a11ae677b86b90dcd1aee11782d08d2b064434a46b9800a379a298c1e90a62273a358cab308622a62015cf87005633747b442339b96377c11942038362080c79580ef02f51a861e482de8d2b05440d98f7a8c9319240f681e918911a465e381b715ed1a2e65880a88ab30bdc2ac46319db2045c318467f81e229ea2cec9f1028d08ce6978dcb002600742b183250aae08ca13cc2790b3919ce67383368b1b045c7138e508a4f00c45db42519e2e0e1c12843cb8a36) (ReplayFast.packedGroup 6 0x12cc75180d903f500a60dd85cb08a600a20ddc3bd0726352205acd39009a0c4418384f10e2e1c0c6a4409f8c7a1d7203fc1bb00fe027c05a411b95222c1453f40b597ee3d64546409f8a02027c7ac829317e9027e18c81a302362a1a03fc0b50376021418c81df151a01242fa8edf17fe18346528bc70a0207a403f83ed013d077e28081de840707a41df41ed8d322a120efc1bb03da077c5e28a8b174607a40248edf022e189404f41ed816a06ec042831900fe077c54585f517f9077e149827b14fd06ee05780b5813a02d405881bb03be24f40f68bf71c1a2fb20f6c1d1041e2f9c0e18bc083bf071c0e886d317ea0d0c2818c08838f1b645fb41bb8632068c45a8af1082a249205ac09d016202d428081c7006e06ec5e281b70dd207a4310865f0a06194c60441bb9afe3c8c5f68bc71a7201340f481ba838f2bd457b827b15d506ee2368eaf0ed60c4205ac09d0162027405a812b037624f40e38af317423f045f441c78d322bbc0908b9c837706ec5798ba117fe2ff40788e188377103c08f8834816b02d449e81bb15e62fa414d8bc2816b02d40dd8af317fe3c8c5fe41bb86b61a64073cbbf17da113c57740b5813a02d428181070bfa078c26e40b59ebe02d44eb8e5f01cd01fe082807f020a033c6c98d5d0b5e152c2b58ce712590576207811f0f6904de0658a5a8267159c3fc411d950a1adc5444075800a2be2027c311009b13ac69c400b97f2001420a800b174d01065f78699180100e62ca8a90804f00145fc40239f72396a007c05d066e39d41b08d5e8017045c19e86390d8d001604e800b004600142838000800b008c0078005015e2a1a011c00f00ea027401c8f850c622e64007809d007201d47c2800b1782008c7b18bba804707b42ac400f80ea0c641e781a306e207b426f809d03ee105446e400b801602bc007400b80160014546400f80162bdc00580751f0a2f1a005c027015e01d4013809d001e0f3c000847b004600140458d0d0015008e25081ed06ba0bdc0e783a7140a3be432d8659023e047439f8ca50d46130c79d8e4b197e39bc379842d009e17146a68462801f009c057800f000a2a1a007c02700ea1284002835d082a0dc4334800f004602bc1f78a7c804f01d425081ed06ba027402683cf007200dc32782f903a205742ac81d5004e010431084351cde1bcc32f841b0aea194c360404d80ea07b4002835d09be02740998039006e07440138041009a04da099c0750632068c08dc41506e22492026c04d1cde117c69c407f862a0d2203ac07f00ea00140578a8280ff01d42a28aec80eb01d408d80af00ea010c78a807e823701d4057811a80ff001426f809d1516257c660807f1509046e03a8043064e10ac002835d151a14c453f407f88421bd203ac09d00ea0ecc09984af00fe027403a81330766046c2578baf17d61a545df41338236027403a83b3000a071c542411b813a01d41d984df012a02c203fccc10d022ecc0dd862680eb02741da8d3f1cea10ac2a7807500720f3c1be83611ebe01fc0ef835d0a622c646608b1c80ff0ed473a8d3f0a9e027403a8039079e0df41b08f5f0856112c2858af7013a00e457786810c4e1cfc72584bf03962c4a03ac075076a34fc21581ed09be027417c807f02360254099821f1982320c5248202843f31b451c8202826708b47d182df03ee199c0f0875082370ed469f842b05f200142008bed0d02189c328844b083a38f45e3407f9a7e10ac17c8e750a9e0f3c1be83611ebe01fc099848880ff00142258bed0d02189c30d807e80eb0ed469f842b000a137c04e82c900ea00e417c8bed0d02189c30d811b02673304602411b889601fe708841c80eb0ed426f82c91a7e10ac0f68415023601fc10f8075070e2bba03fc3b51a7e10ac26f82c902360d7423d844b02661284577868100fe189c586873f1cb904ce20a800507f62cf41c380748237046c17c813318ea30bc660844b1919080e10e850c823703f420a811f0456394c03a862b0c7a390203ac35d023e099411540418daa1b7436d861b0cc23ae47438090800b09841ae80cb00ea0eec6e086290c5632d431e8d69005a001408d8e1304062f6c7798105179a01045cd4203819636d47358bcd02062e6a08dc0cb023601d45d640059b8218b432f81ed077601d4002820317c22f6c7798a051799080e065806b082a033c3f340059b8218a465a8d69000a189c32880cb023601d41e98c2680eb032c04e83a5075e3ef42d1811b1766080c03a8bf4875f0e941d785a31b8218a465a8d69005a3c5457a43a5813a0eec1d2844b00ea168c5fa82039b8218a465a8d69000a032c039862b0c7a189c32885a30406156c5e243a58776010c06583af0762370408d86270c5218ac39f8651196a18f41938d6900e610ac00283d718560e9460f43d78406156c7258c22877701ac1dac09d01610ec604e83cf00150ebe035809d072f022c058438985fa0dee06584151ac50c36641815f18d90bfe7b7809085bb159c41c417f864a05fc19342a788a6365a152c0f50b1901fe186807f0769003e07a8117001e0f5a13ec1cb0cc909d60658a8c84ab0d4c73b4231882217b2102c355143507ee1bc847c82eb288c0ba41f5894237ca0f7c04503e9077e5a886f11679071e6608a8a835f0c4c2dc41a79e3a336c44a405180a2012454241338266)) (q (ReplayFast.packedGroup 6 0x142428380db0b6e3c2418183990ffa20c460785671165036e283850907d23c7407c800501b601d41a680eb19f2159414840f98696132c1f240db800a023416f807519f21c9202bc6fd034603e44004049826a1e9c08e87fc804b003c02b80250086040c00b800501b63c54547804901a6301c5ea8bc9032a0bdc0da880c804b005c00280db004a009e54780271eb22f8a07ccbf906e22f8a012c00f00ae02240128005002e036c02b800f0bc204147098005151e149c02480051eb61d4c6188df1188d036e0578057876a003c02b808901b634fc26486a081b7015c00b80050592010202bc017000a015c07c80db18ba2cd46c58aba81b703fc002845501b503fe0028b471eb2299a07cc005002e015c0078f6300ea3d545f180db800a3acc30e8cb51dbe2a3a02bc01700ae022406d86a1093e00145fc8af901a62f240db81e90d71036e0028be3000a2fe457c83451801015e02b83c3001e005c044800505be127c06d80f917de2be46bf8be281f3350428382df050e3d7c69c8509084a14fc2668303048a07fc140826281b70014600800506b62be45f18bc9006e07047e14057802e003c0028f6317a9005e27f800f8262052400b80db001e00145fc8c0b151e105407f81cf1eb239ac5f180570c7101de04e81f705ee2a5455481e900ed005e007801701f2047c002825b001e04c407c8017023e0bdc00285e1029a2e9c06981171b0639420a6c00515aa2a5408b80f3028e18e40bc8aa881f304c406d8085002e003c002810501f235741a485e1019e17ec09a8a8f01a632dc3148cb51b3e3baa07cc131001e00140a482f7180203e45474149800a003c00b8bd4826302bc06d411f800a2f5207cc0cb081e047c70f8e250299013620a8bf8802f005c0078005009a03e45fc80d3174e105408b83b901ea151c0a480af0bc103e6007800517f2034c6058af9174e074407c404d801e001406d8db7015e17845e48bb7009a2a3a06cc40f082a31fa00bc0db0212003c04e801701b20ef46ae8d93049216bc2da85a902d20d84673813108421e5401d8dae81b3005c06d80af019e001400785e1013a04ac06c40e9981e10643da40d9800a03360ae8c00802f036c05780cf000a003c2f08ef31dda070c17e8419002e03643ef40179dda036c084809d019a094c1a080e919ca0aac00b8898819b001400780db1de602bc2f08eed03860bf40678161008606ac2ae80cd0651070e6198ad9009a31320d5c09d03ee3bb400287e10fa607a46268a190ace03343244161813a07dc00281610fa60bf46478c670bea2b620b0c005013a07a40b28aa90bea311a098c3bd02d206ec6ff8d08823b03240a2802881d7306c647812118cd036e00780051792034c57c844f181503667768107078623dc04486a11aba364c6a081690b6a0abc1b081df06a203ac211866e8133100404a408d822e047c60c406d88321054563404d8092013202bc6af0b32015c26240518cb6081a026c18f1be201b2014c7b5105e04fc401400f801e00a402680d9015e033c046805104ea2a345fb8bed082a0d5c1528ba5178e391c3628bb50c5636dc31e83f680a3023406d850100a202645fa8bc117ce06540dc81e91f4d046e0b08a7c81b7140c06d408d808602143ca83250a9e0df41b0808d0511036e08d8a8681b30ef403fcd4101b10136007807f009a2f6c20a80af019e02d4541409981960472026c07f17c200a40078bbd015e2a0c06580988053013400780af019e00a406d80cb01ce2fcc08ec4150fcd039e20787e681b704745434029809a003c03f8029008602143ca83250a9e0df41b1836105be02362758334809b003c03f8029015e033c04e808d0256013428181ed01961364601869917e1013611987950a06336c0268419016a2a24545811f05b902d606587e6809b300c548840f023e032c3da402997ba103c08f80af150601240658e1f1c5218a431580ef196a18f40a682f7179a376c5d6818f00d9003e04e804d00522bdc0078f330162276469f8e751f7211641658f5f178e37ac5f6400f80522bdc026800f013a02c45e381e913b2276c69f8e750a9e0ddc2818309181a2e947b282fd0832036a014c04d013a00a40588d3f1cea153c281837d06c23d7c05a80e703862f041a18bca81cf2f9c1a18bf0816b2bec5758b0515e100a6026800f013a02c41de8d411a7e39d41bb803b0aae00a473a83bd1a8200ec2ab85010a0634fc2a7856b0856027405a8d39019213c47e88715031a0e0c0d58bca809b003c03f8be115da01345ed83430a062f92026c1d1177a07a40e18bd90a022f7c66c8a831a720134281846d1d5e0c445f284190ed9003e10780e715ee2ffc00783b517ee3f1c73a400f81ce2ffc107809d001e1a645f6400f801e02c2073c20f013a04c40588d3f1cea153c1be83611ebe039a098c131076907b60f68a8881cf039c1ab824f089e1a645e1421f81123a82098c20f001e04c4073824f06ae074422782b31731039e5f4835b01cd04c673a8377071e140c01f809d011214041e182df065212cc4968089026235cc7a681fa801f140c73a83771a7e153c2aa8f5f0782377c1c88ce3001e094c387420f80fe2f845768bdd06b611ba06cc03b1ac902660428311019e06e40f480d903be13bc04c87c283bf364c2d08d5c81b30ef418083fe811b02141e1808d05be) (q (ReplayFast.packedGroup 6 0x2c415980870d42141c5698ad905560a6c08842ad85fa0e64569829b15b10aae181829b83b22aac34a8a9c8503253454142618626331a088c111101d097e5488a8f0dda29fa12dc23314b5095655186ed159908ce055819c80a306dc0f580508457375475e422985260dc44a681b7036905f61af81b480a3115c02840e9877a03fc07c80e902f9082e1de8d411b260d842c441dd83a23cf40ea417d9a9606ec12385d0818708a431a405f86c2021c0618d090486017c0be41db8a8216e20e2c2e3055a0a020e1ceb31f9218720e0c0af0525059e6348c7b02ce2d020bfc2fd1521059633f8a5a82c30c8c1b083911f720cca087c0870a7e0f82082c7cd0f960e7c3e740d7877a084a003c0071b7102960f7817e8057018c022802b1b2d027603580ce812f0bac14282ed0151000600084ff03d100060008255041e029400084df03ee025c05781b5031e06cc41d8507033d000670984df03ee02bc05280d704aa027408780010a0a0c0c067839901961f4a04ecef301ae384c07780a5013a0bbc08e40d79c2602bc04e8319020a068c12a84df03ee033c06b80050fad031e3ee890b027620b2042c085010e0a4a052c0af03390276057809d038a3ef412f82e0813b027405281b50d2a083a052c09d012e02bc26f81f704063ef40cf8eef0c92070c5d981b31075027626f80af019e37dc0fb80cb02ca1f5204bc0af03b607740d880970a0e02940c882610386063c17b84330139025e0ed809703ba06c426f80c71f7a07140b281cf04b60aac10540c783ba137c04280a503220a6c0b0825b038600c479681c10f2a0a84192843d09a2031c6f240a583d638f434a8cd3031602940e941db89be07dc0ed81dd046607ac11682f70456032c4638c970fa90bbe6f0826482d305a4057825f819e097a10cc52f19a105a6057819d023a00041778219019602bc06787e70832142c0b442ef81963bcc057850b06060e6406787dc843302bc10c819c85c3000408f42dd99a206546df4219843206d212fc415000a1f9a12ac1eb0369014e019841500a506f62a581ae80ab3c747848e3a80a71c241b880cb0d1a1a9c30b83851a62011c19b4009837a13fc04c4007870e0d4c1b88407076e1a0c344868f0d3e1aac6658e03065a09541f983ad0dbe0f54003800900a6015417085750a6e097c78c830f0ce2107c28a42db8d661d82162c1fb0966002a12ec54f04b90ace04383108557334c052c6590149052e20c814a800b00141d040f7800a03da152c0050a690a7e002889a81af001406b429b800a26d2149c00515b50a460028a76850f00145b7427b800a26ba13bc00516cd09960028b5884c300145bf425b800a2e02127c00516c509260028b76846700145b9422d800a2dd2115c00514d9083e0028b5a840700145b041ed800a2da20f4c00516d9074e0028b88839f00145c341c5800a29c20e1c005170907060028b82836b00145ae41ab800a29ca0cec00514d506460028a6e8317001453a4179800a2e2a0b4c00516f9058600289b282bb0644106415786b213a20a6c14d0f9622bc1d488a6829b05343e483a3115505361ce839b0f9d0276106809d0cb905261b783750c1504c603e809306a60e1c20383b70c32187c34f8f19199609541f984a3094a37246aa83d905c20db443c40c792920ccc063844b02ad036e0e880da825700145b54121880234fc73a837701f236ba08fca87015a04760028b6481ff03fc16f41178bd224d2081c3fd05de160207fc29701d60ffa052c18f014903e629483c701d60a7c1ff40eb878e161416f40e98a5a12dc14440dd8b82102443f40db8122327c76140d3806a074c2188f6f0125033610482db1b5902760c78031196a190c73d409b85fa0bdc2cd4095839e0832046cad306862b0a03bc2f70b3209f203ac469031501a62f983fe80bb3c8c568404d9dde09dc5454043805e00dc54140418a3a3ce2013c4670181009625381c503a9005e2068da8801f1c541c1400b81120f0c16f4005804a001400b800b01de01042f0800f17f22e9c0698a8f082a1632007c025002e009c0208085001e027403a80431f7a108402e8069009901d600580270212009400b8041000a01d40698be304062f2203acab5155206d403b405d804a005c02080050bc2033c04e812b019901060578027813a02c400780250016043408585b7002e0274013803f1c1e34fc2578e75012a0ddc1ee80410a1209240dd803b09ae395c16085b10b9a007411782d10a3e32cc69d4041800a0102013c00f004a002c086810b0b6e005c002809d004e38ec02e8bef15f211245f1405d8a0e3d7c69c805d0ce60e3428485190a3611cc12285d102523522013c017004a001403a8ba717c60484600400b802e00940078005004e002c021809b011a02bc06785e10f59023612d8bd4809b0ef412480dd1bf9002e00b8025000a013404685e1001601d2046c025002e00140268027001e174c03a8bf9174e0b145f7404d876a003c0138017004a001469f805700ea33e4026405789aa3572026c017004a001404e812b011a1ffa013c017000a01340578027000a005c007804d004a02bc2f080cf013a142406d812b011a03a2026c017001e001402b80db009a003c00b802500ae036c002807517f22e9c0ce8be281b70ef4284859e80af009400b800f000a0274095808d00ae) (ReplayFast.packedGroup 6 0x92c02c801500ba0e54248856880bb093471d83bd0a1614fc07440519c1a093a021c4a103b9009e35f870109420334104820706aa1392011c0b1001b05a40f44007832a367c6b38094800706740068a8704b6001c541800d00463d1453f8a8f000636ac53e402389be096c09b8007150612c401189611512257453f800314fa00d42f38a8b004e2a142c581308007000c016c0450649001e0798a8d04b600dc53f800707ea2a2a003c00700462a240068a87076e29fc12d803706163d1454783590675001e4ae8023151225840068a8704b6001c3778a84801b096c0068043150604dc53f84a712ba008c5448961079e12c4119806d086a10b476a81d50c32328c0168a7b02ca161c773853b01c202cc13c402d826e096c258800d008629fc2538a8303aa16441e18212801b04dc016825b0962000c0288a7b0786003408383e280a3008c5448ebf0c3e18f408c8503152100b60798a8d151e01740118a7f005a112c5448a7d0a16055c548402d805a2a0c0368a83086a10dc12d804300ba29fc23d83cf096201442d28ed5004a096417b82fd0c4219542ad8da502a63c34325819680db096c2588e8880bb29fc12d84b1151e2a2c0808a8304361a5453e802b15090036005849f0006003436886231e920242006c4c108560c8a001c25b06d6000c5418ec500062a0c12d836b1a161a3431180430dd201b2001c00301e6003402e8e6115a901760068003005b1284547400d80462a240168023001a0cac33b80f3070e033c13a805c805b008c006832b0cee000c0168387019e178402ec40f0fe900b612d81d1005a10ac26086c90da2334c31181a514fd00b612d81d100460034195867701e608cc6cb8327005a1b9430c808114f601740f2840f070e22b202ec25b00ee000c776825e801b2a140018023001a06ac0318e3106c2028a006c00d00ee0174541808d08be0ddc1ac825b0006008c16c819100c638c4051c391018a1a2a046c0230181017602e825a80db03cc553400d951e000e09b850112be096c0368077033a12c4001800d0cfe29ec04886190d3e07bc011821512f605bc4c2400d80da01dc0ce808712c60b12001c06d00ee0674043825b096203cc119819f00060b142b085230aba26244b681e11b8e1202001c0230cfe29ec04886210c3219146518a891c6e0034001811b151501de1b5825b096201dc29c8a8680ef008c544405d86d60172036c25b09620dac140405d8962253201cc5190359008e12d813703a2008c285823301622a4401185010076021c09b8343023e0ef415980ff02b2127c01c86210c3e1b3c32f863d0986164471d8d5d1a1203bc031814a807304dc0798ebf012229ec07780770691008e011850300da017409b808d0da62a0c20a813701e600e40a8406d80ba008c561850300da2b1c17e817e811b023409b405d846602c4011815d00460acc25980870a0601541de80f300760c040ac83ff0376082c68480c3019e38ec16680de80472a3c09b8a8b004619fc04886210db6393454181370662067453f8a7d005608145424023826e2a2c19884a100ba022403b86210d9e130c2c886a1148204dc7978a830942130421580f314fa008c44a40779dee024408f80ef1dda0674732810301a1017609b80f30146047c5588ef70c421b3c02e80db1c96354c151842b085e1ac46cb8a8280bb047c77b86210cfa1b3c558813701e608cc568805d156a2a0c03b80fb05ee16641548e4915360634110842b008a3682051c137014638ec6c9859101de036c04882910c420acc3678a1e81473d24079823303c6028c0858806814704dc1b5894d15063d2404886210d9e002c24f84c10856033c09b87c71b2e178405180d3151505fe2b389310f42242a0aec08713c23e1c7188eaf09d61fbc1fc82de82b308ec123824b02e20eaa09bc0f315190446287828481e729fc079815914f903ce12d80f3023e1b646fb8a8281e714240bf84ff0a12141c0ae8233031629a453281b10ace04dc1818a6103e61334088800b01e629ea0f9c57f113d04de1198a6914ca159c0ec857f026d06c6119818b0a0e29942848a6909fe05740d8857f0ace04de11980cf026e1fa20c5c4ff0a12141c0c58a8302ba06dc01b8ed50b4a188430e8ad115b2197c303868712ae0c74241847f0a0e13fc12a8485114505760ac823302b9062e27f850902b208cc6fb815d94ba2a743768a9a82b3141c284825b03160564543858b039205742bd4159806a062c0ac81c909fe047c56c82b50b1607cc049418b89fe2a3c284818b0536132c1558a7f02ae1a546d58ac901de3572155cad30d2a2aaa14dc1c9006a002c33f809302bb36ac310865f02ba0bf45554255899a0ab4088800b0cfd062e0ce823314d20954266818a84ab08cc0ac8373033e297c0d98137019e1eda0c5c2b314c6055c52f415d82ba2a92088c4ff02220aac0c58acb08220a6a0c5c4ff02220aac119818b14c61704208808505c1062e28384ff02220aac12a818b1592021c2e0841105c3159448b8efb1041095608884ff09ae0aac0d882e1023e105c77b86210c3e197c35a863d12ae09542e081190bde29ec24180890aca24ea170c11109fe133415581b10122187c31e800b14f6046412a42ab95b208cc53485a515550446266823301620acc08f8111082e0a6e40c8efb1215044627f84cd0466)))) (q (q (ReplayFast.packedGroup 6 0x3bbc41f407f80020234040807f05420c8c0428ccd19621fba03fc0011a7e033c04680ab0102000c03f80950132103c05a40999a7e0234040800318ee31cc1128c3e812b00bc65e8bfd032a0cfc600407f819e000c0658095167601fc5a540959ae21834347809501ce2ce204acf1702be2d3a027c0011a7e000c055804f012a02340408099081e036420a8166813334fc00180cf01690256046808102c20a82048c0cb033e033c02687ba811f002c0de408d800234fc067844b0156000c283865703c2022e06587c680a3002c16a80508113032c3de87c1073e1efa03dc24100f5021e5a18b4b167610540658250810b00041918de51c6102062808d3f0006033c06580811b2e14aa040c5011a7e000c6cb8eee80ff103c128407b846a06845114077851601dc2f285df0bd6248a03bc0770bc617a44aa4077923e176c490402783a2392c06d81eb1b4a009c6c0853d0ca63f7203ac419029d01be00583bd01fd01b61868c8680d304b40004067876e173a032c5290a3a16ec69182fa80bb085c000405988a2110c0cf40578d2e3cd45948c2a80ab0004055804e80a30444168404f8002013c05680030196033c08686fd0f59013e00080ad0006032c067800b000200d409187e701a203ac3d9813d0fba17dc67940498196027a01fc0011f56068c05680cf0fc6000a01ece65000100d600080d100160f2418040298016000403183c91ed20b7c47380d080470ef40858d5d03be01a200ec00b077a35740ef85af01fd005e00080ad000500560858d92801f02b4000400d81560002005c087000100260e881be800b012409a80290282050c3d84001800a002400080030046140c27f800b03da04ac1438595082e0bf413e820f034e033c06581328017000401184ff000600240f6812b02fa080a000c00b00020a4c28484ff00b20a1a005c0090016140c0f6812b03d200340b4829303a2393417f89070405003607e81c080130024001800d040602bc114400d8a16383c005c28702560d0c0e0400980d60172002c11d001e140400581ed002a34fc0018009001a0014149827711d6093a002c00b1a7e00344588677001a033c13b824f070e103c00287f4802b003400785031f220a1c00b82768013002c00a8df7000200240584015802a00740424015802a002c6cb8441008a0c940078555007607ea00ec00b002a011419283771b2e11040068555003a0cdc19c8ddf19260b2c044800b06ee003c00684f1006a0f7c267877f186a03dc3944035869e0d341f2858f038a1c3a00ac00b001a003c00a8cad0069005601f8339007a11b400a8298807f004c03283271bca371c2368334807b155419b83391bbe11b40fd4035801e002c35e80b0801f07a400781690525003e005800d001e0b241cb400f801e033c001824f0196002c0068277070e23ac14987e50cee32b2007c24f0016003473a86771a7e07a4007847b08e224ac13b400f801634fc21581e903da112c221820f0256072c0b484a1052600d4745400b8406003c058800f0526003413b803d0256002c13285870a120a1a005c03d0256003c1498509007e12b4005403f850e0bf402881e8807b003c149803d1e4607b201ec03f04ca003c1498037001a09dc0e8808f0c42186436d868f009e093c1c383531c062534302832d008e0dac107845f007a066403d8ecb03321274285871d1825013e00682771a72087c49e850b08be127c0f4828706b23b8201fc00f0526003413b80f11c3207b42858587050d003e05780cf000a00340738276801b013c101803f0a020ef4006808b1a8202c4281803b1cea01542ab8377001e00ec27f808b0b960a9c75d8404807f0034045802300ce39d41bb809903ee06ec01f806f00e900fe01d8e7506ee00fc69f83bd1a8211442d882830a12135c02b8e5709aa0b0400e810b0b9a08bc168851f00d901d673a8377007602640dd83bd007e143410e85c90be617dc7d181e11aba002c16f810b0f36007435d406f877a350401d8e7506ee00fc69f850b0896141c24b8daf024207842e6801d03fa01b6659807a80cf013c101400d852600340278203077a01fc149405b9b9e364a027c04f0526016c0f680af00bb1404011405b809e0a4c000812b015e0b7400140518b4a06d2027c037009e07a428081ed036a0fd427f812a809f013c127835500a207b423082d90369014601b83bd0a0e010c095404f80b6000c18c8d391ebe01440ef838b01de3acc310861f0d9e18f402781e900ba141c285812b050e393c3ae85f9041d0176077827b01160ef46a081ed0d3611cc2128e0b1c32146c10f820f02561934085404f9a72140c280804f09e20154007c00f050d016e01b83bd00d6008c4c1860f01963b5c0378073008e093c697819503d901660f48f890369014650680591cea01440c2805b015e01ec149803d040607b4705820e80b3283402d8185015e0a4c11c80511f2e0914120824d049634ec02c8015007a01740338d091259019e1b582450472092c7af806719ce379428c854b0aa6077c18880ef093e01b428484cd060a17446a4812901c60b5413182a5045a074c13f81ce80db0a7c18f817917c224e4124405180a2092c2358d0909222834496405d80b6283469d81a280a339d4101805d015e0a4c235805080bb283403581870312061403a811f08d6091411c8241049a) (q (ReplayFast.packedGroup 6 0x8c5a682191695009e01487e6803b005c0658027003a3bb400b809d01960f0c0118035000629041f185b506fe02dc1b28065055e0242013c017013a008c01a800d03c61f1a00ec023006a003400b809d003a078c045401d801a000c0288aed001a000c0288cff002e008c01a802f1f26187465a801d001a000c67f8017013a032c013840f0f5d009e00b8023006a3e4c30e8cb50c42195436d865f0d9e00bc00183cf1872318c0b98d71004e3154630809518c90076001801701d2007401c805909ee0cd40b98bd880a3008c01a805100b63c946c9405b802e027400b80cb01ce2e8407887ac80a3005c04e800d019601440738af280a3003402880e9003a00e402c84f7066a2bba028c017006605cc65e860f0d0a016c57940298196005a011c4ff007614240118029077a01bc04b8d411a12036a014c0230052158c33b836701b500a62848507005215cc27f80c5002e01e4028892d017e035203cc573180624b406a825300f101460408935044620da014c017013a13fc28480170046031411d839501961f9c3f687e507d610646014023814e02a428385090006003427f80bd01d20ef406f8029099a132c27c842503fe008c0518245053a014205ec0a70152141c2aa84ff017a028c0978ccd01b502f67568cb11bf502b61c880a68127060c0264081810220cc1f5883481030fc4111892880db00ec03084fd048a11d202cc3bd07fd00fe01f800e806b00340eb81d10d21002e1dc80f5084e005a000c00b0001007e00f80c70f6604f43f3401f8192031c0a281391069005600a80170196005c00181a31f5602743f84015882a103c5a0400f802e00541e48063006a01b402c802b01da352404e801f01b2027c2e88509001e0f7c15e8080801f14240748003001e38ea036c055002a018c37c8d48802b005402a806d01260ef41ff80ad02b501b602a806d002e024c05e80ad81d20ef41ff8585015a16b414b40bd8bfa078c0658104802b015400a80938216357200ac055002a0f7c01c40918f9a1f140a187a8810317f4331406d813a005a011c0e9021600e4011829680d709ac06a405980c6044a01fc003006a00fc083801c809f07ac0dc8208809b01ac0d0404580d6066a01ec06b033d008e0018022803b000c00e40398006077a016c5f1051900ae0318580801f00e474c837e801318f46b64003801e00240018091001a01140078003019600b46cf86150c0e0654015803d0856121c245845f0ace02a4026804f0a062c8a027c00f0006032c6cf860d0d1e012c6ba802b164101360158b18808b00340078003019600b46cf860f0e7e00f421589cf007a11440158af6805b00340048af5005700b40078003032a00f40228451001e000c004802b005e301421c8bea808b0024016800f009900ae0048045005500b6016806d001e000c0178009007a013c6b7860f0c361b94602404f88a210f42268bb313a627546d380e100f6006c05683e7178a301c0778daa805b01b41e78009001e000c01e80cf01d600b41b5832106ee01640658d6f0c261eec02786ab047a067c0b58d9b0932072461a81cd070211043ed84bd0fd2133c12b80bd0fd50166067800300b234b2016c00f0006032c0678009001e00b4295406d80da029c018800f0006032c040406d807a01b4228800f000600bc215809301e615445f340f3805e35ec307861b0c823a7c5d881c903262f02049c03d00da1144004842b176634845e2406d81d6003c0018009019601b401880a70103003c0678009007a01544eb87bb0102067a036c02f1ade183c306861b0d1e3a7c636806d11d631f401a8c1710ca024a075c00f0006376464c400b8016143a04bc00b02b1000604b800081d30acc00040e380160982015c02b00010386005825c81bf002c1ed40db821e000206cc00b01d5034e00581ae81a33da400040cd8b3a0002062c00b0ac9030e4f4800081830bcc00040b980160aea05ac2d7000102ce06880008037002c00d40b1801605c2030c061000102be0058288815b0d1c00040ab83e20002054cf870001029e7188000814b180400040a38fde000204fc12700010266005832e812b1bbc000408d80160c4a044c00b0601021600582e88103002c0b1407f8152000203dc00b05bd018e091800080bf029c000403180c60002004c00d0896003c00180090062032c28580cf09b22c4a018c05f0012003c00180cb0a02072c285803d0856003c001818f00f600c4006820d05fa2d5c33d8b2280f700c432d865d0c82272a02fc009001a00f42218af68013002401e844308962ed4007803d088609d4001802f0856063c0e48c9c80130004225800f000600f42158c990c3a32d400486ef019600bc2708173175d00260078003007a10ac004844b019613845db404f80d6033c06587c71b361eea022c001008a08547188ee9014900f601e836b064500f61918001010a013c03f83bd1a8234fc067808d015602040018095007a067c02f8243046a3ea47cb808880bf002c222865703c2032c3db403d8002002c1bc837701f20ef46a0808d1a7e011403d805f1d2a00f475280a7024a02e418b40958002002c1bc837701f20ef46a082b3031a0134022884502ea017c2228e9503c60a5c0aa8d031b750216000804f00fe0ef46a082b31a7e0234055808100063e1c191802b0a4a3a5c0cf865703c2) (ReplayFast.packedGroup 6 0x84400d4013802613fc0098501004100c600382b9014a0432010c007002e3bbc01e85d70006002422d800d03c200d44208843082e015a009c01700620024009802105fa010a010c031002600840068023008a011c02681b316361044024404d800e003458580dd1619011e0e481b7008e3084024c5c110fd011e0038411082e30a2022c0230012164402381c9008a10446184047801a10fa022c007039230c40338c2c8087219c161883e806300c42838eee8063175c28680070026008401180430bae000c004845b01a6150424e8031005a175c23c829d06d100c6018802906d1010e00385d70006002422d80d30a8212740168041047608e405684788073001c006810d0dfa0a52014c5d7005100b600380090bae0f2a014ccf505ca01fa010c0070012175c67e857d03f2027c1228031004200a428d85b90a0e11dc26a84288053157c00485d719fa07e411f800d0afa00a40f085b309a602bc29940298bae00240fc824519fa027c01884790abe08fc2be80bb002600a42d98533099602ba014c007000600242eb845b005a00d417e883d093a3bba009c017007a141c009827104de08ec00b803d0926001c2eb8009008202a46a5892c8027005c01e8009008a092c1268241048a06040c28183001a004c2838007006a175c0048041002e01140c2824b011a023c0ed80a91bae352c0a6401383c2134c26d85a70b6601ec21483cd0a660f1403440098026002413485d7060a005c00f85070052175c004801304d20bd467a8017014206340068035041a000c32d865d00fe186c39f8cb5008e00e469e807100662cca01cc007193207d46e18b2d006601c2014c5d70012004c1348017060a140400f4027818a027c01c400985fa009c00b803b0026175c004890b121e157c2f2890d04e2126c049850d003e01841588088804f005c00985d70a0e13fc0048039003f091411b804c8027007c00980770bae01d403b85d7010a0bf4163401f8046004c2eb801f0baa009a00fc4ff000e003400a80070086007c014803505ea005c006800300b2316c76a86210cbe0124636861101450126195804880b3001c0178c990c42187432f8cb50ca6079c051805902e631a202cc2f500b600bc64c86210cbe194c0f38cbd000e028c2808c6a80870164003800d002900a62eb85d50026009e20c8200803f004c01382e70bae007c01485db0bca250a014c9410bbe2512013c9331262176449a85d705ce007e15885d70161004e0098027005200342eb84ff09ea1404276803500f61b8402e805f003e01ac0218b8d03c20392035c27305fa21a4414813b0f71007e02f80170bae1b847778b8d008609cc00f405d81820ac403f40298012004e013800d0bae09b42b7802919ea0b9417180ab09fe004c010806d06960174035406d818609b42ae850102ee146c036406b800e00a4171826d0606099c7a881e1021a0b4a02cc389002d01260038c6d18b60a3c5a240278092016400b824700d6106401340758046031202cc2fd0832242a024c5d7005200e40044043892a150c2b640098086243c00489108087010c49985e31289010e2ee8116807302e406c85d0805309b41824023800e015200ec007186d003e00385170a4216e2004c5db1215001e00b809d0196136400e800f0212002457d8017000e007400781070052002401980ef00463acc30e861f181a2ea465a863d1ada01446018095077a010c607400f802e0024003801d01de0e64065800f0d3a3acc1b5861d0c3e32d431e8d311dba355c0a38047180604540748e3b00fe352404684fb05e1003e003800d001e00e400483d08053002402c8049001a00a45a9807388320f42014c01700120124003801d01de00a2024c017000e0074077804900df032c0e14049802e0024003801d01de008c0658d9f001a0864309804916a9016600b8007003a03bc011810900b206540658073043201bc3074059803a042400b8009000e03bc57a80299d66187c0248c088013005c0038029001a007407780030a1601d410c8059020e16bc7638af517460dac7598e3b0c3e00245fe4059802e001c03a80290432142c02c82f717a10166003801d01de01e4759861f0c7a188432f807503a2016401480cc80f3005c003807500520864285800d15e901d6285801700520034003801d01de008c037860f1b3e301202cc017001a001c019801d01de008c02c806f0c1e05cc5f6406f8c363acc57b4059802e0034003801d01de008c02c806f0c1201d4759861f0c7a01e45f48bcf05ee355a03cc007002e0074077869d06d600cc0748e3b093e1644699407580b201bc0068aee80df005c00e80ef000e00340198173197a183c30d8eb3001e2bca02cc017003a03bc003800d006616bc02c8173197a183c30d86851d660c6c7a38af280b316bc00e8107002e03bc003800d173a2bbc76c81d10c3e035c31e8d6d17d1001e02c801d0006001c0848aec800f005c02c801d01de000c011806f001a2ccc1cc80cb0006003c5928b37165e001c03a8597166218fc31b86b50d1e08c478b8b35012a2caa037c01701960164001802300ca003459282f7000e142c598406580062f8202cc003004601645f0405b83a2363a02cc0171932187c31e861d196a007407780031dba35c45f2850b17bd01460658ed717e100e600b80cb0832103c601850b002e))) (q (ReplayFast.packedGroup 5 0x3f4c005800d0b7a010a005c00b001a0062001c00300290026004805a80030004028404d8012013a003c007010d01260038f60808f00242d24045801205ea021c00700062cb2020c00700022d2201ec001000e322a01dc0070006317201cc007168100de0018c60806b000c62b401d80060072019c00700063162018c00315f900be0018b16805b001c0008c448057001c0018c52805300040038c70804f000c597402580062caa010c0031661006e0018001166d00460038b428017001c001800b005e006c00f80110a0e31642238d70802300842848001000e00bc6228c8500221ba2010c007000200bc2828c71188a02540db86e91916188430e84ab03d6195465a8f430351007e004837a8037104c0058001000e00bc0b9860f0c361ba42848c448017002c0328007038d002e0068013000e000c0068b33168a00fc0058b02802b001c59682191689004e00380148013004c2858008802700340098019800e015400a4013800e004c0018bdb002e00bc00c80111d3d0066009800317bd004e003801300321b645fa4019801a2bd4009c00d002e002400c8509002500660038017006601bc09f80fd1b3e13cc5e0401385ba2bda008c61d196a35c2007c00115f500260008009001a2bea004c007000200240038001000a003c5fd800100fa0c2c75e8c0d0c4218640e889eb0d9e303c0088ccf1e32302404a8bf08023000460684a71795003e0008005006e12e400880131d7a102c1db82db13ca18642c1837509fe003c60785770952052437b809a802700040038bfa801f000403e830b0b86303a004c05518050016000800317c900062eb8073000a002400082cd003e0bf44074005800e0004006800500120adc16686fd00560052002c0070012006c00b8591005e03f40028025178100160038f328003001c00d80090bae00042a680d28003004c0108eab0012175c0008005004e33f2002c0070036007c00485d7011a076c1b44001800e006c00f85d70012000404681db016600e2000c01b001a00ec00980211d56007c2eb8009001e15f404f85d11d56027c00c8001005209bc002402989ea02d2002c029059e0014031816c8053001c018810d07920262000c0191d56060c068803100020b3a013c0c11d510086003801b0012175c2a480d2803f001c00d802d0bae0024007804100260afc161803b003e038c7558019014201fa00fc0070076002416182bf003600b42eb800f0082004c67a826901c6006200dc00909aa002400d82bf002607641138eab0051006e283800909aa004c0ec84ff003600242d985d7096a0da200dc017007600242eb855f19fa07e4013801f1af2) (q (ReplayFast.packedGroup 3 0xda003c0130007142c00187090d1a185c1b88d71002a00440068006802b08ac0014013801a00440058003004e0094041802e8023002c00886390c36326431d8cb50d0a004c00680030e1235c401040118022004e001801f001a000c285805300350046009800d0006011407a80108027007c00140118016004c065803f160208640184003801a005400584b90032004406580028033006400a800b00120744024894c802b142c00680150052010404a803d008e00b200cc00d002a00ac0058043001232640198621012a197c01d804d003900560058015001a12ec021401580160054006804b004600e47b68c98802b) (ReplayFast.packedGroup 1 0x5c008800b000e326430e8005196a000c000400580060012003c003001a003a001c0230a1600440058003000e002464c80351e26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20679 : (runProg 6 (evenMask 217) (s20679,get4 s20679 0) p20679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1206 24),Z6394,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z7285 u10 10) u74 74),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3317⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5405,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1494 u85 85),(R (R Z6753 u10 10) u74 74),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2656,Z7836,Z2656,Z2656⟩,Z3620⟩,⟨⟨Z691,Z5662,Z691,Z691⟩,⟨(R Z1654 u88 88),Z6928,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u120 (R u104 Z2891 104) 120),Z3880⟩,⟨⟨(R u91 Z964 91),Z6007,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2168 u74 74),(R Z7097 u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z3137 121),(R (R Z4556 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5177 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z6518,Z1307,Z1307⟩,⟨(R u121 Z2516 121),(R Z7496 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩,⟨⟨(R Z322 u8 8),Z5462,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1515,(R Z6809 u85 85),Z1515,Z1515⟩,(R u37 Z2703 37),Z3670⟩,⟨⟨Z739,Z5751,Z739,Z739⟩,⟨Z1758,(R Z6969 u85 85),Z1758,Z1758⟩,(R u121 Z2935 121),Z4100⟩,⟨⟨(R Z1040 u88 88),Z6066,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2230 44),(R (R Z7183 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3184,Z4726⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5320 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1384 91),Z6665,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2577,(R Z7602 u85 85),Z2577,Z2577⟩,Z3489⟩,⟨⟨(R u91 Z548 91),Z5521,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1540,Z6855,Z1540,Z1540⟩,(R (R Z2776 u38 38) u56 56),Z3786⟩,⟨⟨(R u16 Z790 16),(R (R Z5786 u36 36) u100 100),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u37 Z1880 37),Z7022,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2973 121),Z4232⟩,⟨⟨Z1103,Z6158,Z1103,Z1103⟩,⟨(R u101 Z2310 101),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3219,Z4949⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5357,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1421 91),Z6720,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2600,Z7759,Z2600,Z2600⟩,Z3551⟩,⟨⟨Z644,Z5578,Z644,Z644⟩,⟨(R u27 Z1572 27),Z6891,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2824,Z3833⟩,⟨⟨Z906,(R (R Z5963 u10 10) u74 74),Z906,Z906⟩,⟨(R u121 Z2093 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4358⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R (R Z6228 u10 10) u74 74),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R Z7254 u10 10) u74 74),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3271,Z5009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5104,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z6410 u85 85),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2438,(R (R Z7289 u10 10) u74 74),Z2438,Z2438⟩,Z3339⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5424 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1501,(R (R Z6759 u10 10) u74 74),Z1501,Z1501⟩,⟨(R (R Z2672 u36 36) u56 56),Z7841,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3637⟩,⟨⟨Z717,(R (R Z5709 u36 36) u100 100),Z717,Z717⟩,⟨Z1659,Z6950,Z1659,Z1659⟩,(R u120 (R u104 Z2899 104) 120),Z3886⟩,⟨⟨(R u91 Z980 91),Z6016,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2196,Z7124,Z2196,Z2196⟩,(R u121 Z3144 121),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5197,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1354 u74 74),Z6554,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2537,Z7552,Z2537,Z2537⟩,Z3385⟩,⟨⟨(R Z352 u103 103),(R Z5474 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1526,(R Z6816 u85 85),Z1526,Z1526⟩,(R u37 Z2712 37),Z3727⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5761 u36 36) u100 100) u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u102 102),Z6988,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2940 121),Z4130⟩,⟨⟨Z1065,Z6094,Z1065,Z1065⟩,⟨(R u44 Z2239 44),(R (R Z7187 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3194,Z4906⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5329,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1389 91),Z6690,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2582,(R Z7628 u85 85),Z2582,Z2582⟩,Z3508⟩,⟨⟨Z565,(R Z5535 u112 112),Z565,Z565⟩,⟨Z1544,Z6874,Z1544,Z1544⟩,(R u120 Z2780 120),Z3810⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5793,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1899 101),Z7026,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2977 121),Z4270⟩,⟨⟨(R u24 Z1107 24),(R (R Z6180 u10 10) u74 74),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z2317 101),(R (R (R Z7225 u10 10) u74 74) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3247,Z4957⟩⟩,⟨⟨⟨Z139,(R Z5366 u112 112),Z139,Z139⟩,⟨(R u91 Z1425 91),Z6730,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2627,Z7782,Z2627,Z2627⟩,Z3570⟩,⟨⟨Z668,(R Z5591 u112 112),Z668,Z668⟩,⟨(R u91 Z1586 91),(R (R Z6903 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2830 u56 56),Z3854⟩,⟨⟨Z922,Z5973,Z922,Z922⟩,⟨(R u121 Z2106 121),(R (R Z7049 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3074,Z4380⟩,⟨⟨(R u24 Z1151 24),(R Z6241 u85 85),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z7260 u10 10) u74 74),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3280,(R (R Z5018 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5141 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6433 u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u16 Z2445 16),(R Z7331 u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3353⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5430,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1505,(R (R Z6763 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u120 Z2678 120),Z7850,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3644⟩,⟨⟨(R Z721 u80 80),(R (R Z5716 u36 36) u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6957,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2926 57),Z4060⟩,⟨⟨(R u24 Z1002 24),Z6028,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z2219 u108 108),Z7139,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3158,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5265,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1358 u74 74),Z6579,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2554,Z7559,Z2554,Z2554⟩,Z3441⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5491 u112 112),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1531,Z6833,Z1531,Z1531⟩,(R u101 Z2734 101),Z3746⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5771 u36 36) u100 100) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1788 u36 36),Z6997,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2944 121),Z4160⟩,⟨⟨Z1095,Z6114,Z1095,Z1095⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z7209 u10 10) u74 74),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3201,Z4926⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5337,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1393 91),Z6702,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2586,Z7701,Z2586,Z2586⟩,Z3519⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z5544 u36 36) u100 100) u112 112),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1548,Z6879,Z1548,Z1548⟩,Z2786,Z3817⟩,⟨⟨(R u1 Z836 1),(R Z5851 u112 112),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7031,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2981 121),Z4314⟩,⟨⟨(R u24 Z1111 24),(R (R Z6197 u10 10) u74 74),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2341,(R (R Z7244 u10 10) u74 74),Z2341,Z2341⟩,Z3259,Z4966⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5372,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),Z6738,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2641,Z7786,Z2641,Z2641⟩,Z3579⟩,⟨⟨(R u16 Z673 16),Z5606,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1597 91),(R (R Z6911 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2837 120),Z3864⟩,⟨⟨Z930,(R Z5978 u85 85),Z930,Z930⟩,⟨(R u44 Z2128 44),Z7067,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R Z3102 u108 108),Z4412⟩,⟨⟨Z1194,Z6285,Z1194,Z1194⟩,⟨Z2401,(R (R Z7264 u10 10) u74 74),Z2401,Z2401⟩,Z3291,(R Z5022 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5150 u36 36) u100 100) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6444 u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7390,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3372⟩,⟨⟨(R u72 Z287 72),Z5443,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1511,Z6795,Z1511,Z1511⟩,Z2688,Z3651⟩,⟨⟨(R u16 Z728 16),Z5741,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1712,(R Z6962 u85 85),Z1712,Z1712⟩,(R u121 Z2931 121),(R (R Z4084 u36 36) u100 100)⟩,⟨⟨Z1031,(R Z6050 u85 85),Z1031,Z1031⟩,⟨(R u44 Z2224 44),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3178,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5295 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1380 91),Z6590,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2563,(R Z7592 u85 85),Z2563,Z2563⟩,Z3470⟩,⟨⟨(R Z455 u74 74),Z5510,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1536,Z6845,Z1536,Z1536⟩,Z2753,Z3756⟩,⟨⟨(R u16 Z783 16),(R (R Z5776 u36 36) u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7004,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z2948 57),Z4204⟩,⟨⟨(R u24 Z1099 24),Z6128,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z2285 37),(R (R Z7214 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3205,Z4941⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5341,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1399 27),Z6712,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2590,Z7755,Z2590,Z2590⟩,Z3545⟩,⟨⟨Z639,(R (R Z5549 u36 36) u100 100),Z639,Z639⟩,⟨(R u27 Z1559 27),Z6883,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u120 Z2794 120),Z3823⟩,⟨⟨Z883,Z5954,Z883,Z883⟩,⟨(R u37 Z1972 37),(R (R Z7037 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨Z1139,(R (R Z6222 u10 10) u74 74),Z1139,Z1139⟩,⟨(R Z2353 u38 38),(R (R Z7248 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3265,Z4977⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5379 u36 36) u100 100),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1467,Z6747,Z1467,Z1467⟩,⟨Z2646,Z7791,Z2646,Z2646⟩,Z3599⟩,⟨⟨Z680,Z5641,Z680,Z680⟩,⟨(R u24 Z1621 24),(R (R Z6915 u10 10) u74 74),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2845,Z3874⟩,⟨⟨Z934,Z5994,Z934,Z934⟩,⟨Z2160,Z7091,Z2160,Z2160⟩,(R u57 Z3112 57),(R Z4526 u112 112)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z6366,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2421,(R (R Z7281 u10 10) u74 74),Z2421,Z2421⟩,Z3303,(R Z5039 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5066 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1212 24),Z6398,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7286 u10 10) u74 74),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3321⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z5407,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1495 u85 85),(R (R Z6754 u10 10) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2662,Z7837,Z2662,Z2662⟩,Z3632⟩,⟨⟨Z705,(R (R Z5671 u36 36) u100 100),Z705,Z705⟩,⟨(R (R Z1656 u80 80) u88 88),Z6929,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u120 (R u104 Z2893 104) 120),Z3881⟩,⟨⟨(R u91 Z967 91),Z6009,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z7098 u85 85),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z3138 121),(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5190,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1329,Z6525,Z1329,Z1329⟩,⟨(R u121 Z2519 121),(R Z7498 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3380⟩,⟨⟨(R Z323 u8 8),(R (R Z5470 u36 36) u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1516,(R Z6813 u85 85),Z1516,Z1516⟩,(R u37 Z2706 37),Z3697⟩,⟨⟨Z765,Z5752,Z765,Z765⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6970 u85 85),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u121 Z2936 121),Z4112⟩,⟨⟨(R Z1041 u88 88),Z6082,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2233 44),(R (R Z7184 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3187,Z4728⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5321,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1385 91),Z6666,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2579,(R Z7620 u85 85),Z2579,Z2579⟩,Z3491⟩,⟨⟨(R u91 Z554 91),Z5529,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,Z6870,Z1541,Z1541⟩,(R (R Z2777 u38 38) u56 56),Z3787⟩,⟨⟨(R u16 Z793 16),(R (R Z5787 u36 36) u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 Z1885 37),Z7023,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2974 121),Z4254⟩,⟨⟨Z1104,Z6162,Z1104,Z1104⟩,⟨(R u101 Z2311 101),(R (R (R Z7222 u10 10) u74 74) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3233,Z4952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5361,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1422 91),Z6726,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2618,Z7760,Z2618,Z2618⟩,Z3563⟩,⟨⟨Z647,Z5579,Z647,Z647⟩,⟨(R u91 Z1580 91),Z6892,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2827 u56 56),Z3837⟩,⟨⟨Z913,(R (R Z5964 u10 10) u74 74),Z913,Z913⟩,⟨(R u121 Z2096 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4360⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R Z6229 u10 10) u74 74),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z7255 u10 10) u74 74),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3274,(R (R Z5012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5116,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z6414 u85 85),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u16 Z2439 16),(R (R Z7290 u10 10) u74 74),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3341⟩,⟨⟨Z247,Z5425,Z247,Z247⟩,⟨Z1502,(R (R Z6760 u10 10) u74 74),Z1502,Z1502⟩,⟨(R (R Z2673 u36 36) u56 56),Z7842,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3639⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R (R Z5710 u36 36) u100 100) u112 112),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6953,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u120 (R u104 Z2902 104) 120),Z3891⟩,⟨⟨Z985,Z6018,Z985,Z985⟩,⟨Z2207,Z7133,Z2207,Z2207⟩,(R u121 Z3149 121),(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,Z6562,Z1355,Z1355⟩,⟨Z2541,Z7554,Z2541,Z2541⟩,Z3386⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z5478,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1528,(R Z6817 u85 85),Z1528,Z1528⟩,(R u37 Z2716 37),Z3729⟩,⟨⟨(R Z772 u80 80),(R (R Z5763 u36 36) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z6992,Z1765,Z1765⟩,(R u121 Z2941 121),Z4140⟩,⟨⟨Z1066,Z6098,Z1066,Z1066⟩,⟨(R u44 Z2242 44),(R (R Z7204 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3196,Z4910⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5330 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1390 91),Z6694,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2583,(R Z7629 u85 85),Z2583,Z2583⟩,Z3512⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5537,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1545,Z6876,Z1545,Z1545⟩,(R u120 Z2781 120),Z3811⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5799 u112 112),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1901 101),Z7027,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2978 121),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u24 Z1108 24),(R (R (R Z6181 u10 10) u74 74) u85 85),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z2320 101),(R (R (R Z7226 u10 10) u74 74) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3251,Z4958⟩⟩,⟨⟨⟨Z141,Z5367,Z141,Z141⟩,⟨(R u91 Z1426 91),(R (R Z6731 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2630,Z7783,Z2630,Z2630⟩,Z3572⟩,⟨⟨Z669,Z5596,Z669,Z669⟩,⟨(R u91 Z1590 91),(R (R (R Z6904 u10 10) u74 74) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 Z2833 120),Z3858⟩,⟨⟨Z924,Z5974,Z924,Z924⟩,⟨Z2117,(R (R Z7050 u10 10) u74 74),Z2117,Z2117⟩,(R Z3099 u108 108),(R (R Z4382 u36 36) u100 100)⟩,⟨⟨(R u24 Z1152 24),Z6249,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2388,(R (R Z7261 u10 10) u74 74),Z2388,Z2388⟩,Z3283,(R (R Z5019 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5145,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6434 u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2447 44),Z7349,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3355⟩,⟨⟨(R Z272 u38 38),Z5431,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1506,Z6775,Z1506,Z1506⟩,(R u120 Z2680 120),Z3645⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z5735 u112 112),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6958,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2927 57),Z4072⟩,⟨⟨Z1005,Z6030,Z1005,Z1005⟩,⟨(R Z2220 u108 108),Z7162,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3167,Z4612⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5269 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1377 27),Z6582,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2557,Z7566,Z2557,Z2557⟩,Z3443⟩,⟨⟨(R u1 Z424 1),Z5494,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1532,Z6835,Z1532,Z1532⟩,(R u101 Z2738 101),Z3749⟩,⟨⟨(R u16 Z778 16),(R (R (R Z5772 u36 36) u100 100) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1811,Z6998,Z1811,Z1811⟩,(R u121 Z2945 121),(R Z4164 u112 112)⟩,⟨⟨(R u24 Z1096 24),(R Z6118 u85 85),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7211 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3202,(R (R Z4927 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5338,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z1395 27),Z6704,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2587,Z7735,Z2587,Z2587⟩,Z3521⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5545 u36 36) u100 100),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1551,Z6880,Z1551,Z1551⟩,Z2788,Z3818⟩,⟨⟨(R u1 Z842 1),(R Z5852 u112 112),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1969 37),Z7033,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2982 121),Z4316⟩,⟨⟨Z1114,(R (R Z6218 u10 10) u74 74),Z1114,Z1114⟩,⟨Z2345,(R (R Z7245 u10 10) u74 74),Z2345,Z2345⟩,Z3260,Z4968⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z5375 u36 36) u100 100) u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),Z6743,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2642,Z7787,Z2642,Z2642⟩,Z3589⟩,⟨⟨(R u16 Z674 16),Z5607,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1598 91),(R (R Z6912 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2839 120),Z3866⟩,⟨⟨Z931,Z5985,Z931,Z931⟩,⟨(R u44 Z2129 44),(R Z7082 u85 85),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z3103 u108 108),Z4418⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z6349 u85 85),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2403,(R (R Z7278 u10 10) u74 74),Z2403,Z2403⟩,(R u120 Z3292 120),Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5156 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6445 u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2490 57),Z7397,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩,⟨⟨(R Z298 u102 102),Z5452,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1512,Z6804,Z1512,Z1512⟩,(R u120 Z2691 120),Z3661⟩,⟨⟨(R u16 Z729 16),Z5745,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6966 u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2932 121),Z4088⟩,⟨⟨(R Z1036 u88 88),(R Z6052 u85 85),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z7178 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3180,(R Z4670 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5313,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1381 91),Z6594,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2570,(R Z7593 u85 85),Z2570,Z2570⟩,Z3471⟩,⟨⟨Z512,(R (R Z5511 u36 36) u100 100),Z512,Z512⟩,⟨Z1537,Z6846,Z1537,Z1537⟩,Z2758,Z3757⟩,⟨⟨(R u16 Z784 16),(R (R Z5778 u36 36) u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1815 u100 100),Z7005,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2950 57),Z4210⟩,⟨⟨Z1100,Z6130,Z1100,Z1100⟩,⟨(R u37 Z2291 37),(R (R (R Z7216 u10 10) u74 74) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3206,(R (R Z4942 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5346,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1401 27),(R (R Z6714 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2592,Z7756,Z2592,Z2592⟩,Z3546⟩,⟨⟨Z640,(R (R Z5550 u36 36) u100 100),Z640,Z640⟩,⟨(R u27 Z1560 27),(R (R Z6884 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2797,Z3824⟩,⟨⟨Z894,Z5958,Z894,Z894⟩,⟨(R u37 Z1973 37),(R (R Z7039 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨Z1140,(R (R Z6224 u10 10) u74 74),Z1140,Z1140⟩,⟨(R Z2355 u38 38),(R (R Z7251 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3267,(R (R Z4981 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5381 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1469,(R (R Z6748 u10 10) u74 74),Z1469,Z1469⟩,⟨Z2647,Z7833,Z2647,Z2647⟩,Z3602⟩,⟨⟨(R u16 Z685 16),(R Z5656 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u16 Z1622 16),(R (R Z6916 u10 10) u74 74),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2847,Z3875⟩,⟨⟨Z935,Z5996,Z935,Z935⟩,⟨(R (R Z2165 u74 74) u108 108),Z7092,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z3118 57),Z4542⟩,⟨⟨(R Z1199 u88 88),Z6377,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2424,(R (R Z7282 u10 10) u74 74),Z2424,Z2424⟩,(R u120 Z3305 120),Z5059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5077,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z6405 u85 85),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2434 u103 103),(R (R Z7287 u10 10) u74 74),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3322⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5420,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1499 u85 85),(R (R Z6755 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2668 u36 36) u56 56),Z7839,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3633⟩,⟨⟨Z706,(R Z5691 u112 112),Z706,Z706⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6946 u85 85),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u120 Z2896 120),Z3882⟩,⟨⟨(R u91 Z971 91),Z6012,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2170,(R Z7103 u85 85),Z2170,Z2170⟩,(R u121 Z3142 121),(R (R (R Z4562 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5191,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1330 u10 10),Z6526,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u121 Z2525 121),Z7525,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3382⟩,⟨⟨(R Z324 u8 8),(R (R Z5472 u36 36) u100 100),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1518,(R Z6814 u85 85),Z1518,Z1518⟩,(R u37 Z2708 37),Z3719⟩,⟨⟨Z768,(R (R (R Z5754 u36 36) u100 100) u112 112),Z768,Z768⟩,⟨(R (R Z1760 u100 100) u102 102),Z6982,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u121 Z2938 121),Z4122⟩,⟨⟨Z1044,Z6086,Z1044,Z1044⟩,⟨(R u44 Z2235 44),(R (R Z7185 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3192,Z4732⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5324,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1387 91),Z6670,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2580,(R Z7622 u85 85),Z2580,Z2580⟩,Z3495⟩,⟨⟨(R u91 Z557 91),Z5530,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1542,Z6871,Z1542,Z1542⟩,(R Z2778 u38 38),Z3789⟩,⟨⟨(R u16 Z796 16),(R (R Z5788 u36 36) u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7024,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2975 121),Z4256⟩,⟨⟨Z1105,Z6166,Z1105,Z1105⟩,⟨(R u101 Z2313 101),(R (R (R Z7223 u10 10) u74 74) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3234,Z4955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5362,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1423 91),Z6727,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2623,Z7761,Z2623,Z2623⟩,Z3564⟩,⟨⟨Z665,Z5584,Z665,Z665⟩,⟨(R u91 Z1584 91),Z6897,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2828 u56 56),Z3839⟩,⟨⟨Z920,Z5965,Z920,Z920⟩,⟨(R u121 Z2100 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052,Z4372⟩,⟨⟨(R Z1147 u88 88),(R (R Z6231 u10 10) u74 74),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2379 u102 102) u112 112),(R (R Z7256 u10 10) u74 74),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3276,(R (R Z5013 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5127,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z6425 u85 85),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u44 Z2441 44),(R (R Z7291 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3351⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5426,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1503,(R (R Z6761 u10 10) u74 74),Z1503,Z1503⟩,⟨(R u120 Z2674 120),Z7843,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3641⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z5714 u36 36) u100 100),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6954,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u120 (R Z2907 u88 88) 120),Z4052⟩,⟨⟨Z989,Z6022,Z989,Z989⟩,⟨Z2214,Z7134,Z2214,Z2214⟩,(R u121 Z3150 121),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5258 u36 36) u100 100),Z35,Z35⟩,⟨(R Z1356 u74 74),Z6566,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2547,Z7555,Z2547,Z2547⟩,Z3388⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5481 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1529,Z6829,Z1529,Z1529⟩,(R u101 Z2729 101),Z3742⟩,⟨⟨(R Z773 u80 80),(R (R Z5765 u36 36) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1786 u36 36),Z6995,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2942 121),Z4148⟩,⟨⟨Z1067,(R (R Z6101 u10 10) u74 74),Z1067,Z1067⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7205 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3198,(R (R Z4911 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1391 91),Z6698,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2584,(R Z7632 u85 85),Z2584,Z2584⟩,Z3515⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5540,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1546,Z6877,Z1546,Z1546⟩,(R u120 Z2783 120),Z3813⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5820 u112 112),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 Z1902 101),Z7028,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2979 121),(R Z4288 u112 112)⟩,⟨⟨(R u24 Z1109 24),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z2322 101),(R (R Z7238 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3253,(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5370,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1427 91),Z6734,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2632,Z7784,Z2632,Z2632⟩,Z3575⟩,⟨⟨Z670,(R Z5601 u112 112),Z670,Z670⟩,⟨(R u91 Z1591 91),(R (R Z6907 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u120 Z2834 120),Z3859⟩,⟨⟨Z925,Z5976,Z925,Z925⟩,⟨(R u44 Z2118 44),(R (R Z7051 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3100,(R Z4394 u112 112)⟩,⟨⟨(R u24 Z1158 24),Z6250,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2389,(R (R Z7262 u10 10) u74 74),Z2389,Z2389⟩,(R Z3288 u56 56),(R (R Z5020 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6438 u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z7369,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3357⟩,⟨⟨(R u72 Z284 72),Z5432,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1507,Z6777,Z1507,Z1507⟩,(R u120 Z2684 120),Z3647⟩,⟨⟨Z724,(R Z5736 u112 112),Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6960 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2929 57),Z4078⟩,⟨⟨(R u24 Z1008 24),Z6038,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2221 u108 108),Z7167,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3172,(R Z4662 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5270 u36 36) u100 100) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1378 91),Z6586,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2558,(R Z7585 u85 85),Z2558,Z2558⟩,Z3446⟩,⟨⟨(R u65 Z443 65),Z5496,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1534,Z6837,Z1534,Z1534⟩,(R u101 Z2740 101),Z3750⟩,⟨⟨(R u16 Z780 16),(R (R (R Z5773 u36 36) u100 100) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6999,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2946,Z4168⟩,⟨⟨(R u24 Z1097 24),(R Z6120 u85 85),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2276,(R (R Z7212 u10 10) u74 74),Z2276,Z2276⟩,Z3203,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5339,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1396 27),Z6706,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2588,Z7736,Z2588,Z2588⟩,Z3524⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5546 u36 36) u100 100),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1552,Z6881,Z1552,Z1552⟩,(R u120 Z2790 120),Z3820⟩,⟨⟨(R u65 Z866 65),Z5872,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1970 37),Z7035,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3003 27) 57),Z4326⟩,⟨⟨Z1115,(R (R Z6220 u10 10) u74 74),Z1115,Z1115⟩,⟨(R Z2350 u38 38),(R (R Z7246 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3262,(R (R Z4969 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z5376 u36 36) u100 100),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1447,Z6744,Z1447,Z1447⟩,⟨Z2644,Z7788,Z2644,Z2644⟩,Z3591⟩,⟨⟨(R u16 Z675 16),(R (R Z5616 u36 36) u100 100),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1606,(R (R Z6913 u10 10) u74 74),Z1606,Z1606⟩,(R u120 Z2841 120),Z3868⟩,⟨⟨Z932,Z5986,Z932,Z932⟩,⟨Z2134,Z7084,Z2134,Z2134⟩,(R u57 Z3106 57),Z4420⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z6350 u85 85),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2404,(R (R Z7279 u10 10) u74 74),Z2404,Z2404⟩,Z3294,(R Z5029 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5175 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6446 u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2493 57),(R Z7491 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3375⟩,⟨⟨Z300,(R (R Z5454 u36 36) u100 100),Z300,Z300⟩,⟨Z1513,Z6805,Z1513,Z1513⟩,(R Z2697 u100 100),Z3663⟩,⟨⟨(R u16 Z732 16),Z5746,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6967 u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2933 121),(R Z4094 u112 112)⟩,⟨⟨(R Z1037 u88 88),Z6058,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2227 44),(R (R Z7179 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3181,(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1382 91),Z6598,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2573,(R Z7595 u85 85),Z2573,Z2573⟩,Z3472⟩,⟨⟨(R u27 Z531 27),Z5518,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1538,Z6852,Z1538,Z1538⟩,Z2771,Z3780⟩,⟨⟨(R u16 Z787 16),(R (R Z5780 u36 36) u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1878 37),Z7006,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 Z2951 57),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨Z1101,Z6134,Z1101,Z1101⟩,⟨(R u101 Z2304 101),(R (R (R Z7217 u10 10) u74 74) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3209,Z4944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5350,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1403 27),Z6717,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2593,Z7757,Z2593,Z2593⟩,Z3547⟩,⟨⟨Z642,(R Z5552 u112 112),Z642,Z642⟩,⟨(R u27 Z1566 27),Z6887,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2804 u102 102),Z3825⟩,⟨⟨Z898,(R (R Z5961 u10 10) u74 74),Z898,Z898⟩,⟨(R u37 Z1974 37),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4342 u112 112)⟩,⟨⟨Z1141,(R (R Z6225 u10 10) u74 74),Z1141,Z1141⟩,⟨Z2362,(R (R Z7252 u10 10) u74 74),Z2362,Z2362⟩,Z3268,(R (R Z5002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5397 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1473,(R (R Z6750 u10 10) u74 74),Z1473,Z1473⟩,⟨Z2649,Z7834,Z2649,Z2649⟩,Z3603⟩,⟨⟨(R u16 Z686 16),Z5660,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z6922,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,(R Z2858 u103 103),Z3877⟩,⟨⟨(R u27 Z941 27),Z6005,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7094,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z3132 121),Z4548⟩,⟨⟨(R u24 Z1202 24),Z6390,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2427,(R (R Z7283 u10 10) u74 74),Z2427,Z2427⟩,(R u120 Z3308 120),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5092 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z6406 u85 85),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u44 Z2436 44),(R (R Z7288 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3326⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z5421 u36 36) u100 100),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1500,(R (R Z6758 u10 10) u74 74),Z1500,Z1500⟩,⟨(R (R Z2670 u36 36) u56 56),Z7840,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3635⟩,⟨⟨Z707,Z5696,Z707,Z707⟩,⟨(R (R Z1658 u80 80) u88 88),Z6949,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u120 (R u104 Z2897 104) 120),Z3883⟩,⟨⟨(R u91 Z977 91),Z6014,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2175 44),Z7118,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3143 121),(R (R (R Z4564 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5192,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1344,Z6534,Z1344,Z1344⟩,⟨(R u121 Z2529 121),Z7528,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3384⟩,⟨⟨(R u72 Z331 72),Z5473,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1521,(R Z6815 u85 85),Z1521,Z1521⟩,(R u37 Z2710 37),Z3726⟩,⟨⟨Z770,(R (R Z5760 u36 36) u100 100),Z770,Z770⟩,⟨(R (R Z1761 u100 100) u102 102),Z6983,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z2939 121),Z4128⟩,⟨⟨Z1063,Z6090,Z1063,Z1063⟩,⟨(R u44 Z2236 44),(R (R Z7186 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3193,Z4904⟩⟩,⟨⟨⟨Z88,Z5327,Z88,Z88⟩,⟨(R u91 Z1388 91),Z6682,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2581,(R Z7625 u85 85),Z2581,Z2581⟩,Z3496⟩,⟨⟨(R u91 Z558 91),(R (R Z5532 u36 36) u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1543,Z6873,Z1543,Z1543⟩,(R (R Z2779 u38 38) u56 56),Z3799⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5789 u112 112),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1898 101),Z7025,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2976 121),Z4258⟩,⟨⟨(R u24 Z1106 24),(R (R Z6178 u10 10) u74 74),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z2316 101),(R (R (R Z7224 u10 10) u74 74) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3240,(R (R Z4956 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5363 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1424 91),Z6729,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2626,Z7768,Z2626,Z2626⟩,Z3568⟩,⟨⟨Z666,Z5587,Z666,Z666⟩,⟨(R u91 Z1585 91),(R (R Z6901 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2829 u56 56),Z3841⟩,⟨⟨Z921,Z5966,Z921,Z921⟩,⟨(R u121 Z2102 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u44 Z3069 44),Z4378⟩,⟨⟨Z1148,Z6237,Z1148,Z1148⟩,⟨(R Z2380 u102 102),(R (R Z7259 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3277,(R (R (R Z5014 u36 36) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5138 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1254,(R Z6426 u85 85),Z1254,Z1254⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z7292 u10 10) u74 74),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3352⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5428,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1504,(R (R Z6762 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2677,Z7848,Z2677,Z2677⟩,Z3642⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5715 u36 36) u100 100),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6956,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2915 57),Z4054⟩,⟨⟨(R u24 Z1001 24),Z6026,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2217 u108 108),Z7135,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3155,Z4592⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5261 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1357 u74 74),Z6577,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2553,Z7558,Z2553,Z2553⟩,Z3390⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5485,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1530,Z6830,Z1530,Z1530⟩,(R u101 Z2732 101),Z3743⟩,⟨⟨(R Z774 u80 80),(R (R Z5767 u36 36) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1787 u36 36),Z6996,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2943 121),Z4156⟩,⟨⟨Z1068,(R (R Z6102 u10 10) u74 74),Z1068,Z1068⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7206 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3200,(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5335,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1392 91),Z6700,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2585,Z7693,Z2585,Z2585⟩,Z3517⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z5541,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1547,Z6878,Z1547,Z1547⟩,Z2784,Z3816⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5850 u112 112),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1903 101),Z7029,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2980 121),Z4304⟩,⟨⟨(R u24 Z1110 24),(R (R Z6189 u10 10) u74 74),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2329,(R (R Z7239 u10 10) u74 74),Z2329,Z2329⟩,Z3258,Z4963⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5371,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1428 91),(R Z6735 u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2639,Z7785,Z2639,Z2639⟩,Z3577⟩,⟨⟨Z671,Z5605,Z671,Z671⟩,⟨(R u91 Z1592 91),(R (R Z6908 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2836 120),Z3861⟩,⟨⟨Z927,(R Z5977 u85 85),Z927,Z927⟩,⟨Z2122,(R (R Z7052 u10 10) u74 74),Z2122,Z2122⟩,(R Z3101 u108 108),(R Z4396 u112 112)⟩,⟨⟨Z1164,Z6258,Z1164,Z1164⟩,⟨Z2392,(R (R Z7263 u10 10) u74 74),Z2392,Z2392⟩,(R Z3289 u56 56),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6442 u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u16 Z2451 16),Z7385,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3359⟩,⟨⟨(R u72 Z285 72),Z5441,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1509,Z6778,Z1509,Z1509⟩,(R u120 Z2686 120),Z3649⟩,⟨⟨(R u16 Z726 16),(R Z5737 u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6961 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2930 121),(R (R Z4082 u36 36) u100 100)⟩,⟨⟨Z1013,Z6046,Z1013,Z1013⟩,⟨Z2222,Z7168,Z2222,Z2222⟩,Z3173,(R Z4664 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5276 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1379 91),Z6588,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2560,(R Z7591 u85 85),Z2560,Z2560⟩,Z3469⟩,⟨⟨(R u65 Z450 65),Z5509,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1535,Z6844,Z1535,Z1535⟩,(R Z2748 u85 85),Z3754⟩,⟨⟨(R u16 Z781 16),(R (R Z5774 u36 36) u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7000,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2947 57),Z4198⟩,⟨⟨(R u24 Z1098 24),Z6126,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z2278 37),(R (R Z7213 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3204,Z4937⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5340,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1398 27),Z6710,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2589,Z7737,Z2589,Z2589⟩,Z3525⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z5548 u36 36) u100 100),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1554 27),Z6882,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u120 Z2792 120),Z3821⟩,⟨⟨(R Z878 u85 85),Z5910,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1971 37),Z7036,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4328⟩,⟨⟨Z1138,(R (R Z6221 u10 10) u74 74),Z1138,Z1138⟩,⟨(R Z2351 u38 38),(R (R Z7247 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3264,Z4970⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5377 u36 36) u100 100),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1455,Z6746,Z1455,Z1455⟩,⟨Z2645,Z7789,Z2645,Z2645⟩,Z3596⟩,⟨⟨Z679,(R Z5636 u112 112),Z679,Z679⟩,⟨(R u24 (R u16 Z1620 16) 24),(R (R Z6914 u10 10) u74 74),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2843,Z3873⟩,⟨⟨Z933,Z5990,Z933,Z933⟩,⟨Z2148,Z7085,Z2148,Z2148⟩,(R u57 Z3110 57),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z6362,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2420,(R (R Z7280 u10 10) u74 74),Z2420,Z2420⟩,(R u120 Z3299 120),Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5176 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6509,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2499 57),(R Z7495 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3376⟩,⟨⟨(R Z321 u8 8),Z5461,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1514,(R Z6808 u85 85),Z1514,Z1514⟩,Z2700,Z3665⟩,⟨⟨(R u16 Z733 16),Z5750,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1737 u38 38),(R Z6968 u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2934 121),(R Z4096 u112 112)⟩,⟨⟨(R Z1038 u88 88),Z6062,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2229 44),(R (R Z7182 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3182,Z4724⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5317 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1383 91),Z6658,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2574,(R Z7600 u85 85),Z2574,Z2574⟩,Z3473⟩,⟨⟨(R u91 Z544 91),Z5519,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1539,Z6853,Z1539,Z1539⟩,(R (R Z2774 u38 38) u56 56),Z3784⟩,⟨⟨(R u16 Z789 16),(R (R Z5782 u36 36) u100 100),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 Z1879 37),Z7008,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2953 57),(R Z4226 u112 112)⟩,⟨⟨Z1102,Z6154,Z1102,Z1102⟩,⟨(R u101 Z2307 101),(R (R (R Z7218 u10 10) u74 74) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3211,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5352,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1404 27),(R Z6718 u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2594,Z7758,Z2594,Z2594⟩,Z3550⟩,⟨⟨Z643,(R Z5569 u112 112),Z643,Z643⟩,⟨(R u27 Z1570 27),(R Z6888 u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2806,Z3830⟩,⟨⟨Z904,(R (R Z5962 u10 10) u74 74),Z904,Z904⟩,⟨Z2086,(R (R Z7042 u10 10) u74 74),Z2086,Z2086⟩,(R u121 (R u91 Z3038 91) 121),(R Z4344 u112 112)⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R (R Z6226 u10 10) u74 74),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2374,(R (R Z7253 u10 10) u74 74),Z2374,Z2374⟩,Z3270,(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5402 u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1483,(R (R (R Z6751 u10 10) u74 74) u85 85),Z1483,Z1483⟩,⟨Z2651,Z7835,Z2651,Z2651⟩,Z3613⟩,⟨⟨(R u16 Z687 16),Z5661,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6927,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u120 (R u104 Z2888 104) 120),Z3879⟩,⟨⟨(R u27 Z945 27),Z6006,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z7096 u85 85),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z3136 121),Z4550⟩,⟨⟨(R u24 Z1203 24),Z6393,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7284 u10 10) u74 74),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,(R Z3313 u112 112),(R (R Z5063 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20679 ok20679)
