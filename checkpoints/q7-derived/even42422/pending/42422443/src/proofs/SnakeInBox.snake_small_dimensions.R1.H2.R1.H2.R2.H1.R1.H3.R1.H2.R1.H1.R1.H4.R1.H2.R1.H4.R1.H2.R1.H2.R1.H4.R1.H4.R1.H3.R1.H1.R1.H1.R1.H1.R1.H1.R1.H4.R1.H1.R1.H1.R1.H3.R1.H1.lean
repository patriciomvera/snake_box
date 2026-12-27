import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s25365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 1026919682631073924) (lf 123159664394326) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1679499) (lf 8560280123490093989908) (lf 1679499) (lf 1679499)) (lf 132507057823949)) (node (node (lf 900812294652502150) (lf 1008892087766876188) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449468943) (lf 8265006130714777223212) (lf 7449468943) (lf 7449468943)) (lf 6376087579) (lf 8389566517)) (node (node (lf 18143619768341) (lf 131954281373760) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 87970057289736) (lf 12416622745) (lf 12416622745)) (lf 6510338141) (lf 16980549869)) (node (node (lf 105014166282383) (lf 126454307012636) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705568800) (lf 140748226822176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 128108608643271) (lf 3522841))) (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 16913399932) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698586323) (lf 140748226822176) (lf 14698586323) (lf 14698586323)) (lf 69826438291503)) (node (node (lf 14161191059) (lf 1116979578335592478) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 131954818678848) (lf 35737416622125) (lf 35737416622125)) (lf 68725718605853) (lf 13872528070710125199416)) (node (node (lf 828746454143238280) (lf 1008922877850550356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953542829) (lf 130851011411976) (lf 12953542829) (lf 12953542829)) (lf 1153045214564941984) (lf 140203773386943)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 140750642741316) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66527500738601) (lf 3522871))) (node (node (node (lf 1220741) (lf 15033172035) (lf 1220741) (lf 1220741)) (node (lf 11879653513) (lf 8265096193911231774748) (lf 11879653513) (lf 11879653513)) (node (lf 117112149942421) (lf 120959567364166) (lf 117112149942421) (lf 117112149942421)) (lf 132507192107241)) (node (node (lf 99516071190675) (lf 837764098019508268) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880040) (lf 1135030264822464608) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 139103053717661) (lf 8523833403)) (node (node (lf 51129237069845) (lf 1135032463510175844) (lf 51129237069845) (lf 51129237069845)) (node (lf 864793395117523100) (lf 130851414065166) (lf 864793395117523100) (lf 864793395117523100)) (lf 59930430971973) (lf 70926620958785)) (node (node (lf 123705863954585) (lf 13423198254) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 129757136912476) (lf 125908377247941) (lf 125908377247941)) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 10134610055) (lf 774702708119928856) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 8265006128515753967656) (lf 1417261) (lf 1417261)) (node (lf 1540282755446259734) (lf 9445732885811436437596) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 958563)) (node (node (lf 1237015) (lf 1116988374428614702) (lf 1237015) (lf 1237015)) (node (lf 1564823) (lf 1080990369439334496) (lf 1564823) (lf 1564823)) (lf 432397797070389278) (lf 68727329366109)) (node (node (lf 18144022454287) (lf 94568200896536) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 107762474844186) (lf 12953575611) (lf 12953575611)) (lf 16443580645) (lf 141303956250817)) (node (node (lf 11611218083) (lf 125357211287616) (lf 11611218083) (lf 11611218083)) (node (lf 1035945575395639430) (lf 7305703364793423233038) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235) (lf 3539303)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 7305703371390492999706) (lf 1794187) (lf 1794187)) (lf 132507057627309)) (node (node (lf 1171471) (lf 131954482839580) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 8412724198492798189612) (lf 131404458762415) (lf 131404458762415)) (lf 14967087323) (lf 16980582645)) (node (node (lf 10330428900450345598996) (lf 1135012668542779456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711688377) (lf 1114120) (lf 16711688377) (lf 16711688377)) (lf 70925010329633) (lf 2089087)) (node (node (lf 122606218076311) (lf 139648446742556) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115691323553) (lf 120958090969136) (lf 106115691323553) (lf 106115691323553)) (lf 131407143526599) (lf 3490079))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 139654889193596) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 8191237171017337569328) (lf 14698569875) (lf 14698569875)) (lf 69276682469422)) (node (node (lf 945840594210685075) (lf 1144001176099864606) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 35187660800044) (lf 1080987068756918336) (lf 35187660800044) (lf 35187660800044)) (lf 68725718556701) (lf 141303956185273)) (node (node (lf 405340461017030674) (lf 1117010368419266646) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 16980074677) (lf 8781713103371979554824) (lf 16980074677) (lf 16980074677)) (lf 7181475939) (lf 1153061708313116862)) (node (node (lf 53330676293663) (lf 98967589650476) (lf 53330676293663) (lf 53330676293663)) (node (lf 1614019) (lf 127556637229126) (lf 1614019) (lf 1614019)) (lf 128108608659625) (lf 3506491))) (node (node (node (lf 1006706695) (lf 15436636262) (lf 1006706695) (lf 1006706695)) (node (lf 15637749897) (lf 9150593952646429409308) (lf 15637749897) (lf 15637749897)) (node (lf 134704470204565) (lf 130855172161606) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074417)) (node (node (lf 99516339658901) (lf 1008900883859898412) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387172460663054356) (lf 1117018065336205412) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 9298167940976811278492) (lf 16980598971)) (node (node (lf 10805813403) (lf 136355549110392) (lf 10805813403) (lf 10805813403)) (node (lf 1135009372759752860) (lf 96766955749396) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 13134604257418583777378) (lf 141304359002337)) (node (node (lf 123708011454617) (lf 16107552814) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 129757271130206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150634525732254580904) (lf 3391835))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 1035937876733116456) (lf 15906250925) (lf 15906250925)) (lf 122609976533143) (lf 2007267)) (node (node (lf 3172975101862547177478) (lf 109964250480692) (lf 3172975101862547177478) (lf 3172975101862547177478)) (node (lf 4362543157) (lf 9298276029010826690656) (lf 4362543157) (lf 4362543157)) (lf 140202833862871) (lf 14020088513050675347548)) (node (node (lf 34636831121423) (lf 123155503644696) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325103) (lf 122056126218266) (lf 12819325103) (lf 12819325103)) (lf 15906676933) (lf 9482770506747171700928)) (node (node (lf 12148121769) (lf 138551351017536) (lf 12148121769) (lf 12148121769)) (node (lf 128106595131529) (lf 9445624756539425865742) (lf 128106595131529) (lf 128106595131529)) (lf 16846282987) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 139653010145376) (lf 15503532199) (lf 15503532199)) (node (lf 15906480325) (lf 122056126218266) (lf 15906480325) (lf 15906480325)) (lf 9298240007368016167116)) (node (node (lf 86871016292486) (lf 1135014318951071772) (lf 86871016292486) (lf 86871016292486)) (node (lf 855780697969049742) (lf 9298167914032467279916) (lf 855780697969049742) (lf 855780697969049742)) (lf 14967070931) (lf 16980549861)) (node (node (lf 84122774184073) (lf 123158725681248) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 129751499767816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8657838113) (lf 14093889002893577404478)) (node (node (lf 122606218043535) (lf 126454441230366) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526433) (lf 130853695766576) (lf 12953526433) (lf 12953526433)) (lf 1071984270166999206) (lf 3375413))) (node (node (node (lf 1597603) (lf 12886040640) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 1080987066072563736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 46734814781461) (lf 120958090969136) (lf 46734814781461) (lf 46734814781461)) (lf 140203907735727)) (node (node (lf 46732801155093) (lf 864783496760524840) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 1117024661869101120) (lf 106114751783081) (lf 106114751783081)) (lf 558499136593887260) (lf 136905574121656)) (node (node (lf 6862900449933387776138) (lf 131956429316192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953493661) (lf 96766553096206) (lf 12953493661) (lf 12953493661)) (lf 15504007331) (lf 70927023841377)) (node (node (lf 432363708182921240) (lf 123156845821996) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 1613893) (lf 1802332) (lf 1613893) (lf 1613893)) (lf 136905372803301) (lf 3440961))) (node (node (node (lf 1543626759) (lf 16644137080) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 1144046257217454108) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098995421161226388) (lf 140752253354076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303419347121)) (node (node (lf 117110136316053) (lf 1144008872681259052) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482901) (lf 138554572865660) (lf 1482901) (lf 1482901)) (lf 69825498701911) (lf 16846250171)) (node (node (lf 14832345243) (lf 139654084452478) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 120956211920916) (lf 4362592303) (lf 4362592303)) (lf 130307766132963) (lf 141304358904001)) (node (node (lf 1008911880453079196) (lf 13423247412) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 47283765264390) (lf 130857453863016) (lf 47283765264390) (lf 47283765264390)) (lf 7315742819) (lf 3375461))) (node (node (node (lf 21991843241990) (lf 756690508633669660) (lf 21991843241990) (lf 21991843241990)) (node (lf 4228259887) (lf 1080987067146305576) (lf 4228259887) (lf 4228259887)) (lf 122060220711062) (lf 1859795)) (node (node (lf 14429659287) (lf 1116999922052169780) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 1117024664285020260) (lf 4362543145) (lf 4362543145)) (lf 122610245099679) (lf 16980599021)) (node (node (lf 86441664369572614550798358) (lf 98966515908636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 140747824168986) (lf 17114325167) (lf 17114325167)) (lf 57731273482311) (lf 9482761497348356702400)) (node (node (lf 15369412777) (lf 15302459492) (lf 15369412777) (lf 15369412777)) (node (lf 1044945627757707400) (lf 130851414065166) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68726792429613) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 10604339230) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (node (lf 5839167571) (lf 8117450185926272122912) (lf 5839167571) (lf 5839167571)) (lf 9298226494919463764140)) (node (node (lf 1543675923) (lf 837756401438113822) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 8265006131814288850990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846119067) (lf 16443547829)) (node (node (lf 101715094446217) (lf 16107765955) (lf 101715094446217) (lf 101715094446217)) (node (lf 16845889723) (lf 107761266884616) (lf 16845889723) (lf 16845889723)) (lf 141302345490593) (lf 141304358887615)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248559265) (lf 122058944790596) (lf 17248559265) (lf 17248559265)) (lf 1908841) (lf 3522869))) (node (node (node (lf 4630683653) (lf 14228217940) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824393) (lf 8264925057125391384604) (lf 97318121824393) (lf 97318121824393)) (node (lf 64327135043605) (lf 9445624786226239815748) (lf 64327135043605) (lf 64327135043605)) (lf 1080995317913796782)) (node (node (lf 3099287206958601510930) (lf 131954482937896) (lf 3099287206958601510930) (lf 3099287206958601510930)) (node (lf 864788446912544936) (lf 9372081002112122585152) (lf 864788446912544936) (lf 864788446912544936)) (lf 123709890928845) (lf 8389615723)) (node (node (lf 8043618172539877081226) (lf 1135030264486920288) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980123805) (lf 120955809267726) (lf 16980123805) (lf 16980123805)) (lf 59930430972003) (lf 70927023611969)) (node (node (lf 88521357631641) (lf 138550008840236) (lf 88521357631641) (lf 88521357631641)) (node (lf 117111747322053) (lf 1949806) (lf 117111747322053) (lf 117111747322053)) (lf 136904835899561) (lf 3473749))) (node (node (node (lf 9597689991) (lf 17046790270) (lf 9597689991) (lf 9597689991)) (node (lf 58277203640354) (lf 1080987066475216926) (lf 58277203640354) (lf 58277203640354)) (node (lf 52232641470535) (lf 140753058660456) (lf 52232641470535) (lf 52232641470535)) (lf 1153054011731837104)) (node (node (lf 7822230220957885309074) (lf 1026927929101942830) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 9298167936022699835476) (lf 1564857) (lf 1564857)) (lf 52232909938719) (lf 70926889607277)) (node (node (lf 14832345237) (lf 1144050657881211000) (lf 14832345237) (lf 14832345237)) (node (lf 4228341791) (lf 130851816718356) (lf 4228341791) (lf 4228341791)) (lf 15369789637) (lf 141304224686305)) (node (node (lf 319523) (lf 126456320278586) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 6493947546356924235790) (lf 127008023044231) (lf 127008023044231)) (lf 8255299691) (lf 3408231))) (node (node (node (lf 756688309476966532) (lf 864776899690758172) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994319) (lf 1080990365681238056) (lf 34637904994319) (lf 34637904994319)) (lf 8255152219) (lf 8121131093)) (node (node (lf 14429708439) (lf 1135014320964337722) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 1144052859924365436) (lf 8120639529) (lf 8120639529)) (lf 1144037465621479582) (lf 141304224653533)) (node (node (lf 105014166282395) (lf 116558702215196) (lf 105014166282395) (lf 105014166282395)) (node (lf 35737953509409) (lf 120957017227296) (lf 35737953509409) (lf 35737953509409)) (lf 13208364209916567371846) (lf 3375385)) (node (node (lf 1026919682631073954) (lf 16913072252) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7114276930) (lf 96766955749396) (lf 7114276930) (lf 7114276930)) (lf 132507057873125) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (node (lf 1794243) (lf 8707854076080038838292) (lf 1794243) (lf 1794243)) (lf 132507057823917)) (node (node (lf 900812294652502148) (lf 1026906486276390940) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318524477583) (lf 9150449846254446313516) (lf 97318524477583) (lf 97318524477583)) (lf 6107586587) (lf 7852564565)) (node (node (lf 18143619768329) (lf 131954280783936) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 96766150443016) (lf 16711622837) (lf 16711622837)) (lf 70925010329693) (lf 16980549853)) (node (node (lf 122606352326799) (lf 16107405340) (lf 122606352326799) (lf 122606352326799)) (node (lf 96718788228421268019740704) (lf 107763951239216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 131407277777095) (lf 3490077))) (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 17047617662) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916691) (lf 9445723845626832846880) (lf 14295916691) (lf 14295916691)) (lf 69276682502246)) (node (node (lf 10403111059) (lf 1116999920575774750) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 1117002671636545600) (lf 35737416622121) (lf 35737416622121)) (lf 68725987057749) (lf 1693423836756607032)) (node (node (lf 828750302635278472) (lf 131955624009812) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953542813) (lf 8191345235418162102280) (lf 12953542813) (lf 12953542813)) (lf 140752589668512) (lf 1153061709118554334)) (node (node (lf 35736342749213) (lf 16107503656) (lf 35736342749213) (lf 35736342749213)) (node (lf 565315) (lf 1622086) (lf 565315) (lf 565315)) (lf 132506789404901) (lf 3359035))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (node (lf 15637815465) (lf 8265105201110486532124) (lf 15637815465) (lf 15637815465)) (node (lf 134705007206597) (lf 122059079008326) (lf 134705007206597) (lf 134705007206597)) (lf 141303419363565)) (node (node (lf 117108257235091) (lf 864785695783780396) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080969475564863656) (lf 1144037464077221984) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 9298167940976811344076) (lf 17114833147)) (node (node (lf 51129505521685) (lf 131956831969382) (lf 51129505521685) (lf 51129505521685)) (node (lf 1135012671697354924) (lf 140747018862606) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 64328477483077) (lf 581033629485629504)) (node (node (lf 123708011454623) (lf 123156980039726) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 130856648556636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9150666052579048063176) (lf 3473751))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 7315267629) (lf 9150449844055423057960) (lf 7315267629) (lf 7315267629)) (lf 122609976631495) (lf 1007715)) (node (node (lf 2080579607) (lf 1116999921649516590) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 1117024664016584800) (lf 1368215) (lf 1368215)) (lf 567506335982895134) (lf 14020102025499227619436)) (node (node (lf 52229017165851) (lf 95667712540696) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 108861986488346) (lf 12953575599) (lf 12953575599)) (lf 15638241477) (lf 141303956119745)) (node (node (lf 12148088995) (lf 126456722931776) (lf 12148088995) (lf 12148088995)) (node (lf 128106595147973) (lf 96766553096206) (lf 128106595147973) (lf 128106595147973)) (lf 15906726115) (lf 3482023)))) (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 16107962464) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 96767358402586) (lf 1925259) (lf 1925259)) (lf 139104127590605)) (node (node (lf 2013388806) (lf 1116978478823964700) (lf 2013388806) (lf 2013388806)) (node (lf 131403519221903) (lf 8486511174787770613804) (lf 131403519221903) (lf 131403519221903)) (lf 14832853203) (lf 16712114405)) (node (node (lf 10330428896601853558792) (lf 1144019867797536832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 120955406614536) (lf 12416524441) (lf 12416524441)) (lf 8657838173) (lf 70927023726687)) (node (node (lf 105014032031887) (lf 13423067166) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744817) (lf 122057602613296) (lf 141300197744817) (lf 141300197744817)) (lf 131407143526567) (lf 3375401))) (node (node (node (lf 1597579) (lf 13087703092) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848227366) (lf 900814493674995736) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8043744303020015894674) (lf 108863462883376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203907735787)) (node (node (lf 1220629) (lf 774711504212951080) (lf 1220629) (lf 1220629)) (node (lf 35187660800040) (lf 9150593972437638709312) (lf 35187660800040) (lf 35187660800040)) (lf 558499136593936468) (lf 140754200461544)) (node (node (lf 405355854179819538) (lf 1135024766928781398) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 12550774941) (lf 81373390077966) (lf 12550774941) (lf 12550774941)) (lf 3911169165770642440226) (lf 1148555359906676926)) (node (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630403) (lf 129755660517446) (lf 1630403) (lf 1630403)) (lf 132506789404873) (lf 3522875))) (node (node (node (lf 1543577607) (lf 1966219) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222793) (lf 9298167905236374257692) (lf 101716705222793) (lf 101716705222793)) (node (lf 1098999269653364932) (lf 140750776959046) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141303419363505)) (node (node (lf 117108525703317) (lf 131952939196460) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515701) (lf 131956832010342) (lf 1515701) (lf 1515701)) (lf 9298154428528259072156) (lf 17114816747)) (node (node (lf 121506840682651) (lf 136355549569144) (lf 121506840682651) (lf 121506840682651)) (node (lf 1135012671294636188) (lf 107762072190996) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 13134568226422340206660) (lf 141304359002305)) (node (node (lf 864779649745649816) (lf 136351119769646) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8412670172895966150788) (lf 130856782774366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9150666052578913616040) (lf 3440987))) (node (node (node (lf 1122313) (lf 131954482806808) (lf 1122313) (lf 1122313)) (node (lf 1941677) (lf 131954818482216) (lf 1941677) (lf 1941677)) (lf 122060220809414) (lf 2007251)) (node (node (lf 10268893331) (lf 954870335466537012) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 9372063005305799114848) (lf 3825639465) (lf 3825639465)) (lf 123710025162911) (lf 14020102025498824900700)) (node (node (lf 52229017165839) (lf 16107372568) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325087) (lf 127553684439066) (lf 12819325087) (lf 12819325087)) (lf 16443547845) (lf 9482770506747171569856)) (node (node (lf 11611218053) (lf 139650862661696) (lf 11611218053) (lf 11611218053)) (node (lf 127556839325892) (lf 122055320911886) (lf 127556839325892) (lf 127556839325892)) (lf 1126030764565946594) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 13087473688) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 16107995236) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 140747824168986) (lf 15906611405) (lf 15906611405)) (lf 9298240007368016167084)) (node (node (lf 95667109314694) (lf 1144000076588236828) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176731410598) (lf 9298276000423524368428) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 16846151899) (lf 16980549845)) (node (node (lf 88520954929289) (lf 125357748936804) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 130851011411976) (lf 1531963) (lf 1531963)) (lf 12987084341976450695200) (lf 14093889002893577273406)) (node (node (lf 122608365592719) (lf 139648580960286) (lf 122608365592719) (lf 122608365592719)) (node (lf 17248559289) (lf 108864805060676) (lf 17248559289) (lf 17248559289)) (lf 1044962122311188646) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 13087801408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 8264852999531353325596) (lf 11879653543) (lf 11879653543)) (node (lf 64327672045637) (lf 130853695766576) (lf 64327672045637) (lf 64327672045637)) (lf 131407411994799)) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 1135039060378615872) (lf 132504104607919) (lf 132504104607919)) (lf 123709890978005) (lf 140754200363192)) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980123829) (lf 107761669537806) (lf 16980123829) (lf 16980123829)) (lf 15772442787) (lf 70927023841345)) (node (node (lf 432380750814494748) (lf 126455380754476) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 54981219098690) (lf 1818718) (lf 54981219098690) (lf 54981219098690)) (lf 132506789388489) (lf 3522881))) (node (node (node (lf 2617368583) (lf 16644595832) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 9372062967922403770396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9003002017000365523092) (lf 130856782774366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419314353)) (node (node (lf 117110136348821) (lf 878300895061114926) (lf 117110136348821) (lf 117110136348821)) (node (lf 2007221) (lf 139654084493438) (lf 2007221) (lf 2007221)) (lf 53332690001951) (lf 16846119099)) (node (node (lf 10805813397) (lf 1135043454868357240) (lf 10805813397) (lf 10805813397)) (node (lf 4362592287) (lf 122055723565076) (lf 4362592287) (lf 4362592287)) (lf 15638241507) (lf 141304224751857)) (node (node (lf 1008911880453079192) (lf 123157382692916) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56079858286598) (lf 140753058660456) (lf 56079858286598) (lf 56079858286598)) (lf 8255283307) (lf 3391845))) (node (node (node (lf 21991843241988) (lf 774704907143184412) (lf 21991843241988) (lf 21991843241988)) (node (lf 3288719375) (lf 9150593959243499175976) (lf 3288719375) (lf 3288719375)) (lf 1794139) (lf 137455329886418)) (node (node (lf 10671546515) (lf 109964250529850) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 1117024664419237990) (lf 4362543129) (lf 4362543129)) (lf 140202699579551) (lf 16980599005)) (node (node (lf 86441664369572614550765582) (lf 102265050841116) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 96767761055776) (lf 17114325151) (lf 17114325151)) (lf 61029942616135) (lf 3514795)) (node (node (lf 15369314437) (lf 15436677222) (lf 15369314437) (lf 15369314437)) (node (lf 127556839325832) (lf 140747018862606) (lf 127556839325832) (lf 127556839325832)) (lf 68177036656740) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 13087522846) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 138553901154406) (lf 15503515783) (lf 15503515783)) (node (lf 6107603027) (lf 120957017227296) (lf 6107603027) (lf 6107603027)) (lf 9298240007367613317292)) (node (node (lf 1812111379) (lf 864777999202385950) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 1080987067951611956) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9224371956933029675162) (lf 16443416757)) (node (node (lf 101715631349897) (lf 136352865214584) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845856923) (lf 9445624753240890982408) (lf 16845856923) (lf 16845856923)) (lf 141302345474209) (lf 141304358756543)) (node (node (lf 8191210140627843104910) (lf 13423149096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 127556503011396) (lf 106115288670369) (lf 106115288670369)) (lf 66527500755045) (lf 3359031))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 8265006121918684200988) (lf 128104984289447) (lf 128104984289447)) (node (lf 12544308438262509879316) (lf 127556503011396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1144046262788374702)) (node (node (lf 3099287204759376904196) (lf 1116999921246863400) (lf 3099287204759376904196) (lf 3099287204759376904196)) (node (lf 8855301943827497320616) (lf 131955758268502) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 139103322218709) (lf 8389615707)) (node (node (lf 1286173) (lf 1144037459983581280) (lf 1286173) (lf 1286173)) (node (lf 12148121757) (lf 122055320911886) (lf 12148121757) (lf 12148121757)) (lf 57731139264581) (lf 70926889590881)) (node (node (lf 106113677910173) (lf 98967723868206) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840344261) (lf 2097280) (lf 125907840344261) (lf 125907840344261)) (lf 136905372803273) (lf 3490133))) (node (node (node (lf 10134560903) (lf 17047249022) (lf 10134560903) (lf 10134560903)) (node (lf 58278008963116) (lf 8264916056523206393896) (lf 58278008963116) (lf 58278008963116)) (node (lf 52232641372183) (lf 130857722298476) (lf 52232641372183) (lf 52232641372183)) (lf 1153054011731804336)) (node (node (lf 7822230218758660702340) (lf 1035935128356700206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 1144046260975550548) (lf 1515687) (lf 1515687)) (lf 69825364451359) (lf 68727732019293)) (node (node (lf 990879889489084564) (lf 1144052853146370172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8523341883) (lf 140747421515796) (lf 8523341883) (lf 8523341883)) (lf 134706081112293) (lf 141304224686273)) (node (node (lf 811043) (lf 13423345728) (lf 811043) (lf 811043)) (node (lf 1035945575462789314) (lf 84671925010446) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 909419) (lf 3424615))) (node (node (node (lf 900803497552822404) (lf 109961632899100) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 1117024660258488360) (lf 61026184060943) (lf 61026184060943)) (lf 6241869851) (lf 8121131061)) (node (node (lf 14429642887) (lf 109964250579008) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 78074452492296) (lf 8120639513) (lf 8120639513)) (lf 1144037465621446814) (lf 17249050861)) (node (node (lf 122606352326811) (lf 117658213859356) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862469153) (lf 122056528871456) (lf 70922862469153) (lf 70922862469153)) (lf 13208364209916567371814) (lf 3408153)) (node (node (lf 1026915284316078212) (lf 17047289982) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1679555) (lf 120956211920916) (lf 1679555) (lf 1679555)) (lf 139104396091627) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 3154452519) (lf 139652339056726) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 87971265249306) (lf 1925315) (lf 1925315)) (lf 139104396091597)) (node (node (lf 1171595) (lf 1035913685531148316) (lf 1171595) (lf 1171595)) (node (lf 131403519221927) (lf 9298023798844391161900) (lf 131403519221927) (lf 131403519221927)) (lf 8255135771) (lf 7852564533)) (node (node (lf 18143619751945) (lf 131954483134528) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526441) (lf 107761266884616) (lf 12953526441) (lf 12953526441)) (lf 8657838175) (lf 16980484317)) (node (node (lf 122608365609119) (lf 136349911810076) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575601) (lf 108863462883376) (lf 12953575601) (lf 12953575601)) (lf 131407277777063) (lf 3359007))) (node (node (node (lf 1597575) (lf 11678081070) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 138555109113976) (lf 57728186064937) (lf 57728186064937)) (node (lf 14698602707) (lf 9445732852826087604256) (lf 14698602707) (lf 14698602707)) (lf 61030009716782)) (node (node (lf 14161207443) (lf 1134993976845107230) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 8265096213702441074752) (lf 35737416605737) (lf 35737416605737)) (lf 53332555767837) (lf 1693419988130267192)) (node (node (lf 828750302635262088) (lf 1117009268907638868) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550840493) (lf 9445723832432693313544) (lf 12550840493) (lf 12550840493)) (lf 140752589652128) (lf 1153061709118554302)) (node (node (lf 35736342749209) (lf 136350717116456) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 120959567364166) (lf 581699) (lf 581699)) (lf 136904835916005) (lf 3391803))) (node (node (node (lf 1613957) (lf 15301959780) (lf 1613957) (lf 1613957)) (node (lf 12416524425) (lf 8412724189696705167388) (lf 12416524425) (lf 12416524425)) (node (lf 121510330671253) (lf 127556637229126) (lf 121510330671253) (lf 121510330671253)) (lf 132507192107185)) (node (node (lf 99516339626131) (lf 954857688331354156) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 1035953272043389028) (lf 1482805) (lf 1482805)) (lf 8265136760400524181660) (lf 16980599019)) (node (node (lf 10478164982626875818004) (lf 1117019164512288870) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1135012671697354908) (lf 84672327663636) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 64328745918533) (lf 141304359002361)) (node (node (lf 123705863938201) (lf 125356003328046) (lf 123705863938201) (lf 123705863938201)) (node (lf 7822338331541218279556) (lf 140752253354076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9150666052579048063144) (lf 3490135))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 1450157) (lf 9371810772940340330536) (lf 1450157) (lf 1450157)) (lf 122609976631447) (lf 1666398940121808978)) (node (node (lf 5838675991) (lf 1135002772938129454) (lf 5838675991) (lf 5838675991)) (node (lf 104465954029718) (lf 1135039062526099552) (lf 104465954029718) (lf 104465954029718)) (lf 567506335982862366) (lf 14020102025499227619420)) (node (node (lf 18144022421519) (lf 105563317338136) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 1261594) (lf 12953575583) (lf 12953575583)) (lf 134706081079493) (lf 141303419248833)) (node (node (lf 15369314467) (lf 16107700288) (lf 15369314467) (lf 15369314467)) (node (lf 110514274869385) (lf 8191147080333092323342) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603) (lf 3359091)))) (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 136354475212896) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173263921290) (lf 8191147086930162090010) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 139104127590573)) (node (node (lf 3087130630) (lf 1116999920441557020) (lf 3087130630) (lf 3087130630)) (node (lf 131403384938639) (lf 1080987067414741036) (lf 131403384938639) (lf 131403384938639)) (lf 16846135515) (lf 16712114389)) (node (node (lf 10330428900450345598984) (lf 116561655914580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 122054918258696) (lf 16711622825) (lf 16711622825)) (lf 6510321697) (lf 69826438225983)) (node (node (lf 122606218076303) (lf 117658348077086) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744801) (lf 127555160834096) (lf 141300197744801) (lf 141300197744801)) (lf 131407143297191) (lf 3457321))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929608) (lf 9150395792063801491480) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1744981) (lf 8117459201921619902512) (lf 1744981) (lf 1744981)) (lf 140203907735783)) (node (node (lf 29139004497941) (lf 783718703467708456) (lf 29139004497941) (lf 29139004497941)) (node (lf 35187660783656) (lf 9298167925027583557696) (lf 35187660783656) (lf 35187660783656)) (lf 432396697558745116) (lf 1153058410180968632)) (node (node (lf 102815008792731) (lf 1026943873429831776) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980074653) (lf 84671925010446) (lf 16980074653) (lf 16980074653)) (lf 15504023779) (lf 2105473)) (node (node (lf 53330676293661) (lf 13423181868) (lf 53330676293661) (lf 53330676293661)) (node (lf 1728707) (lf 130855172161606) (lf 1728707) (lf 1728707)) (lf 132506789404841) (lf 3375425))) (node (node (node (lf 2617319431) (lf 1966147) (lf 2617319431) (lf 2617319431)) (node (lf 128105521225897) (lf 9371954881531346681884) (lf 128105521225897) (lf 128105521225897)) (node (lf 990909030104334484) (lf 9445777909713082318918) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303419347177)) (node (node (lf 99516071190661) (lf 1116987274916986924) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622741) (lf 1117019164847833190) (lf 12416622741) (lf 12416622741)) (lf 9298167940976408625308) (lf 17114816731)) (node (node (lf 10537361557) (lf 138554572365948) (lf 10537361557) (lf 10537361557)) (node (lf 1564735) (lf 108861583835156) (lf 1564735) (lf 1564735)) (lf 13134604255219359170628) (lf 141304358969585)) (node (node (lf 1008894837821505688) (lf 138550143057966) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 140752387571806) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 3375457))) (node (node (node (lf 13194743562244) (lf 1116999920173121560) (lf 13194743562244) (lf 13194743562244)) (node (lf 1433647) (lf 1117002670025932840) (lf 1433647) (lf 1433647)) (lf 122060220809366) (lf 2056419)) (node (node (lf 10671562903) (lf 1008905281906409524) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 9372081019704308629600) (lf 3825639449) (lf 3825639449)) (lf 140202833862815) (lf 17249050875)) (node (node (lf 52228882915343) (lf 94568469331996) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 129752707727386) (lf 17114325179) (lf 17114325179)) (lf 9003074085041039229124) (lf 9482770506746634698944)) (node (node (lf 15369347241) (lf 14228717652) (lf 15369347241) (lf 15369347241)) (node (lf 110514207752328) (lf 127552879132686) (lf 110514207752328) (lf 110514207752328)) (lf 1941613) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 136354743648356) (lf 15503515811) (lf 15503515811)) (node (lf 129757137707204) (lf 7305703374689027883040) (lf 129757137707204) (lf 129757137707204)) (lf 8855504637150434525356)) (node (node (lf 95668115988618) (lf 774706006654812190) (lf 95668115988618) (lf 95668115988618)) (node (lf 1071953480082833550) (lf 9372062976718496792620) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14967070875) (lf 16980549813)) (node (node (lf 88520954912905) (lf 126457260564582) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414197357364863002) (lf 140746616209416) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 141302345490653) (lf 141304358985967)) (node (node (lf 7010483411371519295630) (lf 95668786282536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953460897) (lf 1605700) (lf 12953460897) (lf 12953460897)) (lf 1071984270166769830) (lf 3473717))) (node (node (node (lf 1409359877) (lf 1638539) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 8264898035527627112476) (lf 11342766217) (lf 11342766217)) (node (lf 51132995510293) (lf 140749300564016) (lf 51132995510293) (lf 51132995510293)) (lf 140203773452463)) (node (node (lf 1918587497650908708868) (lf 109964250382376) (lf 1918587497650908708868) (lf 1918587497650908708868)) (node (lf 132504104607917) (lf 9298276011418640646208) (lf 132504104607917) (lf 132504104607917)) (lf 139103053766869) (lf 2056315)) (node (node (lf 8043618172539944263818) (lf 1117015865977405536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953428125) (lf 108861181181966) (lf 12953428125) (lf 12953428125)) (lf 8634112179769926238370) (lf 70927023808609)) (node (node (lf 432380750814494744) (lf 16107536428) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 46184119418884) (lf 1900648) (lf 46184119418884) (lf 46184119418884)) (lf 132506789388457) (lf 3547567))) (node (node (node (lf 4764852231) (lf 16912572540) (lf 4764852231) (lf 4764852231)) (node (lf 3959808045) (lf 1080956280149180446) (lf 3959808045) (lf 3959808045)) (node (lf 1098999269653250196) (lf 140752387571806) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1153054011731837160)) (node (node (lf 6641530511650192507012) (lf 864786795295408174) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16443154581) (lf 1080987070099095636) (lf 16443154581) (lf 16443154581)) (lf 69825498701855) (lf 9372081034554964132026)) (node (node (lf 121506840682645) (lf 1135043458626453624) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523358271) (lf 127553281785876) (lf 8523358271) (lf 8523358271)) (lf 130307497681093) (lf 141304224751841)) (node (node (lf 1008911880453062808) (lf 13423296570) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023060679) (lf 130857722298476) (lf 127008023060679) (lf 127008023060679)) (lf 893035) (lf 3457381))) (node (node (node (lf 110511187370119) (lf 783712106397941788) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449485359) (lf 9298167911833444024360) (lf 7449485359) (lf 7449485359)) (lf 6376104027) (lf 8389599349)) (node (node (lf 14429642899) (lf 131954483085370) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 1135043461646352504) (lf 8120705081) (lf 8120705081)) (lf 1144037465621479638) (lf 141304224719085)) (node (node (lf 88521357615255) (lf 105563585773596) (lf 88521357615255) (lf 88521357615255)) (node (lf 1581121) (lf 107762877497376) (lf 1581121) (lf 1581121)) (lf 61029808365639) (lf 3547567)) (node (node (lf 15369412741) (lf 1966280) (lf 15369412741) (lf 15369412741)) (node (lf 127556839309448) (lf 8781695092272004923406) (lf 127556839309448) (lf 127556839309448)) (lf 59930498072620) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 11275427880) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 122056528871456) (lf 6107619411) (lf 6107619411)) (lf 1957999)) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (lf 1810525) (lf 9298276040562678857908)) (node (node (lf 720660063086346376) (lf 138551888470140) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 137451705688218) (lf 127552476479496) (lf 137451705688218) (lf 137451705688218)) (lf 140752589668572) (lf 140204578824415)) (node (node (lf 8191210140627843072142) (lf 123156577386536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695649) (lf 129755526299716) (lf 141300197695649) (lf 141300197695649)) (lf 57731273498665) (lf 3408183))) (node (node (node (lf 1122437) (lf 14362894422) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 1080969474154692636) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785989) (lf 129755526299716) (lf 121510330785989) (lf 121510330785989)) (lf 1144046262788341934)) (node (node (lf 3099287206958400159748) (lf 1135014319756378152) (lf 3099287206958400159748) (lf 3099287206958400159748)) (node (lf 1080961229026328744) (lf 131956429357152) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123709890928797) (lf 8389615675)) (node (node (lf 18143888236565) (lf 1144037463741677664) (lf 18143888236565) (lf 18143888236565)) (node (lf 16980025517) (lf 127552879132686) (lf 16980025517) (lf 16980025517)) (lf 59930162520133) (lf 70926889590849)) (node (node (lf 123705863954589) (lf 102266258800686) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342661) (lf 122060555403356) (lf 112713432342661) (lf 112713432342661)) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 58278008946722) (lf 8264925063722461151272) (lf 58278008946722) (lf 58278008946722)) (node (lf 1540282755446358038) (lf 140753327095916) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1153054011597586608)) (node (node (lf 7822230220957683957892) (lf 131953073414190) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 9372062998708729348180) (lf 1515671) (lf 1515671)) (lf 69825364418591) (lf 70926889558125)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 87971265249306) (lf 8523341871) (lf 8523341871)) (lf 130307766132933) (lf 141304224555201)) (node (node (lf 1368227) (lf 117660629778496) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 87970459942926) (lf 963880284776317062) (lf 963880284776317062)) (lf 876643) (lf 3457383))) (node (node (node (lf 900812293645844612) (lf 109964250284060) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154436111) (lf 9298275998224501112872) (lf 3154436111) (lf 3154436111)) (lf 6376087635) (lf 8389566565)) (node (node (lf 7895918115861830975622) (lf 1008911878976176192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 81372987424776) (lf 12953526453) (lf 12953526453)) (lf 1144036915530088606) (lf 17249050845)) (node (node (lf 88521357582479) (lf 123155772080156) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806208975238511067168) (lf 127554087092256) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 13208337187768711561254) (lf 3424537)) (node (node (lf 1026919682362589316) (lf 123159530176596) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1794253) (lf 129752305074196) (lf 1794253) (lf 1794253)) (lf 139104127639781) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 6912548903) (lf 125359358771296) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 7231916395095520575514) (lf 1925339) (lf 1925339)) (lf 139104396091565)) (node (node (lf 1269899) (lf 131951865454620) (lf 1269899) (lf 1269899)) (node (lf 105015240155279) (lf 9371810775139363586092) (lf 105015240155279) (lf 105015240155279)) (lf 104576584825608357357961242) (lf 7852433461)) (node (node (lf 31338296188937) (lf 1116998270033264704) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 108860778528776) (lf 12953526425) (lf 12953526425)) (lf 6510338081) (lf 9445872513900345131228)) (node (node (lf 87421577519247) (lf 138548935098396) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575585) (lf 1441840) (lf 12953575585) (lf 12953575585)) (lf 128108608413863) (lf 3440927))) (node (node (node (lf 1204363) (lf 13087653934) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 139654620758136) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 107763951239216) (lf 14430134419) (lf 14430134419)) (lf 69276682502190)) (node (node (lf 14161240211) (lf 1135014319085289502) (lf 14161240211) (lf 14161240211)) (node (lf 26941122248744) (lf 8412724209487914467392) (lf 26941122248744) (lf 26941122248744)) (lf 68725987057693) (lf 136905641238713)) (node (node (lf 32437673631771) (lf 131955758227542) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840477) (lf 9445732839631948070920) (lf 12550840477) (lf 12550840477)) (lf 6913040483) (lf 1153061709118423230)) (node (node (lf 53328528793625) (lf 138549740404776) (lf 53328528793625) (lf 53328528793625)) (node (lf 811075) (lf 122059079008326) (lf 811075) (lf 811075)) (lf 128108608659657) (lf 3440955))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 1080987066340999196) (lf 15637881001) (lf 15637881001)) (node (lf 134705007206549) (lf 129755660517446) (lf 134705007206549) (lf 134705007206549)) (lf 141303419363561)) (node (node (lf 117110136283283) (lf 963864887586111532) (lf 117110136283283) (lf 117110136283283)) (node (lf 169332575764533) (lf 131956697792612) (lf 169332575764533) (lf 169332575764533)) (lf 9298167940976811344028) (lf 16980599003)) (node (node (lf 88521223397525) (lf 1135033563021803622) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671697289372) (lf 87970862596116) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 107598678076773038304280644) (lf 141304359002353)) (node (node (lf 123708011454621) (lf 126455514972206) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 127558247841886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8855486620552901755048) (lf 3539287))) (node (node (node (lf 13355901063) (lf 109964250251288) (lf 13355901063) (lf 13355901063)) (node (lf 15906250925) (lf 1026930677478359080) (lf 15906250925) (lf 15906250925)) (lf 118211661586583) (lf 2056437)) (node (node (lf 5838725143) (lf 1135014320159031342) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 1144046261780856928) (lf 1515577) (lf 1515577)) (lf 140202833862875) (lf 14020102025499227553884)) (node (node (lf 52229017165847) (lf 13423018008) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114341567) (lf 120956614574106) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 9482770506747171700960)) (node (node (lf 15369412771) (lf 136352327729216) (lf 15369412771) (lf 15369412771)) (node (lf 128106595147913) (lf 108861181181966) (lf 128106595147913) (lf 128106595147913)) (lf 16040943843) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 11342766215) (lf 138553498501216) (lf 11342766215) (lf 11342766215)) (node (lf 14832738501) (lf 108861986488346) (lf 14832738501) (lf 14832738501)) (lf 130307497500845)) (node (node (lf 3087253519) (lf 1134992877333479452) (lf 3087253519) (lf 3087253519)) (node (lf 131404458745999) (lf 9150593961442522431532) (lf 131404458745999) (lf 131404458745999)) (lf 14832853147) (lf 16712114357)) (node (node (lf 88520954929301) (lf 117661167542358) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 127552476479496) (lf 16711622809) (lf 16711622809)) (lf 70925010313249) (lf 14093889002893577404510)) (node (node (lf 122608365592731) (lf 123155906297886) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953526449) (lf 129754184122416) (lf 12953526449) (lf 12953526449)) (lf 1071984270166999238) (lf 3522857))) (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (node (lf 10920940896786378440712) (lf 1135017067461705752) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132995625029) (lf 8560181059691454447664) (lf 51132995625029) (lf 51132995625029)) (lf 132507192058031)) (node (node (lf 46731190542357) (lf 878297596123529256) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 9371954901322555981888) (lf 132503030849709) (lf 132503030849709)) (lf 558499136593936412) (lf 140754200461496)) (node (node (lf 102814874558611) (lf 131956428857440) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953493677) (lf 87970459942926) (lf 12953493677) (lf 12953493677)) (lf 15772475619) (lf 70927023841401)) (node (node (lf 53330676293657) (lf 117659287601196) (lf 53330676293657) (lf 53330676293657)) (node (lf 1859779) (lf 140750776959046) (lf 1859779) (lf 1859779)) (lf 136904835915977) (lf 3408193))) (node (node (node (lf 4764803079) (lf 1966275) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289417) (lf 1117024659453181980) (lf 128104984289417) (lf 128104984289417)) (node (lf 1098999269653364884) (lf 122060555403356) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 132507057856689)) (node (node (lf 117108257235077) (lf 1135001673426501676) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622741) (lf 136355549610104) (lf 12416622741) (lf 12416622741)) (lf 1826911) (lf 17114816699)) (node (node (lf 121506572230805) (lf 138554572824700) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592315) (lf 1212436) (lf 4362592315) (lf 4362592315)) (lf 13134604257418583777348) (lf 141304358969569)) (node (node (lf 8265006124671624773784) (lf 105565196386356) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56080864960578) (lf 129757942218856) (lf 56080864960578) (lf 56080864960578)) (lf 7449976939) (lf 3514795))) (node (node (node (lf 21990836584452) (lf 878288799225069596) (lf 21990836584452) (lf 21990836584452)) (node (lf 3288719399) (lf 8412724196293774934056) (lf 3288719399) (lf 3288719399)) (lf 118211594469526) (lf 2056403)) (node (node (lf 10268893319) (lf 131954483036212) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 1080990369707769956) (lf 8120639541) (lf 8120639541)) (lf 140202699612375) (lf 139105067180253)) (node (node (lf 52228882882575) (lf 95667980976156) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 130852219371546) (lf 12819226783) (lf 12819226783)) (lf 1892455) (lf 9482770504547611443392)) (node (node (lf 12148088965) (lf 15034024032) (lf 12148088965) (lf 12148088965)) (node (lf 1044945627757707400) (lf 129751902421006) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68726792478821) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 16108011622) (lf 11745419399) (lf 11745419399)) (node (lf 1728595) (lf 96767761055776) (lf 1728595) (lf 1728595)) (lf 9298240007368015970476)) (node (node (lf 783713206178758790) (lf 878300893987373086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 9372080991117006307372) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14698569883) (lf 16443547861)) (node (node (lf 101715631349909) (lf 16107765899) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325083) (lf 78074452492296) (lf 12819325083) (lf 12819325083)) (lf 123710025212065) (lf 141304358887647)) (node (node (lf 8191075032088930599054) (lf 102265856147496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17248559281) (lf 120959433146436) (lf 17248559281) (lf 17248559281)) (lf 1071983720075411622) (lf 3506485))) (node (node (node (lf 4630585349) (lf 1638595) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 8264916049926136627228) (lf 15637749927) (lf 15637749927)) (node (lf 64327672045589) (lf 8191345257408394657840) (lf 64327672045589) (lf 64327672045589)) (lf 1144046262788374758)) (node (node (lf 3099179118368320012292) (lf 1008898684836642856) (lf 3099179118368320012292) (lf 3099179118368320012292)) (node (lf 132504104607913) (lf 9372062987713613070400) (lf 132504104607913) (lf 132504104607913)) (lf 121510733455517) (lf 8523849851)) (node (node (lf 8043618171440365453450) (lf 1135030260728823904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123821) (lf 1163278) (lf 16980123821) (lf 16980123821)) (lf 1876069) (lf 70927023808577)) (node (node (lf 432380750814478360) (lf 136350985551916) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 54980212441092) (lf 1933420) (lf 54980212441092) (lf 54980212441092)) (lf 136904835899593) (lf 3375445))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (node (lf 7181033517) (lf 131954818400286) (lf 7181033517) (lf 7181033517)) (node (lf 1761367) (lf 129757942218856) (lf 1761367) (lf 1761367)) (lf 1085498367919587504)) (node (node (lf 7822122132367603810436) (lf 878307492130979886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1396149973103722518) (lf 9150593983432754987092) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 69825364451415) (lf 2072701)) (node (node (lf 14832378013) (lf 1144050654123114616) (lf 14832378013) (lf 14832378013)) (node (lf 4228341807) (lf 129752305074196) (lf 4228341807) (lf 4228341807)) (lf 15906676963) (lf 141304224751809)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (node (lf 127007083520135) (lf 81373390077966) (lf 127007083520135) (lf 127007083520135)) (lf 7449960547) (lf 3359079))) (node (node (node (lf 110512261243017) (lf 878300893853155356) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189316623) (lf 1080989266169593896) (lf 26941189316623) (lf 26941189316623)) (lf 6241869907) (lf 8121131109)) (node (node (lf 10671546503) (lf 1116999922454822970) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 1144050660901109880) (lf 3825541145) (lf 3825541145)) (lf 1008928926708973726) (lf 17249050869)) (node (node (lf 88521357615247) (lf 13423050780) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356162593) (lf 1310752) (lf 35738356162593) (lf 35738356162593)) (lf 61029808136231) (lf 3383707)) (node (node (lf 810742502202294404) (lf 16644636792) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 876635) (lf 8117261028144852451348) (lf 876635) (lf 876635)) (lf 68177036656684) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 13087604776) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 16644964472) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 129753110380576) (lf 14430150867) (lf 14430150867)) (lf 69826438324271)) (node (node (lf 10403094675) (lf 131954482855966) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 1008916280579457088) (lf 26941189365801) (lf 26941189365801)) (lf 68725718605909) (lf 1693423836756607080)) (node (node (lf 828750302635278484) (lf 139651400097918) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953542837) (lf 129751499767816) (lf 12953542837) (lf 12953542837)) (lf 123709958095008) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 125355600674856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197630113) (lf 130855037943876) (lf 141300197630113) (lf 141300197630113)) (lf 66527500754985) (lf 3424567))) (node (node (node (lf 13221568645) (lf 15033524320) (lf 13221568645) (lf 13221568645)) (node (lf 12416589993) (lf 1008916278163537948) (lf 12416589993) (lf 12416589993)) (node (lf 121510330785941) (lf 140750642741316) (lf 121510330785941) (lf 121510330785941)) (lf 1144045712696983726)) (node (node (lf 3099287206958601510916) (lf 783720902490964012) (lf 3099287206958601510916) (lf 3099287206958601510916)) (node (lf 1080969475564880044) (lf 1117015866312949856) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 139103322218653) (lf 8523833435)) (node (node (lf 51129505521691) (lf 131956697751652) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980025501) (lf 129751902421006) (lf 16980025501) (lf 16980025501)) (lf 64328745951333) (lf 70926889394241)) (node (node (lf 106113677910169) (lf 105564793733166) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 127558113624156) (lf 125908377215173) (lf 125908377215173)) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 13355786375) (lf 711652313336627224) (lf 13355786375) (lf 13355786375)) (node (lf 58278008963106) (lf 8264979106917989695528) (lf 58278008963106) (lf 58278008963106)) (node (lf 1540278906820018198) (lf 8560289170271767347292) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1007733)) (node (node (lf 7822230220957885309060) (lf 131954482987054) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 1080987070233313366) (lf 1564839) (lf 1564839)) (lf 567506335982895190) (lf 70926889492573)) (node (node (lf 18144022454295) (lf 85772107743256) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341855) (lf 96767358402586) (lf 8523341855) (lf 8523341855)) (lf 15906709733) (lf 141303956250849)) (node (node (lf 1859747) (lf 123158187999296) (lf 1859747) (lf 1859747)) (node (lf 1035937878814244998) (lf 7231916388498450808846) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1007723) (lf 3506535))) (node (node (node (lf 7379454317793297612932) (lf 954870333855924252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228243471) (lf 9372080988917983051816) (lf 4228243471) (lf 4228243471)) (lf 8255168603) (lf 8389566549)) (node (node (lf 1253401) (lf 1035935129564659776) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 84671522357256) (lf 12416622761) (lf 12416622761)) (lf 1843297) (lf 139104664527069)) (node (node (lf 122606352326807) (lf 125354795368476) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806492703664705568816) (lf 130852622024736) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 131407277777123) (lf 3490073)) (node (node (lf 1026919682631024772) (lf 138552693194836) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1925325) (lf 140747421515796) (lf 1925325) (lf 1925325)) (lf 139104396091621) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p25365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4c0ad87550156032c0648851107220a417a867919f106a601581a10352345c42a8749034212fc2924d4d861e32525f1c08517c530ce27c8bd897c72f8c1408c329a97021c04283651a6703e40ca48058b7a35120d4cd331061069e1b38751074100ae402883f0352353401581a7102100ae5ec8d4d035220140d0802b1a952f660d08087010a065c5ec41a7810a068404381a710320d940ca833506460b8c410882d05220954412402b860e00ac065811e9a9b201436b8cbd8812100440a84c91a9900ae0158029002e007c0788cbc9a97201441f86d7081210042618839094630c20d4c805034220fc418873f1a6606a40d781ad1a7a204440a80ed1a96047a402c8051a9f021c0428be302c2302a402c8051031346604283631a3135360438d4d16bd351e0938314900b20146a388310eca212a6a3c1a1100a22a44184d3d810e02145f2c2dd05b20652454c087010a34f2402c1a1100a30d439988a91a2e2162454cd47103122661a7835511321e6445448058e5a351c5f281a1010e021440c8d17032e133c42c86b71a9e0d543898811100a0bcc4038d518f5a0dfa6a7c8590d6e021c0d08085032e133c076819505b20d341b5811f105a352c3898815101220043d283151a9b04fc5c44d4b810e02140768195069a065c267885918c61adc38987ad1a93201c4024d4797ca0dd40d0808702ba0d4c6a3872d1a62347c0ad80ab0192032c414883905d21a1c67cc2c919f20dfa6a3cbe5034214925f2c029002e351c5f28515186a34c439e884b10a230361878cbb0d5e16f42d8868f03f92f966a38bd99032021c0428bd9181a05845f24bd9810e02140b1816b17b1351e0d08087010a345c0cb8515186a1ccc42c49078336241a6a2c30d0d59350e240816d0251350617083a098c7021c04280ed01920654414836518c620c269fc705099134f61b283a105ba065269dc5c1199d34e607c8d37883e11ba69ac36f05220b8c0ca4d0b810a342a3d9c7b30f6a200a699c1a1010e00ac0148017003e02140d4819709e60dcc0ca8cbd107e06bc40841a9903206a441f4d31903206944084d2f81620b223d1c8070f4534b61b782909a4f349c46844bf897e347e40a8d1f103134962d68d249a570a844124d299062214439b88589a4f230c39b88cc9a4b08442c94d238f5e0df268ac3631a291dfe3bf88149a3b0c3467747e58fca0b2268ac20d05620a42687c5b90d59341e1778d069a1b0c3434485bd0d59340e1b88638920324bc4a48741120133366818ccc8f7b34743de4c8384560b5c641878a9a073434687477f9a061dfa472c73d11c91e661b68d148eeb1dd43cc4d218d861c8a68fc1a31061223e447873d10f1340e0438d03010e04f40a18b668f370b5c352879b1a3b201c3f8494d929a1cf4480423185f208c268dc8550e7a20c23c6c7e30f1934661d082db0521345e043808509da065a68ac0871a271b3c18e4d11816612940938bf69a1f242c3a0893a8feb1ec43fb87f49a1b1cd439b88fc9a1718c414a423184623426352878d0fc61fe2683c6a5058e34163c987f28337066c49b873d11f9066e39d87411211065e0cb82e10335340e5bc8b5d82822d723bfc0870efd33a61b98ce89a031dd43d9477f8efe2d123bec7f70ef933a6043808501f233a23e1c7c30fbb1f8c3ee4cff8d1633ec16d86ac99fb1a3c18186ac8fcb1dec08447778eee1f94332477999c61de23bdc7930ef533ee296859299f31ebc3c9c8010f2533de367872699eb1ddc3cd82d68faf201c3eb4cf382120b5c641877899e30864317859499df1a243564ced86e21ca414282e499d703f4172477f968e04fc5a847738ee61dfa674c4f3033d255e367867292a7254c4ab8733120d31be3678c6e99cf1cfc4a94ce58fae201c3c54ce3900e1ef214bc6c30e490a5614a82df052d33860aa81d499bf077410e4cdd883e114266dc48f026533660788cd7883e11b257bc68b197d0e0e1a8838305ae320c3d64a65842a14c42c841258cce19bc227411d824a0b7408e4a6394ca298439a8a6295eb0c3434686b095632ac457a873315ed335634b856c99a70c2c1294cd186121aca1efc3ab07bd333e18686b2999b255c4998739120d332e182830b03a513be315840d084a13bc366845588da0b84393444d889a19ac22a4cc98cce19bc2254cc7861633160788122998703cc6384cc18422165265fc30d0d6132f607680eb09ee10240194cbb861e1aca65cc30f0d6132de0428092996b0864659c52d0b2132c634586aa995f03e4279837308da19bc3934cad810a0244049807d00f603e41b7830b18e132ae1d18541006e0eda654c5410be9329e0b08ca580aa022a651c5e1081932862488672993f015464ec27b0119326e24a840c9933013c0374c978bb609d412c4c958d121aba649c24f00f9324618383a0991f117433287bf191b20043f34c8b8046006c03e4c898baa17d2643c2c7190b0b5c3c88c83900e1e6a640c363053531fe120807c98fb04140d84c7b80aa023263cc24900f931ce1b986c318e531de08982e498eb106422e4c7389da1d243934c7184220b92637c36d063931b60f281f3006531ae31a8af38432165a53dcaf30b3a29ea634c2110b21319e17482c698cb03c4236423b849a08ec1724c6385d20dfa0f5c5270af507860f081eb006528b617482f31459) (q (ReplayFast.packedGroup 6 0xb0c142857f18ef046c63b4df788d203f26fac64f0abe18526f9c4110aca186434983ca9be3092403c4dd987ca017c03d4d318c8e34c438b8dd89bdf1c5c27a4ded813605040944deb81e603dc01943db8b060f6a6f4c4071a61379e36f85f69bcb33641ee4de38baa09cc1fc801304b137866cb80789bbf090c1614ddd8e26202e3e5880a9bb7012464e4dd9880e18da2a9c1df0aa5375e3f387d89bab051c6ce4dd38f560c526e8c1dd0065373e22086729b9b051c6564dcb8ab215ac3394dc98b1a337a6e3c4951a61340668086649b8b1c5c3b64dc3822608e2250c3f9094217da6d6c0411b59370601f805f07ca01f26dec47b1b7a04a26dfc47507f136f600883f8825711ec0954dbb8ae60f4a6dcc03d048201e26cec09f02650e261c48d9c9b6f103c0218445079536d61458cb69b6705fc1724db18b0618e26a1c049011515fe6ce8078821f043c08b82e48aa7154c2bf85349a0f0a2c04a4cbd80ca025a656c09f01ad302e0b68d43100f00240454801805a03523ffc5cf04f6189a3fbc58307bd092e0328cbc847308e412582e48fdf019404847ed881e36a23f1c05919591f3e33d8d068f6b00ec60543b587460ed21d9c3a307650ede1d183b6879f0e941e743d3874a0f4a1e8c3a507a11eae3da87aa8f1f1ed43c747818f6a1e023e5c7f70f950b5e3fb82d68f8b1f3c3e247bb8f9e1eea3c1c7cf0f051f563f187d48fcf20043f3479f90021e7a3f5c8010ffd1f4e40087d28f4b20043d24785900e1e12332c7ef0cc91fa63f686648f971fa433247c98fd61992243c7cb090d1e7e3e4848685af1e7c16b479d8f3a0b5a6d7c087010a065a6d4c03f078d12fe3b084be9a1f109c4844cff861a343a4a6c3a9129916962d28cfe99b7021c66d4135810e04d2098c087026104de04381368273021c09c43e187560f821edc3ab07b5025e0428096945b0bd45164133810e04ca215c3ad08550f161d483c498cf1a1463343dd87560f7229ac3af0a690f0e1d483c287970ea41e543c987520f221e3c3a9078d024604280909a1b0ea46d44be387522f8a57bc7531a1922661a988988b7316e457b421d8b1a08726d6c2e5022e36ae16780d49b53011420784430ad60f2a6c8c48d1b21369e1418cde9b4b0a0c1724da3881e36861d483f3078d367e38586269867122428b8c329b3b0e6c6cbc05b1b2d366e1c48289058136662b785c69b2f01741724c838b9e189a17bc2f719053656244851709ed020e672822a8103020400a8082991b0b5c3328c8d0f39080612382e483f3080400d81f881270214031828d0125364e0c382e49b23122c339425184a20b923d0c2d70f6a1e826c7c02d01b5363601e8249040135d60428495031a35d26c5c3ad081936261d48045078d35360438d4c9aeb35d40994a7f8d9a1c9a53eca7d14ea1cd453f4d8780b200ec03c4d858cda17a42c9863e9b0727ac4ef873513cd34ce1b78d329b0319cc6b783af081935fe00c802d03f535f620f86728fcf1f9c3324d7b804607ea6bcc02303ed35d601080908f131f3c3c44073881e35d2038c073000201c26bac3a91aea130a6bbc443087a35ba6bac443087a35c269ccd550e2e34e427a412b813604aa3e0c7f70f8135ce10682928ebb12243ae4d71881a35be2f485e70ce535b60c18d30812b021404a4d6b83fa35a616782e49a6314646984d678e4213e26b2c7170c75358e34986729ac30ebc3394d5f8a0612ba6aec11905c9356e08a807a9ab3016465b47db8fb61fdc4054d57891213e26aac4890e2e145427c4d53810e027c66d4d4f810a01640484d4d813e12540994d4b848a01fa69ec6090c0a0d2a353c6a70ce534d616281fc9a631c5c27c4d1f807e01fa376c6ed0dee19ca67cc05f07ca0f7a67bc03d00f10e7613282b8871b0e341ce82e499cf313c2868c1c997b160c1f183de98c71c5c3b34c33830613da60bcc7107bd302e128811900fd2f8e021840f088a0f125ecc07d00f60c2c08f495b82fa06041724953840e07aa4a6c0450791252618581229217101c27b462b8c561032484c0f508d9241e1b68cf691530c3412948a592a62294484872f1215229639b873d12b522864a689488337241c0cd8ce71265067e16e82d9033d20e668d8850901f226c452873d11411d7628b84c8835f23040938894805700ac04381af186a21543ae81c70386205440c8391070e203c4168799063a2164333872f0d5e2142407c087024e302a3aec855035e30d42048401107e1cc442c884b0f32342c41688250eba132440a84a717111d7619a825510411d56428873b107d12fe18485bb0d650d360b68818835f0e6401541a98522086431b402b8056305a064c42d098500ae015885503520ce406441a99a9e03240d084bf035e0d3406481a10e9606a45ec44bf997a0d3601588551a9e03240d0875d035f22a440c41a9881213e46a584f4819300ac42a81a90342032469e84bf0eaa068404380850812065c27a80f9032a0dac1a684cf1a7a20fc4188859105a06b40d786c1102a2044389811f101e340463147558e5a325466644bf8056215406481a1097e34f40d4840b0eaa30d43ac863b17c620923aac72d192a34a225fc087010a34d2064c1a9019220c461a802b10b21cdc69888511a9a2152064c1a9081230cc4188d310e5a00ac0d0808717b2206468f88550a2a) (ReplayFast.packedGroup 6 0xed27b7c3e91b513db629385410ba6375c0f54f6b80aa3bec04584571e0d3da676881ea8bf7104c20385fb09953d9e02783d29ecb1b5c2f94f6381f211b27b0c55f0c253d7e24a84631ebb029c2154f5b83061fba7acc6fb0c253d5e1c7823f05853ad624485151d6936261f18d8894d30bb45344f5581ce31d27a9c2ef0d45393e0338e4e9ea303b427b4f4f809a33d27a6c02d0036036a6c7c0411b1e07fa684cd0904553d2e20c843a9e930eac206479b8b4208843cd4c8d8a4e32327a3c06507b93d16078846e9e870b8416c81229e831f4c3f94f3f802a395a79ec40f07953cee01681fc9e73103c79bc03f07953cd60b68d429e6713b41b9872885af0bec07182d6819f033c06180329e6301dc2df83f29e5f372c02283ca9e5b099c76f4f2b82ae0d1a075c0ef01d600ca794c03700d93c9e0ab86fd098d3c962a083b69e47190c76f4f218aa2364278fc0f500653c762c483e09e371adc77086e50fd620223e6cd490f990e0e151820507053a5e01c83b4900719ec74b47758eea200a78cc7a30ff93c5e024806e9e2b019c1ef4f1380920232788c04101a93c3e2d786b09d4b010475280d69e1b365c03f4ac794d62b1c2d08ace9e17173c1fc4f09831a353a783c15d09ed3c1602f83dc9e070f5431f44cd80aa0f4a263c4c707fa1332780c36f05253bfe07b80ed00f53bf60a58cda9df701541e847e3807e0f943f14ded88f637b26d5c1191b553be62ea825c9def013c1e847c98f1a1f2277ac2070b3a08ba779c1f703f616c467e469f8e521c8c16c86670d5d186e33b869e8c27184c1ff861a9de318bc777c2190b211b1e24a8134842700cc10982e48d8b1b14363840c9ddb0c3c091471186ba1c42775c015004607fa774c27504b51fde1f3805f0fed1dbe1d4840f08191db63b7876d0d1232fa773c67b0d493b9636083149dc7019465b4ee18d6e1c423a3c74706e218c414b4acd8e660d541c044558cce19ac2748454959318b43944ac58c561c921bfc6790e6e0dfc3514a6d81c629a6058810894cf2b145368a690b36299a562cac90b42167c5624ac9959a167456447f58e7a0bd435187f507013b7e2f086169dbb1b0c3934d5f88ea357a76dc4890819368e0228da29db3191431c4ed78e2e18f276ac04f1b753b4e36b84c29217242c27a83730e493b460ec820904b13b3e3c687949d173a2c6ce4ecd8306074a708c6491c213b2e203861486ff1fd41bf4def8a2a37ba71ec0351c79373e2248dce9d931c5c292890a9d8f051c0bd8d9c9c53186c30a86c51c513b161218ec384ce0b0a760c55d1b353afe0c180909d7b1be428d84c9080e184269ac6710bd502ee69a80ba9d7717942f184431d7310f43394eb782c2350a757ceaf07a53ad637c84c29b4715a46d14eb388f60fe2683c1831a0d3ac60c184f89d5f167464c4d4b8232352a756c51509913aae0058e989d53178431d4d4d831a3532753c245046a0784752c09d05c939fe1318e7e9d473694750c19101213a1624984911d093a7e2ea83f89c730fa471c4e9d87e62f8a74dc27b011d3a662ea826304b11f8e02f83df0fc60f7274bc2ef0d413a561408c7a9d230b8c14940b79d2202da749c4c9098a1a4c36286729d2300240364e8f81363912746c6cf06da1c92745c36b026d381e01c8e069d131fac3714e87883e113a742c5550aca19ca741c0591b4a08e408c8d869d0303e423842518b9e17d211ec23d04a139fe2ea8ca89cfb12041fc4e6d80b239b47394e7b813e00cc0ee82e503160a1c04b4da58122369465b4e7983ae325a73bc28d051e0b9273ac43f1c5539ce02c8db89ce3025c737c19103260b92736c091196e04640888da586de3692735c03d00b231fa734c0dd030e3902733c465085539960508e6388c610aa730c0ff0361397e0f380328f571eac3324e5d83ba0b92722c163090204a26c9c06100c60b923f4c4111c8912160c58d928907120c242843b0f761fa272dc26703f13966715840c8f731064293843b0a921f543dc4e57804607f264dcd6f19351e8608387a10f8d3956233842a9ca70eac6514cad829e32b2728c03d00f5393e03482e49c9b05840454e4b82d6022a724c4130dfe111c2654e478bc2326e0438c9a9c8b15a46fc4e438ad236da720c301024538fe024806c9c7b041403645038a0612aa71dc68f1c2d38e6208855d1b5137c601e8df09c6f05b40474e3581aa1a6c06b4e338306353a718c09312b6353a717c51b099138b62b983ce9c571794714c5e30ce538762098e1c9c4f0f4c136856f0c7138966c886730bca10326c5c0850c8217842af8d8a9c47176c1fc4e218a6e0eda70fc3a90822103270ec6150c321be432d4e1b8b2219c42364e19843e01ba06fc41101bd36c62f086411b61385e18186ae9c2b028421540df8ad2362206cc0df003203626c5c5531b15384e24b86729c23341c1458093030205f44ad823b07360b02707c7d90fa615226c5c4130c221bfc3778d911b1619ca706c1771ba9358e2108d629bf317841338df89bb300fc6ec46f58dea19ca705c4130df21842704c41107ca15a46d44e07886a0ed22bfc2670afd358e3638d629c0b01142b483ca9c071dc43b786c30e5538061b686cf0e5537fe2a487d50f9137f61398c7a9bf7024403082e49bf3191430a4d9b8bc2190430a457f807a191412082bd1b36))) (q (ReplayFast.packedGroup 6 0xec6ad4d17822a36e263fc03d18fd342e6a78f011ab133a618786ae992700fc1f48c9298e73e4417248e58ae6285a470c2731d563e12468c0c10065233e07a83e0919b220c6b448cb8092392a372c7770ffa1b92463c3ad1ac1231609e8e8e91831a3435544b3875210f42598d70914318e431e83730bd2226e2768726912b010c6d04893892a3b1a447c4111c09222e01f83e507891ef602c8db488c303947a987bd08c1221e25c83b9089922163d88d051005220e1d580691ba10f061e0856d0826114a3d9c6b70f662b3243ac5f10dc5218633b85a110bf0be435047f586b61fd20d4c40b010a06a414a484586d20a42408c68105910e0617a86750d7a0e043d9c7b30dc5203e2de8cce8f6319ec16347ad82ae3f0a3bec67b1ea51d6612081fa8e9f1a2435544098d7a0c5219dc3710e510c9639981af8d6e1c4a0d6c029002e38ec66781fc8213194c6ef409b908a0cec40a81af06660c940d78329108a021c5b2809b067a218446488c311820bcc0d68e17024e0d3c5dd8381112a1bf43d887ad17621df46a48141094a042446280e101ca231c674841f11a211b426786c0864b06bc1928329108a021c5b2833d1182049c44a8c7308122eec3ac88ca88131cb471d8d26864b0ccc0d7c3250e5a38ec2048845010e2d940428b37035e2ddc0b0874f114a345c407474f865e20820d7c409108a021c5b2874f063e0cbc0e181ae8e9f0c943968e3b10710c963a78409108a2eec441875f10be0684192474f8812021c5b2809b10ea2eec441885f0a362ec40a08811010e2d9443a8bbb0a322ecc28d8bb108f606844188085166e021c5b2816d1776211417984ff10aa0c943a78859159a1ec43be810901ca138242fc08716ca021459b809b16ee04fc0b08bb11d5a36bc44d81ab10bd220e0438b651776211404d831f0ec60cbc1cc88cf10c223344608b7705f619d435e813f0d461b943f587f290eb21143968e3b11420cbc4654409810e2d94204840109922ec40a082d1169d21160438b65081210041688b4f110a211409d8141110613245d84845902a0cc44228875176e098c5c38261057209b40428b370136007c6dc8f131611211643a8bb7110a07c442a85f11089221619f8815067e0b441998b4f010e2d9404d813d16ee0754441c2d1169e021c5b28141176204f45bb8875176e17540428b370a2e2ecc0b6848107f200340454875910e0b2c16988750d6219343574875810a2cdc4418b8704e60b445a7808716ca2214199833f0df61c145dd8bb1028221e444588750e6e342c449488591062e1c0428b3704e60b445a782610816100430c81f10abe15a42ab8bb5172a00e44478885066223845dd86431772176c6ee4885911621d44388ef10b3e2212447c883170e021459b827305a22d3c0438b65027a05045bb8bb11a7e38dc5d9488385a22d3c130808716ca021459b8fbf177638ec443864517720a044418fc5111e04f40a08b7717620e544724fc59772176c0428b37050238ec5dd8331114a1c24313488f911e0acc43a488384c23efc44386451772176c0428b370502193c5da8e3b05a22d3c0438b650bfe0cfc3828bb10282222c441859b0c49221e1688b4f04c2021c5b2840b0802185c19f8705110e05045d848e5914a1e6479548e19142229468588d511ca2382756c40908021bf47564fc38dfa1322360c6c10e2530460b58c10911f223c4454fc18d363372796c6451e591fd636084d50e251a3e34787f49c2f1cb439f8741119e233434a8e168feb0c0c358433b86762082192c83110aa20844288675064a1fd41a7882c9f7f102c2008fb78ca21bec30b48199a921e2a04dc2d101350d361a68bdd02c62faa1a6c16d02c2307204dc819010e2d945a78fb70812100404d813b02822ec47df875d09922ecc0e0834c9f7f2d3c0438b65013605045d8830106520ccc37e8bbb192a3efc4168d29109609543a388249f7f0cf4410409b90322d3c04d8fbd867e205204dc08716ca026c07f82c50052005c00f8027102a21540ab81c517623ecc25180b89033021c5b28fb70602047c5bb80ed02c220627ddc7050c2d3ee6006808c9a7f1024200851702ae34fa7dbc085166d3ed60a08b649e8b0eac1d68f449f67210c41f80329f6300840484eff80fa3bfc11e4faf8d1a32e27d6c21905311c6e38d818509f13eae4fb8cbb199e02027d4c30b05c93e9e69d8cbb00f13e9601e82cb048a07da7a0c2a705e20aa22a3c5471e821a827d1c7030ce53e8624884f49e9f012c7a74f9f880a18fa63ec14318f93ba62ed8ee89a9700f46a5462980ca18a41fb86229f3b017c03e4f9b85163b8a028c05102ca022a6eac09f1baa125c66d8f999c6a112c06b4aa38e722a8a6bdc0151af53e5e0118a6507bd3e5602f83de9f2714b42c74f91814605d40994f8f85a207da7c6c14d1a993e2e0a9839906953e2611a81dd03ed3e1e04e811101b53e16139808c9f0709041614f818ace155c339462989c6137c0ae8457012e0f84136856f0c513dfe0de87ee9efb0e641ca865a9d970ff47654f7b807e0f227bcc30101a204827bbc2070afb149c2be4eaf806e3abc1db4f758b9e17646ff4ddd87460fe41da83b70c4a189c047841b0d06149c35f835f09b63772713c0551c4e02327b9c1fb03f2077c1698672825311ec09f81289913098c6444f71806e) (q (ReplayFast.packedGroup 6 0x12845db81d9006e2ee47b883b70d0614f42e78f710746098c13a8e9904b60c3c1fc85f71e820aa4768800b0d7a0d3c20d8f290fce040c3ce41d989422edc0608b1303b2337a250c4a116ed1eee3f387d912a512860608bb7094209b458487bb00823aac71e8b4e8f7700dc1db853704c63a64153800b03ae087c71e8819169d12860608bb71dc632dc04a804702ba18741d88b07209218745d182630baa00dc1d18c990f760a8c28684a103652c1e1d18b070baa098c1fc8e7f191217dc1e883d30a8a14f435d903a8f7700dc64c8eaf04420ed41db8f671dee38f434181eb1e961eec3ef504987da2702823c11f00f107661d182751cfe0762822c7090c7d3a461708e90a08301ec6f883eaa07b028c019445b80723c920b3c7f90faa1522080c573061d03a62ed86248133026402b810102ce116c0744271848a08d417240c181822eda137c26f04e21e72060c0c1170d40be2ea8e7c9953111c3394c97829a04da060c0c116ed206616881fc83b3175474c81d907f2002c40c903d0c4d07662ea826319123a641538f410016076411783d30f161f5c7b44a5d854a0a8452e4b9181da0b92060c0c1208201ac1318599192d03068178b8d01822e14822826d195240fc5c84ca9971a0a3c2ea854107463c9401c83f9169217cc1d9849f085a32a45c45045971a17542a080590746025c792803907f22d242f983b30dae127c2168b8919520b440ac836506d60d12821c111013a03f2820c0c1174540fe2e785730c4940e63848c82992f0e8c2ea8c8907f217dc81c82751032325c313800b207b135c1e850398d76098c29e854520720ed400083d107a640ee20e8dd71ed140e635d8263093e106c3f387cb0eee1f643df87a70f6e3da421d83d3079e002c02b8e991df2117413888c506291df6682877ca02710b41d940c181822e1a654c5d51952098416881591f0e03647c48d5c818303045db48cd86d20a4a187c5db2025030601e8059119a40bc1f3824900fe40e41ee80f107be161c1d580850baa098c64485f70a6e1b5c187811f05ca064c65e826d1d32075c01980c103f90c3e16c830f060e0a4c2e58cbd0cb213ac279876aa073016481783e7007a233404283ab07ba343c01981d704c6325c5dc5037805a07da81ac039076d40ce0c99031851e32f2466c7f7205d062e042814f1aa6027c06e818703162332817ce7f17693ec60c68fb1027140b668780329033173c131827504a217dc3138625054e0aa47a0832510323bd2812c47b204940ae1368ee2a05309d4313502785a20d0a812c13f0959408e07680a319b540861478193012d407e1bd85090365407623d8f0a840308dc1004ce5814604e266fc26304ea405c64482a71e823ddc6728ef48b0b161466f501b813e0534788501985a2047a80bc275202b173c3124e939d261032780c7ef1e023b8a809c2750c49397e0fa8e5ea02308fc16781f8a01f02141d580650fde3b8c2068cb509e20f82750c0611d4140360c68097004204e2805c2d102a6401a804c3ab07de20da803c395069540161fe84070c2d400e03287ef02fa3692800c177026908ee133864f047517ee20986130bf618627ffc41f089537d61438181012d2c9e280850b164d08ee11d8283050e37d4126c39b049a0b0a11dccb7012a0af4030818104753ff608a8d8681ef191407b4ffb84d21c143094c258a02142c6124fc7850e3f1c7414ff987d601f27fbc2691f7538962098e249feb013c7574ff388ea388a05ac1051c7a002405a4ff18c9e3d827f7c23f1fb13a8e02c8ea29fdb03cc0768f1098c3141c2888c609fd702440c38da49fd306340484fe7829605dc7d88cda9fcb091403c4e17813e05340208e169c2712647094fe380b2349a7f0c3fd1fbf101c30c4fdd87ea0f7a7edc18301293f6616581f89faf38ac30c4fd58686052418e4dfb9fa60f826fac95b1bf503de14585e11bea36d415e82bf012a03dc182838518e13f4e07c82e49fa30d0c096834a9f9f1bec76e4fcd8abe37dc12186131f970ccc0fc4fc988261c140ab875c9f8f04446c34fc58e16288a7dfc0ed023d3b6616881f89d1f03d474747b38e661eca6eac1471ba90e0e178838286ff0bd41bf4de384c6378a230c67b08c121d633e887487031cf41c04ebd88263af2536c2ed14d922161778884835b32c40d6471b8a321c6a6d5c03b1b5537de3278ec49beb0a2c76c45eb80ce37da295c2671be90e9e1d3852a8a6714cc2f54f8780763e1a3d8c2ef0f613e2601e8f88864b0d5419246c186b61b027bbc59d1eed3c3e3468f0e9e4f146c7934ee785de3b9a776c0f11dd93b961ad8ee49b8f05ec6e3412b828204aa4a9c59d12a534de0788d368aa7179c2a94cff8d1633fa514c67305a607fa4f5ca2713d61cf45144fbb88263eea7ccc395058531e601e8c789f1f123c0a584c89ea70dec1544d618e0a3582778c24901013b1e24f85f289c311d42704ead892e11b22f5c6d10bd5187e23a85010c3e138a747c0f108ce3e6270bc2d101b9381601d81151b99340e68186368eb300f43ac4ddf9b2e01ea6eec52d0b5231a26e8c489098b145c2624dc380823e3a6d0c1050169354e0a78d529ae30f946d44d69809e3ca26b0c48f02a2132a098c149062e05e40984239847201ec6e1807c8473017402d8c77047202026adc17b092a34fe0a481329a4f) (ReplayFast.packedGroup 6 0x29522fccbb7214641042fc500f96ca39f45d94fef86963f440ad42c180b2025c0df82c0964f421c1db45f99ab239ac1d882411f8e2c9c13385f8964f35647398e6b04ce2c9c1438283076240ca2fccea1164e39cc3de83eb023e3fbc7ab85f90c02403a819c3eb0fde03b40cc82e51fde0b2c7ab83070bfe3f42716c62309ae38b27d1c70520651bce3798fa298c3143463050ab81da0c1c08f4acb82a60b441a04a6b959e2b2c2cf8a6aa153012471e497787ea25da66accd50ce21142835c1f91afe41aa853c2db0241429611f823305c9201e0b0880702513e660ab839504d21c141a58ffb03e23e62851c267164d3f36109821705c92c9e3278fcc964b0b6c16c829a96472c9c59185051649428613486130e0238a2262c48902aa131284fc3b70a6e3fea84ec2670c25426e0c482e4a13309a47ac5097880e132a1c4c1150711366629b8d98a12b124427e509387ce0f7282fc1150076020482f8078a1231c1420986188bf71c142fd503b8ade40ea847ce3b0d5e1a2c0fe4d6b86ce18ea142c2851ad536760a68d9c9ad70a2417240618082008c0308d6a8f931f2411542c5820a0b12846c065046616346d3508b80820b448318dc3005a077c66a80dc858b01c416280b4a11309940a88d7f19b5421684285c4a10f14dc83d508584ca07e415d83971c75161603185849c433884831508384ca0af2084c397021142063848d830e6e1ce4506507f848200f47fc50418762410265fce030eda32fc333872aa0d3051c834507d8fde05f481750419cd641041f58113205d41ee1328fee9a130be4684507984da0e761ca839c9a471e4c69150778dbe337a83ac265057541ce121803d1f3941c6727846907c10e261c48db8a0df017c03c506d88ea12aa50ac7411429419e1689066a0d70ca409b401b805a006c06e5069813e36b2833d0511b8541966bf8d5aa0c7099476c504b872a412a830c05f18fd417e02f83ea9b930a146e4500b84ca402a82ec3f513e9416e70981389baf1afc6eb4f9d87ce3e72670c11519c1415e63b8de0a0970994161501f82c6407a819c48f02a2132280dc2d1203540be02c8fe5007a38cc82d40bb801e075c05d500d80b231e2718c0591fca38c2800c49520193dd60a78d4c858b087c16281f8890711ec2414eaf813a3aba7b6c155098d052e0a5848f20013d2e2428cbc9d5b0dec0db4e0d875e077c01945098a120dec0da46a585f61a922ecc5d908fe0fe23e6c2190b29144e38987cd0a25175e2eb8f749b9b0bf41724d318b5a195a583cee304323c02569c0a108952aee28b84891acd256e0c180968f8718c431a85c48d4f332418e44a1859e036219ecc77047a01e2060c0c1170d07668178b5e81830cf401b80c103422edc7b883b70d0614f40ec86a7067a2edc03580c1076218743e184a100ca3d2c26783b1074611c45838041028e38347478eac89433dc421683a3174611c42508d69008239f407f8dcd16c91f0e30e86a7067a00dc5db8f2501821f0c5d98bb51762060c2c18d3117761b7c15547c3806e0edc7b887c317451a9e060833d176e1a9c4ad8037076e14f47b88683034207661d181d91771256e01b83b71ee21a0c1d1861d157600840238ad312b601bc77b83d304422d9420c8f6d1cf92aee267806b07620e8c55d8ba31e96343c4ad8b07a05e2d9255dc61d006e0edc29e8f710d063c941d1804f1dee0f4c20c904a8d4f2edc19e8037076e14f47b88683018206841d18a5715a61a9c5838abb0306145c2448cbd09f209b43848c8317712c1e5d38bad0306145c24485cf160e025a569c06517451a9e060833d14ae00dc1db853717462ecc1d8806b1e9603040c18517091240cc2318469197a13e4146871d0c6218d41ef83f505ca08042a986a70b89295e77b8a5717651f0e02780370f8601ba55dc1d917951f0e77b83d31ad203943e1433d867a2c2252bc45718650a5e3a5829692b705dc77e433d867a03041d89041022a11c65a78e0717610cf61d880c1067a0454820433d9a9e030471983b1208201647f28e31007a11c4124807d02ae02140c081bf12b607040ee8bb314ae0cf42db8a0b15761bf43b84abb8a0a2eea19ec1fb03fa0b4c19e84c708a20eb4211803294af16ec2d9865903fa3c9c37e82d308a21dac337872a88e303041d89041022601647f2803d176e38cc718865720b611c41f5905700fa2aec11a827112b6025c52b837109ba2b4a82dc08507563b8c3f7818112b6084c10c90599a1e0f82820c0591fca00f482080790fde08d44ad4fe5807a046c7f250579c662d4c22d8bc6a0ab107c63280d4a0a7169c1f05051805a3c42827c433085e323a826c3670e51412e2ea82631d3e3da423f8dd6a09301040c5410788ea3a7a041c953040e041c041503b84da18f27a5c3dd07c2160c1fa4ed18b1a0f82757c09f03311f0e63a87c312a5331668780dd01ae0c046624eab83be14d2250c04f09410aae2ea82630bed095e12b82aa9c1f08842bd4b07960e13e2680c58307c1337e2e785f6960f1c24136862696031c7436a4acd805a07fa40cc59d0af7149c707857a894300dc7b883b71ece3bdc0378683040e10647b640c181822e1a081c7dd0ff10306250810316fe03045808bb707463dc401b83b70d0614f40ecc5cf04c609d477483f90bee0aa47a086270d7a106c6808acc8207)))) (q (q (ReplayFast.packedGroup 6 0x16404b4531842a14c42c94e878d1a3a1a3b1c7610b621ab2357c3090d161d8c35748858e7a2212767c2c71d9e08ba813c2ed1a5d404e2d88cb08f77149c3dd4dab889a027c6d58087199200f46cb901301a20444172827103ba07f40198697118d404e80d844c94a329445278735148d404602082d103fd03be07680ef01213fde282850118a127a639789e89f8f42045084c4f98aa142c6274fb18bc614d27d1c2e3214d3e7612a89d49a73122469c4f858752103c76d4f75996e0dbc0484f4f96fa2efc0a18b549caf00f472b807e9e43139c2064ed38ad201140fd4ead807a07ec17f82711b2e40f2751c4130df23c8a287c50f1d5903d621380f5015139c634686ae9cd30f948304e6180ca0f7a722c56f061d38a613382430abe07e26dec4d709b2264a6dbc281011936360248f849aa317842098eda992f02640604b27882215741f183c68fbb1f743ca4a2f84d60d0a368c4110aba18422adc26b0abe3632299c035044e326215cc41107c60ae226dc6450bc23fda241c4131ca50eee28f89ee842712547d8418b81ae0c0406e4123882638a437f8612816b156c7124011802214ac5d14011858200440c580b50c3a048c1dd8f8d0906084c5cb8cab177d120e5b08cab16d500460c580b509b6120c04c80111762084c5b244838c3a28bc02180650756021404f80331f2e29941f083ab00ca010c042809f006617b47068483088211241dc867308da126407c840d0a6604e2241c043010a120a008c043088a39a42e78db70a6e17cc36b840f088a34342ac8d91099604ec5b280111765136e30e8099008201941d5808507ea3d1c7cb902c8427173c751813f1b79062e05a8e71016a02640c58b091f1a084c5ca43bb972a3dd4109c0ab0775062e04c8b09016a062c5ca8a2b01563dc4216821316ca02140208483813e220c3f7809f0082057424282cf01ba036c09d8e6083172e540558f71085a01040c583bb96ca084e01b83b70a8a14f47b883a309063c2a091c26500ca2c646e18f9714ca0f8458c8dc305a20eac04c808508d2118c1098dcb09260efc1dd8f4d0d8a103409186d1071e136a58cc065046608fc58c40119cfa00447224b1d813e0c6c64b4b199cde0242386c0651fd1136e1329026816b14ac5d18099016a2c220dac4db0edd02d605a8b4e83630f8c35d40b5816a06d43868b190362050c09e87ef031a2d9a58cc50d17611c362e78b19006a041427f87ef031a2d9409e80b7085a1c3258cc1b1027a1fbc0c68b64836b28bc0d88143176202d43f78085036a38f43b7800d08e63c2a0dac0650bda18740da83e101f2136e236866f1a6906d6517810500e205740da82f11c7a0034785856f17660a7426d41b1820a06c2517c507176528ae2868507177914be29785908f931a6433946bb8ac636920d8cea3036102d604c80b50d762c6404c8afd013200e47928b1c8d771aec5ca44db8a0e04142e790150c460d7426d870b1e9e35440da46bb816a08b601b822c816b0b0405a8b94858b050c5cb40b5969e00dc1db853d0a8a3dc41d185cf08620fe42388473020a01c410f8537013202d413085f1058a04ec09e811d16ca2c9c8358a2e816b04142e7859901320a742fb86bb016a04f4132811d16ca2c9c51540b59c7a013408280710f9202d2751c15d0fdd39a604f8d53029e39a46564e9d961a3a0e7c68afe9c4314dc809452b8a560b024d9c55b1e4122566608f9314ca07ea295ce2113660f3404c8e83082214ac2b488948a571044021855d079611042248e2b0a553a0e71089b3074a3a747418ed5179e2efc80e8b6b029a35347f98bc69d3b388473889b29c4338845ca4e83879a026474e4e1588ae385273dc5691ce7104444a48019002370a738c2430ac6418a736cbe31b6e158c1f94e21936600dc64c821f1c41084e020901103f635ec6bf81dd042639c2593c48f048635fc0fc8d7b02a22c9c09b8da705060c7c2d582ba9cd70ccc15d47c985d61f226d2c045081e0f1a593d07b090a422252ac47f08b90cf6328833c93670b045bb87bd969e1e2e0278e3c8e1b103c68680451e7a14dc2ac85f31b223b4a084c265021117e62098fa2867b1be430942c181322c2215cc55d0785026604c87bd1771026604c8e73022601647f28da48133026473583e517460cf404c8059048239cc16081110f1617e44d9809703322edc1b2826705710b0619e8059048200f438682c1164e09b42b980e88e1b099c5db433d813239ac1f28ba301320cf42fc870d1c5a2eca19ec0991cd60f9402c8c93048200f4593833d14aa40fc593433d8ae6016419e8cb69c5b15cc1d285cf1c5a3c2a593c70d0131295613682c0936709047e3479d9c5642423c5ce73023204440428059075200f473d42c18582025a386c05919262ed22fccea11d460b64741433d84c21ef414185950679176603c82db1f7d0cf650b82af13650b0603c90ab057102665ca8e6d0131084e0428287042502663de8bb9013239cc089902f048200f402c8df507623fe419e82411ce639ac02c8da7050616ac1604099969e17e46ac8099007208b67928bb4813300e4136803d00b201ac1278f9d00f202647508b27023d02662cc80390b9e0e8c14e8bb316ee2e8c2ec8e9f01323a5c1db847d1b3e320c80a86830a7a2eec26d870d0aee1ddc3f386530f161e7411682e71f7e) (q (ReplayFast.packedGroup 6 0x3a1485c4d398912145469c84c2a22b09ac808450388ea1b7c2814f6385be0b6412944f189e23d8a0f5c2090c4207aa3c4c359062a05c43c487a8a2270d940ce422b840a0a8c11547ad89121eb2888c0010115443e23984aaa21b1254099510b8a0211d4256510980be0f9c03f50f58bc243d2883c03f1bb9441635e8d46945301146e58a28a207089c78b5101885a12b287fc42707c139d60508e74a1b7118c1f04e7580820564168843f01b9294e73a8a530e72292273ac7370e822932724c4071c9239d2294c67d0a5116367ba819880d301a42c683dea02f15cc80b44c18d26108422740eb81d6047a25bc3e90d7512ce25e84b7098201ca221c44309651a66208804321b6399434c50fd87ea3d1a87dc6f10ce543e61f989eea1ef178428f852521eb190c6b24a6d86a61dee6428f1e8e8b1d1476e41a585ea19e40d28a6d0ef634ba879c3090d5943c61b38a7e97230dbc5c84f1f8d020b1a770c68d19d1203624984f4821b0394086435f89ba0d7c77081af0f8a203207dc0fb1e3d43be07580748ef3039420c80b108be1de408550eda182348430b40db85a2036a86fc4bb0895435e09e8982a03317542b786249cb30fcc4fa4dcd838602426abc0651fb929f628b81831aad298e0248db68ff7298c53e87330e7a1cfc575422f8cea08bc397878f0ff6217a2a6c7d90fa615324d0c85b0e6e214a4cfc9a51342166c4cf46998aca3962066ca0d141e1cbc5084075a1ae437c066833106660c0480c8387022a07c40fa8dcd0d3201d48774699898e07d40f8869900fa0efc22883ad0916108c26484011cbd37360669019022a07d40f890f11b9a43b402e807ca1e3437c198833309462ec2877cd9700f943b61df844ca1d7098c5c150e9875a0ea41fd84c908a5439e84b8fba96eb0d8c15983a096bb0d9c39342c596ea0b145a5413d96ba2d9c5a8813d16f11b363668ca0a1cb2d845cb81411695129601e84a49ef301dc7bc4b5da1ca2d745a350e5828604fc5a250e3872e149286fc30121bd40661809018a1c3123c24580a8a1bf072480c44a5846a4332066c301019a12946e690189c8300f46bd807c9b9b0e1c63b44a5819a39041c38dcc8947129425150dd978a05045ad50d98802102c30c4fb5969e3ed45d840cd865e436406690cca1b710441e54fdf931a3f7c27c40cd8602033401e8120a1b308d486bc30105a2048286ac1c90eca0e82868c40107f6082a289c3a92011135635b84d506be144a6a3c3591a8d21f626a835f035d21ee43d887d006534264bc8679130928ae51590d11491306e4c389890e5e2612117c2f9040a08ba375c2f90dd5299e14f8d0894571cec3988a52940b16642c98a6693ff292452285a11469264e5158c1a931f077c33944a5827627fc252498d87fa13e2269c98f09a6264c268898c89a7134c26a8a049fef0244148421786c6085c6e64c4f9fee313a869ca49149643463978a4c9da301a476850cf81322cf2866c1dd03f534261028d08a197270c864c9d704aa26c284bc3ff212d3b8626e8f54931f284450084dd131d172e2af85ca95e3220c2c84a7b86ca025253bca7714f62bc2490c4a9094e24824ffc4a9094e27f2468c0630506025a251c4a512fa128c4bc44a5930e27fc2528a0e841f0334468420b841e082a744c6bd06b63b8440482631d11431e2f4840c9abf1b7c6af4f0787f2022c2398f06a18b01546dd50c38d5632c4344861080273a7c13a80131d313ea60b58e9a81df0164049807b00fa3dd40778fa88417082c0194cd58b660efc66a50c18d961c8a85fc3a31fe50a6610682989947372c79786730d3607fa608c08519452f6e28684b0869b0d346028c1117b50fc61d583a907e119b6338866d093542f6338866908952bbe0768a7989da066253bcaef14ee166c53c4aef8b42167c57749bd869e0d444de4e5987523a1472c50bb82fe061413850b98bc2387a85bc41111153c660008f2480db013c0364c278d7a1b8c78c83148dd7081414f822a8dcf0834613465f8dce197c37550b585fe0b922d3c5a71965131620784c49c5f00fc1f2805f00fd2ab639b8aac9b4f104c71742338466369a2c2c2370b0942661d28e7c984b14346124f5784ca3d5a1c0c34f0701409e1d28e229f63155c7d8476386121d8a745c09f1d151a1e34390269ccb124473250438ca2426255dc18515753fc602d90429863099c7f844b981f230c2259c4b90965305e7278c16816f00d405b50b38d961032858c62d09e942be04f8e8b1b5542b60bb87eea1571a5c22750a787f200347254de587ca017c12485631a3e37947bd4e459c8a39822a8c05f18f102d62a880b49f63077c2c48fb0a147340c14850878c6e340c53f50638ce219a42274f1588da0f7266bcf1519ad30c62758cd6980f3c94000808c97bf04540a981ca95f338ec06a416d980e30a40b68bde8e4b18c41b8872495670d8c1b781d2956327ac5588ab30e6e2be2559c72f15652be639e8af8984f0dbc7e94bf98e622aaa556c72f0e6a2ab21bfcc27186210d45fc435586aa0dfa830c19f199518ce31982190a5d2c7624c8b1c9c5f1be47175041883e0f72819cebb0edd377602f83df1bba01f2262c445098940be7f4818d0426018c46680949f0b063427c4dc58a3237126bbcd771f091ae637d8f228a5314a42f786b91bfd3ad62098eb4a05b) (ReplayFast.packedGroup 6 0x111c1a980d11a6e23c4228892905d2204447b80e70f221e4c367890719ea1e143d78725099e05cc1be82771179111e0d180ab0276007401780dd124a0b5425488f7069e049c0a242f38276007401782f31dc238ec06e42f3827600740178af881c322ec070813b177624d44ac895d06ea252c055873d075e0eb424e844712ae23dc1a7845101a221b417981ab028a049c4519161097218c449488bd01ca08246794451815604ec00e802f11e2035417488110f221e8c88288a306a30dcc0e08aee81c32eec4ac893506ea252c39e83a9075a112c664869b08aa1c944788929117a0ba4408835104121e4467a80e7114602ce1b9889a815b02b43b9877b17761cf48b880e1016623c2070c13b177624d44ac895d06ea252c39e83af07520eb41d582e910221e4432f88651a6e24a422886670e4a22f41a88a791166349418588bb01c2082467a465f97761cf449a895907520eb40d5845108aa24a4072865e8ef704ec5dd873d08060fec265892509522d423b9c0ad1c7604ec8b691710ef61dcc1f8cfa707e11dce5dd873f122223a4486891f19760ba4408846b10ce1e5c48781ab0ee61df23bdc0ad027645b48b8877b0952248c2dd890c8ef704ec8b68bfa815b02b471d915e816704ec20183fb07520eb48a640ad82762eec39e837508060fec1d783a9075a0eac05984c9099645b44a5895911e2257417480ad10ca34dc49484510cce1c9445e835114f222cc692830b117608243bd80e181c2039c08f81c1114529e61a882e9040a0a8c78f87910f2633d43d780e101ce0df445181a106e629e2059cbbb00620074059917122e63034892508f901e423a059c73d075223c4059844d1249449689288eb015a21a28b9c923016623ba8b8c3a9089945be06e8ee101a945b620183fb07520eb4265868d08a1458e4a7873f12610b561d783ad05aa255a4aec403005e04dc8b1813292b3256439e873712b945368a684caa2d7225c059889c8b630ebc1d4868b0b6215b24a2c031003a25140ff516987520eac2dd83eaa2bf457c5dd446b875a0eac23548918d1a112a446cbbb08060fec1d4801d075a00bc44884cb0e7a22347708e3b0d1a4022874c4030d1a43a28a9cbbb003a00bc06a80dd03923b848a94d6b86c635aa8b3c363052145961d48b94a2c713b44834c3da1d630f2804c0d508a137361d4801d004a0eac579cff92011246e0128dcc8b6f0ebc1d5862f15e516ce2d9894b0b6e24622d9c5b30b62246a49ec93d12ba1ce449c493d8e7e1ccc49e4935926a25543a08938a1bf1a4c86f495992b21ccc4aa5161977624d439e87331e6625628afc73d10a5457603c83ec926b1cf439f893490cb21b439e886488d713a4235515b8b3a22e2463c6c3118d3c7e1748f1ea2b310148abc7eb060a2dd431f48e399fa07f246bc72f10a522f647188d6916722cc45e5151a2a2207a779c031003a3bca8aac01d03f5251667f81f691ff10141fd8cef0d5a1a2c30848bb91fe251a459c8b30e7a22ea47fc9450e7a23fa48dc8fb12361cf448e494b929e252c39e8904a2a724c44a7873b129525464a88733129d0ac618282b0a2a3167c4294f4588063d1427e514f8de6132a8a6c69b08a1452e2d98836a2930ea41d583ed106d451e41b83ab07520faa8a2c031003a00940178fb29f4f00740128fa6a18f021424990c69a830b746a0509380be424a8a1c281011d42ae01f83fd092236a485583c4a237056488d5141810e123c2414ce18a2e338289fc1491ae944f60a4817b0d8d034e26180d309912b4e06c8ad301a9200602082d104d6054c400513b8abe2ed289cccff1de544de01b83b68e3f1c7c7545135814e3e02672c17519c944ce2af85691f0a00f41fa51319c0e2d62897d12119f618da3abc75721e544b62488f80a07b124c7c04f858bfe27d2549c7210c7521d602f821b0b250f6e1f183da8f97149c3e540b18162449a3f5c305056e069a375c5a10dd5198e2f8867d0b4221843fc87f30faa1fac2a4866310e9238e473873d11c50206122803d0102322c18081f694d3021c02d903c8fcb12547c247a9860e0d8c5c882e501e213f23c1c69715250ac61b182b10741197e17680ad0d021f92163c65f0eea0b1a3bec0e514d11d8e345876284570bc42938685058e1e443ca87d70faa1e344a985490456320a164c77d0591051620481450f061ea2895ce4f07c144a68598ac48f13049c3c44d939b26025a893c2ed10212fde2548bf6a24b02cc05788629d9f1a14767421984320b92891c5b307d5448631b82190c75360620885690c2935662988593075e00ca330c5e10c8218da2a7c43f088e3602284c0ff0a11152e2a586610a9d342e1398e36950f35641068d0a95072a0c543511f8826231c6c88c109f171bec168826b1f1544761358612a1cf1c14873479d84d61e72873cfbb1c92439a88dc2d10036445288cc6f10e02223c2b48441131e44527e1cae315ca1cf45544da78a363f0a4d9cda70c9a26ca88bc67306320d12749ca0f141a1cf44ef476b8c5a1daa6e2ccb111823cf2576c3991b8926ce4d98ebc95d710f46c88e92955f2bac576873d155d2a5e2c48eaa952b364421e8d6f0edd067616e82d903392a4e1df8cdc8bfb17f4305840c950b0b6416e81bd025a0662541ca93150a1cbc5414a938e6e1ccc5494a87952e2a1c39e8a94a173))) (q (ReplayFast.packedGroup 6 0x2b41d783a903d61a442ff914b0ad907ae15b82f9108605cc42980d707520eac42388370b420acc413832103d621242d583ea86430acc413817310a6035c42380ad0fc21e3c375833710450ace15b817310a6035c42385a10cf202b4159836306660a6441588130d0e341435242f9977602b439a8853109e088c2dd8836856f02b414bc75b109d035e40f80d7109e02b415b875b106e16fc32d40d7903e02b41d783ab109e34943ad8af722b22eec429829701ae231a14bc85b1f3e1cd468a891b1085035e05686950d2200c400e833703fd02b606b884f015a0074012914900fa0a5c2dd885285931a3c0fe40d7815a0074012914900fa213c1d483ab22460fac2cc85ab0592035c39688570cea217c3fc878d05f2452403588471dea2122164c0ad103d0a660e48c90816319ec05842979b9a02b6056884e82cf0b74171825281630bbc16440ada28e02b442b816701621d4442d4167815a215c05886470e5a0a5c1b085b50b320ebc1d58d2506421adc0b382991092211c41381eb0c421f6c388416790ae02c4326832102cd0a5e05683050b6a16f42cc83af0756349406b872d0eca1d4442d8297128e25544a088f91272186c3f887d71a9207ac36087f511ce134445386e712550a5e2cc85bd0b6a02b418280d70eca1d4442d872d0d6e0ebc1d58d2500620074012802f1092214c423882f1f660d6c30d87f10fae35240f58713052e209c268881b0dce20f20b3c0c122c902b62de8599015a07a441988571056221442940ad8b6a16f42cc83af07563494056872d10ae212442988471066208c33a82f50be2149c0b386a086430c84197824f22910cbe289824106430ea400e80250756215c058884f0ca62bca179c3af07560814103882718d62122178c0ed22250bb6203890a85d3026454342d782ae369a16ac2691f6d0ad628a87ac852f1cc443e428d8ac63622119c4111d81018e031823284ef0a342c242238d121d5a101c42509e106fe1b3829681631b5c05841a384461e6a030c06300c1051616e9070824f00d46d0401183420042070c6970781035e42b80b1977603840588031003a009401788530e763eca058c0ad0162213c06b83070a46049c15a81a721aa0d947a24127909e035c41b83ab1e6200c41d4912322a9035e41b884f015a02c41d4801d004a0eac06b87eb22b903860d1884e816302b413b840307f606fc07081c7099602c406bc14510b502c61c381c7005e03840e48403038604cc184802508d603f417282031a2620bc71d802f003a035c20181330162225c431887711d6049c0578bf6816300bc20181330162449416a84a910d2227417680e3224e0d6464242d596ce049c40d40b190fe21bc42e835905da038c64280b0837f0e1c13b801d005e0b5416b8335065e45bc19a827721d200bc1908403026e0ba4018801d004a45140df84bf10f506fe2538b67097e2d4489281bf22d6049c47942e988060fec0ab84c885af09dc16b833112890b5e13b82d71c760d2216bc31f12890b5613b82d504ee100c1fd8321066a0cbc264915321d20bc416b82f3005e100c09b893111de23d4174888885e7007401281bf1dfe170403c42f18612459487988ff0d1622248b9893f124230042a08c0285d3248c688889e85af0ea41d583ed12310b5671d8944815b02b44194277815a20cc5dd88530e760514018801d004a00bc7d98bbb0e760b5409d81a1080600bc0e181c90266206c42d881305ae09dc41742d781c60d9c42786bd06b2351c3c487a7099e0b5c8268ac90c622124104882685ab45140e3881684ef0d9c6894145828a215c46b8bba828b38ec5dd81a304ee0514018801d0d5e246469d81fc84ef253c3988930834705141848031003a423a0a2c0ad120a45a447d40ad977602b4384873312b225448b4891c815b02b442b40e1875200741d6802f1dc21a3473880e106064022059c59d040e3b3a056cbbb0e7e457c05980ad127a458c3928667100a0b52056c0b3015a457c13b8145034645a42db891f08d61c9433386b50d9e33a440288b5121a244c433890f11e6245417882070cfe039420c834f1919068e0a28bbb075e0eac4a88923127e11ac635867f1232249c4a18d3b0832456c2938e3b11de3c7c3c887950eee1f5436c8548828b2eec1ba83af075a0eac67f868b0b4a33a40a28951124622e4435894308d6255c33f82f1040e249c47a80e5069e33d43c88d2f11de16cc67e40b3815a457c5dd81a305d209dc17980b312a245a448f40b3880a0eac2358f3301661ad41be83510b4a051431c437d87e245a42d788a086a3187448c88b5121a244c487862d0cfe10643dd891485e734ec48f80b30cce201448c42e997761cfc17442d585e60b520d1d15f17761cfc0d182e9a2c6203c1a882d585d224b40a2c14505a90d465dd916305e716ec48842e98a6e00c400e88e284ef0ea41d6868d01c2223422541a3834609da16accff1de509de8af8bbb12a2237c44f846b124e039c48c8d3b117238ec178820514da23ba0d1d15f02e745a441b41458c0616c2070c3a9075a12f444840ad97761cf41ba801d005e04ec05680ab05e6252c49a895902e603544368e3501ae0b540d588f7069e0514451837309da2b24070414587520eb40938145093a112a0b9c13b17760bcc49a895912ba0dd44a580ab0e7a0eac1a888a30346) (q (ReplayFast.packedGroup 6 0x6347c68b551e9e1e2c587902d04da173c31282631912004c34382ab054e3d04002800f093e02cc05e403196ee2ec405c83a5006201142b18bb900224074162832516062d7c1f480590492063424a8f7b00fe40b469b8576864b2ddc00883250ac6011437b83e91ede01641248f7b00fe0ff421680ff1a6e156c0c6902d0aef13f413690388ab702ec5a243258bda3a0c067c08500b2033a162c3a5203a00443c58f670aea0b148178b44858b00441628f8d16bd0b16267827504c6322400982ab19060aa433e847908ee202c19240318bda0e9425885cf0d22004480e8b61031a3e341628b4b0f162c14816826d0c4a15dc5c190eb1912004c15580310d0d12c65cf80c1192e0a740418b1281771a1c00280ba81730e945d8855b0cfe02e45e88b0f0bb63acc7848b6a817301145bb850d010a158c3898bd5162214ac1f4805904922e3c7bd807f019e10b407f8b570286143c0db84ad096202e423c80ac8e27143471c888f162610b429590250def40bc57f467f8ab62ddc035804f1c7a19fc376cbcf1cf62d5233fc04f1c7a2edc2b18b4f111e1124220841104d644647eb455b96ee2ec41d286ed0cfe2e7c5ce8b9b160a14ac89d803d0492176c7598b61031a40b4135855b03f612946bf82d303be233482d467f97620e9433f8e0722761bdc5e88b550bb63acc388cf8d16d51bde5dc852b1772381c04283a50dee2bf45a4803d00b209242ad826b219a35fc16582d303f638342ed82751cde075c759825f168a0c4c82d46f7874a3e34168855b0dd62bfa376c4cf074a013c71e8103173e2d2c7c68b610dd7176c75944e582ba1c2427246e989c6173482246e7918a2d52362c29d01051b0604285a5176d197e32f8b088a2314442838bcc8d7b1ddc3fe86e88d6b2f4471c8b9e8d5f1a445ea46a181822fba081c03702051a4629580c08cff325c33f80c080db013c01b83d300da04147b883b707a21a0c3dc45f18be213f2346c0fb09f91a2e1d28106883310647648e2680630a9c002800f093e00c405e468784ea3a6233fc52b1651177e2ef83f88107013c01b806d1ece01bc04183b68cf700dc0368f710f423d5233cc04f006e38641db8d9907a5197e5ca8e39176918ae5bb850d0bc20ec41f689ef0a3e149438b86430c6e15bc7b38b088c430ac453d83a08c37328420645fd8c8a09a43788ede8be31c5c2928f6a8b9309ac88c8618803b007453445c7803a431a2e0c01d0bf916f600e91288b6f00746f545b5803a3f322d9c01d21dd03ee00e80fa81d70074075420b803a082a107c01d041d16c600e8c108b5f007472345ab803a3c822d4c01d1d59169600e8d50816b007405a4597803a397a2c2c01d1c4915b600e86c48a93007476d4515803a2b12289c01d1d4d13c600e8c9a89df007431544bd803a13ba221c01d18d9103600e840c83c300740f04033803a00ca067c01d07d200fc124807f0ac63dec06587b5019e1124220811101a207740ef85970b8e172432c87610ea6445c1724301803a00fc1f48563049212f47788f7b1916007c79f80d1060203aa039c0851d3e322415584730a6e1b5c79e844300e512fe38b851e897b0fa463c44b985360b8c03a8f888967309461144a984d63d82253c2d10ab511ae0528f80887f3bec21f8e1488bb090404c82670c9e157c6fb82bd094a320222ac52509ed1146298863e88970154046826d194a13340ae856f026604d431e80a712ad111e3268e0a878f10a47c043c5803a34342078085078e0f142ac84b308862baa20cc04f011a40ec7b34405874a3d9c1db83b51932149c2a289531d3e1f643ef841b1dee35a43f387c501ca2952201ce6f1b250fee1338e291862193c121828b1cd50fc601b806b076e3d9c1f68d9882e305c423b87870f8211721e0c4891bdd0ebe293854d1ed10eb61db83b50d0615ea081c3b7076a3d9c34185270a923bdc6b487d101ca040a1d5c15d031a37b460242f7a22a0d446e1427d809202340458f171c7e09fc13e80e305ed0ea635f8dfe86fb077c0ff435b83f607e40ef869b0ce50d6600e809f008600ca1a8c2110b5233ea1a7c6b10ee10cde3588766866b178c70f90bc865f10942138e5315e10c8634b8d7c85f32e1c5db821b91c22cda05fc7330e6e289205cc0bf000602e210ac01d042a086c01942f3803a29fc859872685d71dac3b842b780ca3b8c136901907c10ace5458a890b3a296a14bc3990ee108c601b8e3e845744441da41eb841a18e20dfcbbf1c0e2d520b9c67914cd035e60f810517f902b63408f1f0eea1b8a018c2eb1d9d00be68a863a804b0a846918c66803b213c0b9801d004a20da00ec1eb0039009642783a907560fac1f6806b0b7e16640128853107600bc40f867900620bcc1518230806302b442788c70d2a1d1c38483a907560fac2d585bf0b32448c01288d311b6236411588ae805f009415989a11775009606b8832803b00c4017801d004a3ecc0df829717760ace05683af075a1bb214bc0d7106602b439c88c710b506fe06b8833015a1bdc3448bbb0e82214a06bc0ad052e02b406b8693118e216c17c81bf108507ae05683a9075a437a0dfc0ad07520eb486f80d781ae20ea081cce318e9035e06b80ad03d606fc427861d015a1b0c10f83af075a18b433988490d221a2434a9151108e214c415895302063b9a0f5c85b109e) (ReplayFast.packedGroup 6 0x163c83c903e8b1f431459f45739b763b5402a8afa88b32ed404c8458888f2ed422385731b76002c02a8687166115ce5c78c9f167d111e5da80850cae0f3476a8447007a016447287cd0b1e16546608215205a19c41718ffd02ee02a222ccdbb1daa011c5888ebf1c5a2c32223cb03202e2c42081c43d111d02e65dc80b901d33a5459b40b9977215cc5bb80e90476166405c85ed088e11640818b9488b308ec223888f010a2ecc2449032888f111c03583cd07da2e1c5ca86790c9a1162223c55f111e2e1c75d844708b11ba600c8f3a8ae72ee45bb80e9017219ec11d8ef708ae2ecc26ac18309a22e1a180c5e5060113462ed8275204e189c239870909f906e62f18eaa81d302e45da8ed5177102e65bb80e901722c24719809900b22ed46f881b917662ee45c3845997761c2c1e7c5db205106e64d981b91a9d02e605c84d5161102e62f680b917620f3c1248ffd0cf644c422c43cf88ea409c5e840b9962602e458540e996ee03a426883cf09ab38cc5d943cf96262c342b98c3308ae0f3a268c0e90b320f3458480990dd21c94267849d0bda2ddc50b865b0e5a146c37c8a0914361c4c50e84d109aa280c74089908e2738043a8874d13b2278c1c08a1881d32ddc38980e91c6602645e58101171503a65898b0d0ae636ec023895b04da03a2392c57317711c4e1d2865e8dd300f4135889482c7141c24081630dd239f210ac2151ab1095e12b82ac8e2311e42ef46f788222cdc5d980850b6238cc2d790b908e62ddc5b28f370a1a04fc880465f8cbe2ee2376c4fd080e18fa365cb1301322d02362cd5502ba32922f8cefb08ae32940ae85f08d6b190c7ac46af966e341c5dc467f891202146838ea1186629f433f840c8d372d0c6e38b2c8cff11bc3658d348cf70e9432fcff3176117be63b8cea8ba70c4c09a45d1972a0fa4584438987123382222c4451e4d16fe34d844e8aef197c5db455b9bd235921e2c3c507960fca2a6c52113dd0f2e68685530ac62a541e5452988ae0f0226bc0a504e112c62868b76894f17840678619081a0cfc3808491131e07fa250cd7b1ff110662f086451c4d10162a08405076510262508ea4880b17547638e9e875b14045f5435787fa1c840c284fc8603124c20640b381663d9a041c26b22364244007c1591c91000e0018083001d085e3258ed681070c045da400f80062ec40078083176904a61358ed88107020c324812918f609b41249082810704a4044808305f104a610b825906ae2ccc0948b3086af17b4195c0c11729096604c8b36842f085c59f8c971739085e2538213972a02ee7038b4e80072ddc001805501762c3c6a18eb71c9605745b58bc7092a38f46ce8b5481772c245bb8bb100063d9c6a1815d001e02ec2b183b10a1a1874109851f04b2282a109cef708ae3d9c1ab8418817701547268213160a2bfc7038ca51c962bf40ae80bb1619084e02a8d431c9605740b2816918f63bdc7b38e3d041219ec5b08b9901762d2a041c5e10c82389a001cbb1001e18741d28b7700062cf4587804f1c7a2d540418b9b075a2f3c2ea8dbf1d661c445e34083810617b405e4003966e2ddc0078bb1042e000c2b183a50426090c14584050ade3d9c2ea8e9f1b7e3acc2398b0d15fe06348008097004235ec1958132880b0a2c12186490ac64212109c00f1762085c1d28405160617541318eb31b7e379c57f8b0d162a35d41098647065626d2202c00f07f72ec45c3861d075d0d5e2b183b10c3a191c292825993de281c2dd85bf0a4e28344ce86770a9a254a001c25915f62ccc0278e3d1ad22cac00180ff20362cb212cc3a504b22c1470385d515fa3acc6df8e9c84b317b430e83a5009e38f405e8b4b0baa3acc6df8b611f1a2e6210bcb37001e085c1fd8bb6842f2ddc5d8850d001e085c5db80850bc2190444786d11c3e10b436b910e842f085c0608b9c842f003c5d882170c562c1210bc00f16ee2ec430e80831729057e70f8d630da1016e011805b042e07da094c3a51d3e11dc23c85d51d66322415582630a8a127c1da800500023be412c83d306ae10243e587a6800714341d2813f08f63acc812868b095e17442e985ef076e000400183d10252057c82743af874a3a7c2ea8c890556098c370849f1ece3dc41d74207806e1012067c4930bd21032041c04f010600dc7b88f67076e01bc2198e0e801f003c59b8e95177102ee24a8d9c801f0e945bb800f1762081c25884d70a5214ac7f980450bda2f1c5c58b0d0ac60fa402c80cf04923dec68f8b53085a03fc05d45298bda14345e88bcb1626158c23a83e90132033c7bd8b59085a050c25644d789620e94035804f1c7a2ee42e7901d1b7e01142868085178e2d4c5b48563013e147c70b8b1d203627bc5058441089219cc7a185bf00c23832258c5ed074a12c43488b99064b11d478542079762003c10383b1064a116405c8bc7179238e4586445997aa1ad45894325840e2ddc5d8850d001e0e94035804f1dee38f45d98459064a1bb21d6d13b1ce50c965db856308ea223c216851f0956281c2948dbe840f2ec400782c5040e2ee405c8b99178e2c3470384a716a5081e0078bb1074a2ee47f98206858b1abc5ce420782062e6205ec6c5018102e623a9026816700dc64c8207075900c613a8e9f09ae320a007c3a516ee02e45d8803117a2004480e8b8d16d6))))) (q (q (q (ReplayFast.packedGroup 6 0x343402281070a92179c10b82578a6e2a5479e421781ce32245db41078b32039c001840f01d2041c0ed8b331e4a15040008a1307a214a432e41db81ce0caa083c0e70006103c0748537020e322459841078a6e03046448b8281cf000c073810682cb00a404d81f681cf166407380550006104c00983cd1c96059432287e91bf23cb42b385570dde085c0ed8d911f0210fc5a942178b4a0fac48b41658026039c02a8e4b02ca37f45c541db8a6e15a481a8b9882cb166400183cd0b4a20d42f080310ad20faa083d13b0bc200c2073c0030bc2104c59b85b1016712342458f81006309ac8484003806201541e680130342000c6dd8bb90062015400981a11c9602cc5de8ca502c2041c5b340b3879a004c0d08003006213342b88efb00aa022c0b280b31c960e940738bc90e22175474f825708ee323a073c0e70026068401884cd0ade3bec22b8c7b04da015440380b3074a085c2f88525092a3c1c2ea8b6c81cf004c0d08031100e015472580e716be2e2c083c4950be1039e6fe8030816700c4073841900632cdc5d883cd0026068400180311daa2ee400983cd0342000c7b3859900d60fcc28680b3077615bc14580130342143410b852513dd02ce00983cd0342000c7b3856f0b3201ac3c5850d074a43e428f85250e2e041c0598b4e820f178432186368063004c0d08031020e042e29586ca820f2e1c1e680130342000c0808bb8806300c408583a5020d042e0858031074a076c04c825b1621076e085803103b5096e74f847b1d05076e1e680130342000c1d280b38a1a2e1c059842d204a3e345b2410b858200c41d28b090216041e5db81071765042e1e680130342000c5c38013021610b42869025176e2d3c5b28143031a12b45ed902d07ee11dc23c86e11912098c13685390552096c33283771ba5042e00983a50167133c30e8bb70e223a7c2ea8c8904c60aac23b847b04ae379c29c8225093e1ddc3f38b6517761fc440487170d461c3c3f28adb0ebe2b72018c0130a1a02142f080311c3e223c2b48473085a12ac36b826b1fc100c61608b95079a004c0d080030b320fac181862b00b2352c0188b870342147c2cc83eb0a1a2af432186b304d60b4455f8f89016610b485e83b30b26166c50440b39c2e2ecc5b28bbb027e407a018cb87060617b400983cd0342000c00980b30a1a0e9401885dd03b500c638880ab1f1a2d9409f902508f63acc257842f0062042a181c5e1010a084c0228e1f111e1084227826b1be509fe38e8d8484af1b8429f85f2821719943bb87810ffa042c37141db83b615c429d83a682170dec28781b301c6042a112c22506f20ab20afc47f0bbd02e613586b48167150c21983b2806308941bc8256802700c4009815f16ee329477d815d08ae36545d94031976202cc05c801396ee004c018815f0c3a1abc5d940b9874a31ec6528efb04fe02e20afc0b3074a057c1818b3682bf02cc2ea815f16ee3f9c84c8b6486073a7c65284d91df5057e059868b176102ce0598bb70062106400940b3802600c45db826701ee2cda018cb871bfa00c42f683af00dd00c618183af01d200c4009815f0826178430e85990aa6157c32086110dde1bfc88f80b31665057e1d7815e87d334340228f3d1d563ae21d7c0e70062103c0228013079a0c0c0358b37010a0f12181c01316ee2cdc7188b088063039c018406f86562cda018c031002618745bb8bb1166e2e54718806f1611057e0098b77176a2cdc5ca8e311fea2c22018c03102be08ce4708b868063004c0188bb704d608ca0afc3030062004c0af859907f5057e0098553176e2cdc2f08641111e02140af4303970e0ebc4708302875f00c42cc83b10aed0c0e0188b3709a22c22018c03117622e1c1e6806b07e6037c5db80130c3a0ebc1e6806b07e6037c5db82270a6601c407f83a5169e175480d81719d662d92018c03101cf37f45c3403180262ddc073817100622cc47188b0280632ddc00980e7074a00c471885d504c636fc6f38eb30d362cea018c03115f505c61e68b77002605c4157cb3f1c622c420b8c5e10822037c2b4888f07e610b40b886d702ef09ac30c41718dee052e280906c81d31a845ce40318baa3a7c13180311bce11cc6b68b1480df00dc02783a50e223dc41db83d300de10cc21787ba81cf2ce47188b0a8173039c2ea8e9f1d6636fc0b84013977202e45bb8447002603a41d283cd01320abc5db85cf02960fb47858b091dee115c6198bb3074a39f426c8b6502ee262a0a5c5cf074a0f341d886bb081e19fc2e88a571dee39f45b28e9f02ee052c7008dbc855f026404283a5079a2edc157841507d20fb477b857313ea115c0c18fdb1e16194c14384730b7a13f2157c563008a090c04c808507d23d9c2b785731d7e3f6c75080211af63cfc14382af0b8a0c0c2da43e9874a2c2c80e867b15fe44fc5864031961636fc5864013888e02e45bb8013166e327c5c3401381822e5400986bb07d22e1c5db83a51612295c0188ef68027116406083a500262e5c5c1901d16c2098c7748ff3062644f45cc401389a211641d280130ae63bdc22b84d48ae719ec5d940138b9e2c2c581901d15fe05dc0a4801304c609d423985d304b511660608bc1171e2e7422c8b1109a30fa480644599dee115c22c818309a111661d28ff31791111e05c8b77176a111c22c85730482) (q (ReplayFast.packedGroup 6 0x27474781111fda03f2294c1bb0585143e7098132899b090426644ff860e01e227dcfff01f913ce01481f681ab010410e80d507ea01a408744f195ce2b8c39b8aa889ab010456684d489bf18dc1ea84fc843b0104010802d013a42940fb82cf05ca0a1410e42bf84ce0afa26cc2e51c9e3a3c1ee8ff107e913560208f111dd607e406e824119b210c2268c4b30585133601e906e89833ffc1ee44b7974244dc58a44b3847e393c22140a38c8a099c00c802d0146029c0fb81ff1f0208fc85282850e3d12563228289092912be7a68f871ab906ce257910b076606cc60c44af83662dea256c09f008242bc06e44959d520d9c15d42bf8c8a0a247548367057d121e7e984799c9e0f7207bc26701ed116663084b288971c0430c44478e5e3a2221fc7010ce510e60c2872109f510c61fa83dc883b339c2808992883318bc6ab441586e63b72204c72d0a390ffe7098e5287f713a429043f189e60f821e9c45709bd0f462c68090879730b44038c08878b2f9c6078d0b18850eee76882e4875f33ec31e405b848200f402d907e87532acc14843a78cfa1eca1d2cfd5200d0dee2db82e486f3365c052803286ef0e6428e432b8c861bec57642c184d63f62156c2c10559051e01e81151c0a051c6ea81791b550c0e2f0855f00610bde1358083005a4042162c1851acd0b0620886d1111e15b46e740cf819e186a156ce1f0da2130444742ab87de19144fa42a98a620bda137c26b05a2363a12dca83054a2ad45fc8ab684af028404f849a844b19b420642178e923b72103d0a30c71076e0838a7e831b0fbc4cd406183be010404280611c1a07f410780c5018e10220b1c4290151057e21a8b4e821716c42e3912c820f0b7c67d8d028027011444784110bc237cc00941018bc209ac6c040e984d6366a037c087013e011413282d100de38342ac8eea81cf1b3427d40bd84ca422a041c2d102a63c42037cb1d1b9e385a02bc88f0892110471584110ad2172202acb1d1b9d01460a9911505a20454828404f94a628ea009c44f084216c2001c0031d2a015a001cb370006013c02a8012800701440018013079a01bc25b8e6d0f7a2c22037cb87176a01bc80b805680df01445db800300c7040c2b48d0d0f39014659b804f0026068402885ed00c62e7c295806e80c717b4027801303421a44060810b195602f2028cb95009e004c02a804f0026068416280510abe000c041855f0b32000c031803080a3015c0288bb480e71c1488e406d88263582031c5cd00ae2d3c5c380391d2e09d4813830f076e10e421886270aea0ea202bc04f177101560d0852b177101460808b86809f004c028805502be0144001804f1a1a041a028c003009e103c022805700a22cda02bc00301ce015c0278063081e01141d283cd167a02140368099078901b602280731719018e2078045167e2f3c028c0850795013e0288013009e01540af404f80a2015c001801300c6058c0368b3317362e6404c85530baa2c14027909916c238f40c68b4a80db058c1e6806d0c92090c1f882c1166d01b6031816300ae433c0ed406380ae039c001849d00262cfc0748b9d013201b45884051840e039c03180030d8a2edc02a8489099e015c00983a5011a3dac13684ff194a329c0288efb099a057422b856f0dda1c245da86490486389c2e683f9042e2d8412186490aa632940ae908902a215842254217800612745dd821706ea41d210bc41d0e861b7436c879f090e1efc3e58c750765081e073806301120be2031c06302c62cdc04c81d903b7015c30e8b9b040e2c3a0ecc28b0c9209dc1219075071e0e14201418d9cea385c58e8ca882c7076c59b406381ce000c3608b3e80af004c02b805500c6057e7258bb280c7000c0318d0d00ae041e0098ca51df6058422b8b650912103c04384f11aee3d72031c05700aa039c001801300c6041c6528e4b02ba05845cc8b6908b6354c5a941079c962f22031c01301ce166402b80030d8a0f345db83eb00c601541e9856f194a0574046826d1df6115c37687210e3a058413281071aa605641688b61063a17542a08f650691041e5a7845b1729018e32e89f480af2cdc02b80990516018c0838003079a39b40018d0d010a004c1d283cd031a3d9c3c5856f16a6058c0af8b44831b34340428afd161a23140af8afe820f039c04c8107031a3fd45ca418d800602640ec818d02b208945824107973a3fd458840638006018c02b8099079a021420780450789018e001848900ae0264042821703b206340ac8e7500c60ffc2f485e70a9e453a031c09903b20634168800302b20a2c0838265044a2c147b3856f0c7e018c38e872108060c741c78340844b0b44020828b0a820ecc21680dd004232da0ecc01308b61e2c582418d969632ac57e4107831a054404b802119b5015e59b80e7020e000c02b8225171e2e2c6868085074a0f340af81d8844b015c042821704c6000c6868045074a08942398e9e844b1dbc2e685e704ae17d210bc0e7176d057e24781510ede179c6b78a95014e10ac740813280af039c060810701d22e6400980e701822e0c001849d074a30f474f8c8902be0aac112847d0a7214fc3f386e506f63d4c156826f0b3a015c1e941078006166407383cd020e085c59f8b31191214dc2a08b330556011479e86d71aee212c69c865c842f2e1c001808503b6) (ReplayFast.packedGroup 6 0x26744d88a0f0cc62832096c02f0c021914208826b03f204b4182853904a5069650389d3141a28242cd87ce825b00bc300826b03f2190c1a583430626241c0d2812d0a4106962f0802f0c8a180413581f90c860d0c483834f05b60d2c6678f631dd603140d2815b0aea3f4461a8ff708b215ca1a7cf6302ce094c638820d0c7d04b60a4802f0c86333c06280bf02590696135834b029200bc30081f91dd6104420c9060825b2f145b8812b16b5038628583ba805f031420883fd080209ac7d885e10c2600bc16581f103ce07d4096831f066235ac7278033034a0d3c1868b5d0cde038428e8486894744dc581448789462f1450583bb0a0a2c8c4d1822718bd0eee2828c36869f35ac727839716ba19bc4848430834b178489086d508d60b92096c26b0c2600bc0fa81e7059614dc2088401025a0694186c7150e323e047278033014a109c1dd41a584d61044309802f19fa14740d2430b9346121c4da41a58a6e12dc6278fc2825b04b43478768825b33f409640d5a1ba2dc2017c26b0c2614dc2f080c5082200bc06a86c11ec607ac1a58343061a0c2c09689070ee22a140d24299854227220d2c3f5089a262c4ed89d113ee259c0d289ec825b1da41b640d5818a09ac30985e10822006406a812d1ad60a6419b83930e2a3e041fa834e890f0a7c4e4434f9c9e01a424382e5023a1b1219bc5210b790a6609680d50532147c1c9826b0c26159c19b42998a4219e422c8a0a825b00bc06a826b0032031430985670bc210441fe834b0686056c18b812d06361fbc7c08561120e0a6428f834e85331fbc16d8207089a15b421540d584d6006401785e1082203541c3839107320a644838349038e16f66278a0a8533448417286ed03860a642de46ed87ea1b3a33cc67914151b9650f8a230e5e2882367cc4f1579035620883f504d60d2c0a483430c26159c2f680d518de06843b486b105ce27e44fd89db13a21a043d940d580d209ac1a1802f0bc2104448380d50c750db655884b681ab09ac1a18369069603547bf829081ab09ac309853701a909be5738ae50e662aa2017c26b0c261784062840104de08fc1b682bf0966429472780a3014a03cc0ad8f8101220d241a586cf005d0db6137823f04d6184c0f281f30bc2104420082890c760fd41424289872a0d0c1b686cf07490a1614482851c9e03ec1ee467994461cc451043a5872a0e92137c41107ea09ac00c84950c26159c0628fb120960b0c28f838f072e121c627819d0a1e04f451f419d82b60c8c82d40d5989e32c47e184b6818b10441fe840104d60b440ce80c50c8a180430281292022059c7b181dd05ca334c1828d8f0d4e0d0a062c0d502a60b44208826b1f62031438086f10c1604a477586730862107c663826e818b10441fa826b0c261784168806909aa03146b586c11b86008c1ee86791e9a0c1c07882e48cf309ac2f084110c26135406286c11b86008c1ee85671ffd031606a815308020ff4208819d04d6184c26a806905a20d0c06281671ec622a40cc86790042028478a467988021784221851f0ee2241c33c8636818b0b44135834301aa054c20083fd0822067430984d500d217840628dc300460f7406d8eed01e20f4428f8771120e211431d40db8ace01042088fff01b51356034856700821044200826b057e08742598dc300460f74161838f090e0b9407884fb01b50356168826b09aa0d241a5836101aa191430081292022059c1828e5c81ab09ac16884d5069210041fe8411033a01047d885e10c2603542b39121110602844ab44d585a2104413587010c16404426a802d098103562f082d104d6184c1a5856701aa1b0436c40d584d60b441a5834906c2010406a838f01ee065c26c419d85a2010480d809f029a367470b8e8b11060fd47f68cd9090e36b47a3819c85df25c44c2895f12f225ec17787788b7332e402f85b900f10f1e02f803d00660f1c72941638b2e058c72946e380be00f403f83dd03ca03ec13846e1807a2b4a25fc771097e1da236ec8210056207414f88248db30064260c04101ba0fd4788806919a607dc01184c08d8b119c07e40c5818a006600c90368d833d8c18281ea8b83028406e83f5084220d42e046bb8e5e2b9a1ffc08707fd1ad603b8c651e09024e0488f75012512f602f862d097a0f82357c9e5143e1cdc51146a39442287c39e89e48cf30f64269c4d30cf118ae31589a68d4326ac39e89b88d370dbc661448780d2121a348c41120b91a2e00b802903f51a1e07a80328cff142c2828bbc8cf70dbc8184679989e033462a4665841215ea315c9970702266205fc9eb017e27a44f345f58396174c18f84930ce517c65488a8f0e7a2a022efca5f14c229cc1c08a748833106465b45dd80be1772117ca351496292452689ff045e28e22eec62d195e0f822e9c46309220f8431684fc8ba323b405689368927124c58045c9989e03322dec5eb0a3916d631683f08b2b27e44fb872f13f5163e51589868b1b0104043809f110641a22bbcaaf155a2ba43998aaa81273b8c049862f1bf515d684089ea8ae7277c4e182a1136115c620e8a0a8adb0f544fa4561a2420a4431d45598ee21c5437a454f83c607a401984010c2915260d4863a8a7f0b9429cc3f500d107ae0b381eb04a514ae02f80410a5514ce1b7872109bd0dbe1b9836f0c7507ae63881ea8a57))) (q (ReplayFast.packedGroup 6 0x7ac27e83dd12ae008421541eb89d203d431b83d908850626011826b1f6217840c481eb0c2a186438086f10ce60e9e231849109ee3d2427a801f0b6907ae13581890d7200bc01181eb074e11e421883a106ca0d1c6b34431804600bc0c481eb074e10c423cc5ff021616bc13585e107220c145f2834709f23d2431886dc874f159c1358fb10bc21b0430b80cf066644cc27941eb8046062413586b9005e0e9c0f585ff021615a42f083471e9211e40cd882110620b7c6b38c351a5a34aa218c569068e0b1423c41eb9f6207aa1d3cfb10bc20b6c16c810b03d617fc1428347892240f2142cf49033620844188257852234ac61a41eb8ace17840cac84b019d0626017802307fa095c05c83a70312063c1d083651acd063e18282c083130e9c12b802f004610441fe826b031218140ca84791ec6359c094818f06d6056c1a3419585ba0b641658eeb1fba18bc3168ee3131a3f440ca4189805e0e9c135825700460ff47d885e10c261c04378867308c63b4427b836f084a07ac172812903120a12212c02304ae09ac30987011f621bc43398463082210921d3c257004610441fe84310c0a0b1423c8391074d11e6727844b09ee16d427a444b88d214fa1d3c1a104d617b417382c10596332c77585b507ea27ec4fc89f1074e276a21cccfd199e07e2218c257004610441fe826b1f62184c38086f10ce6118c76884f7087205fc172842585963bac218437b9416287c3a089e4857f278450a8a06850b04f40ad898284af180434840ab8596079c0fa837a814718041fe85e12242263431d8eb11a5900be0118fb10bc21fa40558023005e19143f4826b1f62028c05c861320f61c04378867308c61494062c35701630fd423c40a3880200bc30580b121c60afc322826b058613440f8821d0696028c0ad40b18fd2191413583f501623aa415e81f1051102c61ca864504d60b0c7ab81f303ca0a12017c0230bc21fa47d8802f015717f46fc8f810ace118c067801f086100be01182bf0c8a1fa41358fb1005e184c83d87010de2393c3398463086100be01182bf08021784322826b1f62159c055838f005e02c438e8673226a118c259912b0c6a0af2058d12121362632017c0230c8a00bc3f480b107ea1352058c13d02b625da055c2bf07fa1004322826b058613440f981e5214a03cc07d84f6805f0ff4322826b1f6200bc309907b0e021bc433984631da213dc21c8db2805f1784322826b1f62159c305802f227a356c18d9134805f0ff40179121131a13d41b78f571fa500be1ca87210e3a0a2418e867303e20d1c231852909ed008e135802f0d7214740114067806e00e457e40238896019c135802f0d72178401186190de20ccc5ae84c103f1008e225806704d600bc35c8fb10bc215a42b380ab0de244cc2ff833316ba1b040fb86370ce6008c014832f086102ae135802f0d72019c2b390f30ad2112c21285e1093602ac0628e5321e202c412b813d05a21b64260c305069d095e2c78458816343c4879861d12fa12dc09e831f0da6095c26040ab8936112c135802f0d72019c2b390f3084a1874191833102b602ac0588e5321e2313c25bca11141a26c44eb8a0f019a19d47448c348163214424c80b110510316013883f102a031416884c08937019c1c3826b005e1ae42b390f30ad214dc25b849905e6172224cc75510a9112e033802f1f6219143f485fd1bf23cb41ca856722660ce419983ff0ce6170486b406784d600bc35c851d00cd10a6152829f137d05b631589a481c303840b684e3185103865c48e071691019e0178429084a09ac2f080e1089618643788067002f178413586190d723d2400b8029222a07fc06a8fbc889709ac017842501c21ae42b48537096d10961358fb10bc2021c72984970932384c7c0844a81c310a4135802f0d72178407086190e021bc41fd84dd1ca6019e24d84250842223c1fa80668d43360c8408fc70e82289a033c3dd1dd6019c6bd82cb1ec6305a26ec017005233340fd8f631db90386214826b005e1ae42f085690d421bc42ff84dd1f02394c212908721fa17fc13585e101c233bc16c86d59f9e1582070c6af1dba18d47b1830b01c2282a350c56907ea15b64fc89ef0e7e276a26ec1ad1201066e00b80292272066a214c26b005e1ae428e802f1bf214dc13586b90fd212dc26e8645005e37e42fe8f811202394c21484d083df07bc52344d18c8a09ac15f84d089bb00bc6fc856704d61ae435541ef949e1d0451e402f805e1bec28e81ee88330ff46bf8d7b0856221c1ee43fb99fa35140fc41ef805e181437d85bc825b2b7c5738ae314622a6c26e8460818b19fc06a402f882209ac01786430c8a180409682cb03de0314316836716ba15b4895866f02ce11b2062c5e1005e191409681ef063e0cc43218cfd0596180406283fd04d60d3c6bf81370a3a18742e48c3501aa25b44c3898912fe25cc33e8e8883df00bc321812d0596180432280c5082209ac20c86310c5a241c1a3856d03de3d8c129912b21a203d40a4866307f6432a331c67f08b115d635089b68adb35ec7ee4419805e190c28e8418826304c4639441984d600bc3228643025a33f42f082cb069e104420c453995122a9c1528a6e890f291451a8a371492198c525425b950615dc3fd80e104b60a94556873b157110662ba84b707762f142808bcc8777) (q (ReplayFast.packedGroup 6 0x4820b1c3191f0104ee13586b90bc20d1c7a48027005207dc6e1844d1cc63e0437884930e3a0c9c4528c3501aa21c443982a510f104be1358fb10ace00f42f080e103e208d409785ff074e0d1c1a18f81058a255c406846905c904be01e826b01c207942f086170de2212c1e340e184d617841a381651e91028e13580210d72159c00b80230d5a028c28e857f007a017c718838701c209ac35c812d03ca313c09784bd004e3eca097c26b0d72313c0f281f1070e15fc71880e101b617fc30e84b71f62159c1ff826b0d723824191811b0dc224dc499893b11021cbc06a412d870e00f402f826b01b601e2070c26b0bc21b5430b40a384d6008435c851d014609ac01086b9002e313c2b380230d5a17b42ff80e103e207941a189070aee046c47e893712761adc2e8411b9ca61b4c1e340e18bfe09ac01086b9002e313c2b380230d5a15fc05884bd0aee0382088c2d102c5038613586b9177502c646488fd116e066c05840ab84d607dc1a18029063a1b4c72940a384d6008435c8017189e178430b86f10146079449783c68147008413586b9002e313c2b380230d5a38c42bf8fb107fe3824051890109e2394c384890708e62b2c01780e08147031461a402399620282010c567002e178420083fd0c02182c0108023014643dc2928717224202ac35884bf1ad60e5c3d486e309be39bc69640ab8042005c011840107fa1804305803d014614942b383930b7212fa051c56700be00f41358fb10bc2028c6b580db038601ec03c84df088609c438e846a8147017c01e80a303e2110c1a1834b038a06f403d84df0a66135c4ab40a380be00f403e80790a66070463b84df09d23b42050c24505960e4408d83108047005c010860b0c02159c2f0802301561ac40508d6b0146318c1d040a38bc2180400b8021004602ac1fe826b04820442050c05f0c1618041fe84010ace38241358fb10bc204440f884430686028c050809d02433e0418c82708223017c01e807d00f214cc075811f05ca07746e140eb88d23d42055c0170042008c01e805f0c16159c704826b1f620b6c16c82451f4a0b2c27f83430696028c257814d0d4d028e1a58343089a3fbc0ad898d1ebe255a011c3fd08020cac2bf82c5014632c438e8f8108c63b4427b8c77015605fc13882e507220c42010c02100460ddc28f40238ace008c00b86b10bc218040108d6b06ea00f430583fd080214dc704812101d60e843b3830d0e2a00b40ee81e71f020b94233842b085a11342958ff10276057420e81b281d7048401185e10c0200846b5801700be159c704826b0132090407582d1043a370c7c482e5095e044427d901b032d03ae00b802300420e5c62780990242159c358803d0c1618041fe84011c1209ac7d8844d025a0bc4075811f005a079c078819d069204cc483813d14a2290c5268a4114660d7c525412d899a005a090c60100420e642de40db822601d47c48c768047178430080211ad6182c2b3801700be00f4704806b04d6000c16e82e7048a3e94165830907260e441838521189e01fc011901b1e9a06647ff8cc916ba036c0968a5881b72b8c35d8ae48047313c29086010046113456a8ae314e228c454d859f0ef22b841ea8ade8043005c01e860b0c020ff420085671c12008435880db0a3a147c3b48f8b061a1c5438c844d005a07747c08e5505c9036e2b38021002e1ac402f860b0c02100413585e10ee2036c090824103e208d42218343069604bc483815b0c76027473b88448243159c01086b10c02182c3b88c4f1f8609ac090802f186904863008ec281b7159c01080170d6218043058771189e3f0c200805f0bc215fc61a80c50886343c1ee83e100ee1a6c0e940c584d600ba010c01700be00847f2851e8043005c305803d0c02159c01085b90ee100be5548a8d054a29c2010c017004209ac30582cb0686091416c86010bc2241c6588561062238c408c8fef0fdd008e0df8c3a804318047ab401784d63ec42f08023005e062401080b90872031430c87010de2036c0c7801681b719cc23184911da23d24129868a802f178413586190de21c0430a85af1f620b2c3398eeb0922174c7a4801709da34a2062c0210172062406d818f0189036e01080b90312036c062c5251f6209ac010802f0046062420c84250c0a10442f083f500d2094c06281f9025235ec23484eb05a604842fa867308970c9c24944258c261c0487d441984d6118c76882530252106206dc02101720624292826b0596109430283431a7a0084775802f05b60b046698411017210e40c480231f620bdc0de83f5089a174c1ef869d12ae18bc05f8c35135a276c15089c08043008c010856907ea20d41a38e5281630a9461a40218ad2062401185e10c02182c0108d6b0896036c058444b83120e441c9852480431784300860b07fa15a40c480230042036c058843186de1c8427e40db8bc215a42748463089618ec7c08369092500863058601005e008c13585e105b20b2c218871700423f443f78560804309ac165802f05b6182c010802308621c5c30084bf115200642b483f50ace32e41a582d90bc2056c06d8f470ac110c6010852503110f664b089b7135e11844d441eb93ba279c4e7846112c90086305826b05960d2c1a1860107fa10042b385690312008c7d885e1065605240e281bd02a632c41fa8311089a) (ReplayFast.packedGroup 6 0x1dc05587010de219cc24880a50d8a398c27a8d2d089a1774168837b186a07ac14c83d881573f848588612812700f4135805f1f620b040fc812905a601e408f8fbf08d2039c07540258046008405c801700d609ac2908663004a063c027824105620e844e183612191013e0c780b904d607e4027833316ea184a027c18f017209ac0fc81291afe33f4199831f06623f8430981370c8a069c09e822e804b008405c80230cc6148400b803d04d6017c0358fb100060094049824113be283417a80ab00ee25a406a83e11402013c07287010de219cc20b845f0f7e1f1c3c987810f6204344e981ab067e25f206ac3d51a1e3ecc0f181a48157008405c80230137198c2a6409381260b6417080230042005c02f803d0252411a049c025004202e401186630a42005c13584a500be3ec42f085ed0c3a026c120824504e203541ee83e100ee013c38086f10ce602943628daf012602ac7a44093892e3b2c0498196809f184c027862f0ae630d206ac05f007a03c407c807b07aa3fdc5048a0d140e270c104859b0cee15ea04dc025004202e401186630a42005c01e826b094a017c7d882c103f204a46bf82e505a601e407680f107c2026c19f850f027a25f204dc613009e191461a83bb0a7100961358021017210e2011c017007a09ac01084a50172017c7048fb10bc20144011844d08720284058809b18ee0b94012817f0bd600b405281ff084a0ccc19885f481371c840c2802f0ce6118c84a402f8bc21bc418c8492804b00f413584a51f62178463b82e502fe17ac01680a503fe19cc0e586f10895008e00b8021007a09ac25280b91f62008c012838718ee09c428e809b03fe00bc016814902ea3e4428787011fc1026e01e81e30662026c2db81cc805f005c0108051017238c407080d5005d03860128023002e00841358e0900a212941228387089a02e46688c7700d6000c088833901c23ed41774111807a07fc01684a5189e147402f861301c20f842f7862d03763ed486940e180be129401e8c7700f6313c28e83d50349009601080b90a3a0092058c2d30e021a72012cfb1002e008401180a300a202e46278024814709ac043814901460b4c0f18e130b520c5c0bc81348147052401e826b03fe0d2c1a0802d0e020c5c287817504e1009601080b9002e009406a8e31005f31546098c0b17e500960178023004202e400b826b004a02c403b81d303aa0cfc05140b183c6017c01e85e11f2a0f7407a80330a9e18b46664025805e008c00b803d00be09ac0108fb103fe00a401280771f2a0f7435a804f065e02ae3028a0a804b005c010826b005e38c42bf81a1094a02e41d481d303aa028c19689df1362274c50389c3145a26f401240a38c2617742bb404f8c2618b42bb402f8046008405c8cce8047005c01e805f04d60084252802f070e008a017c017004204a401e80b9189e147413581fb005207e467e82d31f62178401786150c320ffc25e833f1f6a013c4ff8c58805f00841358d7f0582005c25283fd005e0524098402f87fa005c70480210252113405c8c4f0a3a09ac0fc8cfd05a635fc2bf8fb10bc2028c05586f10c0a19cc681842b07aa2b1c0178b8c8157028c00b8e09004204a405c8c4f0a3a09ac0fc8cfd0afe06842f6861d0c2602c4483862d06e202aa058cc4f0a3a33f412d80d5090e0c9c25b40a3802e09ac01080a2815702ac2f882b317a502ae2ef844d015629741bf8ad915ae0e0454e40ab954e2aac5528a990b4205ca051c05f007a1294011cc7700f1008600b803d04d6008435c802301461494070824103e2091411a80ab07420d9c1b2834709f102ae13586b90ace3ec42f0810b068e06542ff83a70686058c14240a38046005c2b3802104d61ae42f0861d0a42028c87986630156090412280b1074102ae13580210d72008c3318567014643cc29085e10c3a02ac1c280b186c20d9c6b585ff096d02ae1358017007a008435c80a30046017c05584ff074102ae13580210d72005c01e8c4f0ace028c01185211f620ffc70485e10c8a02641c785fd1e5a065c5ae83392242136409e8a46814709ac01086b90046148400b805f007a028c0f881e519fe02ac05883c7004e3ecc41888510e821162058c6f106320d0a055c26b0482079435c85210bc2313c05586f10bfe3f3c2a483c6815709ac35c8cff03ca08d40f882410686241c08d88a5010a23f412b88c8814709ac01086b90046148400b85e11962313c05180ab0bfe0dbc33d8fb10ace0ffc1a68a58815709ac00b802100461ae47d8856707fe32c4051849505c2313c290805f1dbe02c40558111068502ae13580210d72005c76f84bd196200f401185211f6217841b4831906d618fc7c0832f09a5028e7d8856707fe028c135805f0bc202ac37885ff1f9e3e04890863b05ca029418e82c30ac206a42d8859708420d047c3815a81573ec42b3803d07fe09ac35c8c4f0a4238247968edf015602c425e82d104b6314461f8e0717fd028e01e826b05b20b2c18880ab02321bc418e815b0681008e00b8567004209ac35c80230d5a028c0908387025a178406d834704e23d240bf80270bd504862bf8fb10ace00f41ff8e09025e04ec11a805f1c6217841a38f49004e048437885ff1f02118c21885ef09da1582090c5e100be0d1c7a4802703e209ac76f834b068607140de85eb0ba6)))) (q (q (ReplayFast.packedGroup 6 0x41c38e8f8101e207b404084011dbd03c600b85e1020e02b4135807481cf091411a82712176365c63b8465014a03f2056c01707e603c44fa80ad04d626b2056c01713f2276c32280030bc217b407380ad0c6227041508b8481cf33f407389f70c621cf44e082a1186903c606f80170046000c2f080cd13ea19140c689db13f220d40728609175e10342b6873309ce27ea072c9f103f226b467e82a513ee168461740cd802e008c00185ed0aae159c4fa860101ca1b3441a84ee804709ac011409b85be0d9c1b183ae80f3365c7fc405d9f1203c2011c0230c86184c79184010bc2005c08380d50e2a3e0402e8079010300f412281e506f209c203cc0230c86178400b8d8107d6017401186430bc2184c00b810700eb00f403e80811b2d017601186430bc2005c6c080aa804709ac011404f99fa0fac6678cbb1cad008e01184130006005c5d7804f0bc2186476f87630ad2005c1f5809a809f178400180170046104c30c8baf0ace155c76f8cb1017e364441c84ee805f2f841e58c14804709ac02e8023007a005c2f08619082201e402e85e10c321044309802300d600bc00b80030c3a01d448386310c5a046c06685210cc6455c02740cd920e046c5ae866707f619bc1b38fe10bda2ebc066827100a23394229867f02420cc4088897f12de26144c08d09025b166c33241218692071c0d2411b945e33f408d85210cc63a4c5d7411b80a204365c98ba51c0e2d32066c03d094101d60018017094a436401e810d019a03bc67e81e300ea33f486c8baf070e014419885a9183604465d28b4d02822d8a086c003002e2ebc21c80be81df17840ff8d1508a103362f08d7f1af608548b3863e80bb09ac2b48023007a005c02e807987d603ba03ac5210cc603345d7405d8ace008c017801700060434483807900ba43c41b3807501e20a4476f8baf09de1b7424c87eb03e2044203ac03d05c60b6c11a8f8900ea378202ec003002e159c48380790bda017476f8baf170a18c42ba867f1d26148451781a103e210a40b6405d802e15a42ab803d00ba03c411a8ff8821b000c00b856919620432088c1c7069104365d783eb0b2901fe1f5807e81e333ec078407f807a3c3403f82fd1af1017602e887501e31784300820681db005c1f540e186a2455a06ac5e10c0244ba011c02f002e17842f6861d0046104c6d183ef01da184430c80d50c5a18c44f889f901e219f40f480e081e30fbc4f8883513a21a141798f6301c1035600180170046368c1f78baf0b2a008c67e8cd1002e368c1f780d481db159c2ab80170046368c1f784130bc220d46c8840c81cb03ac67e90f30159008e00b83f300460394483826b0c2618c44e08f9d135903960728017000603ae2ca8bae81cf0bfc1a740e5804609ac21c40e193e206344e08205103227ca06ac5ed015b27e44e889fb13b61adc39980ac80f727ec0728aad1545008e00180170a6e15a4070807b07de03543008023013720d42ca90f109dd008e03d80170ad20fbc2f680e7120e008c0d0809a81cf000c00b85370ad2038403d80be81cb2b0c560872f157d038658d91371871035600b80b38ad202ae1f789f480f701ec30185670d5a0b9c8798cfd002e15a41f785ed13f2276c4e8809b06861a040d089070f6627ea03dc26b0ace43cc67e80170bc244bc4838342805f005c00185e10c8a1fa41338f2d0c26104c2ab8567225e241c017803d048215fc290866300f201ec02d86390a62164c43a81f705c60fac03a8e5080b7099c3f4801700b501ee7e18bae80f333f48798342805f191400b8f2d08261fa41f7802b8a3a1b3a00bc0170056160c33086c30c821784681855f1f6200bc0a287170402171471d86891e7e436c339402f8c8217842c18d030cc2157c6d88fb11dba085c3a2874b0f861564123820108ce44aa015c017004319042544017802e1c1400b802b0b4a02148a0802f004235541e08d3321e9008600b802b0b4a104c796802f10aa178401081ad1062214439e867505ea30d424e85ed04d600c4163882110520a940f8881c805f005c7e4802b802e1c14055802f002e01e4010826b1d45008601080171f62178430e826b00623eec2b390131b22120c014802b1f4a215442888210742069c33a836110b2111c41640798042017c00b80ab0bc202cc2418027007a104c135803102ae0e1c26584c901b6070c041807900f61e0c07e82708167005c2f080b281a7130c0698fc0815700bc0108e09002e4504209849d1f62178430e826b00621c1435c8fbb0ace404c6c884830b6202ac0cb88311042214442a88991a3619d461a8f1b1a5618c442c40aba026017c0ab8f2b0696132c48382d103e2337445283e1186a18bc05580d511560a8445640d5854a0a8c45f40ab918622c414f88d4812735047b1830518e2455a017c4db002d008600b85e1004200c2012cd6b0ac1008e4ea89db13f20e044fb40218ace15a400b84131f6217841fa88351b223d2200bcfb10bc209ac00b8e09007a017c01080b90046009429284390126063c055824107420d9c1b28d6b005e3f7c2e9843e815709ac2f081f9025235fc199831f089a3f842498e631ee5024e05c85251f62024c390802f015619cc2318fa0815709ac169870106860dac7ef40938172149404982450482133c13584a500be38247d8800305ca11a40a28ea107ba) (q (ReplayFast.packedGroup 6 0x3dc11185e107de2ea402886050b6243c4260805c80a31b04563404f8bfe182c028402b8026005c011802b012a013c01e805b00ee08d403d860700fb0ccc07787eb007a1c043788333070e0df4058407780b600f406a86070c0a03c202dc03d0bc2155c2b3860d0bfe026c017802906663e940fb80ad0741013e0018017012a00ac0118013044617841f789f7106a00bc4f8805b13360c140b38f630d820d3c38086f118e2181428a8eab0d9900be2f085570ace182c067402b8006005c0118013005600bc01e804f00ee08d403d86070de20ccc5ae80ee80f709ac199807c80ef013c00180170046004c015802f01aa01763038fca805f088c1f789f7005e27c402d818d060a059c7b18c7113e6166c5d4405b8b422ea2017c3ef1f0900ae009802304ce01ec1208fcb048200f413386450026005c011809b1dba0ccc0fb853100b618f2009c02b004602ac01780850b4a04043038057002500be0118705015600ac02e80230202181c08380ab01be000c00b802300ba00ac3f48045082216bc080860701e2028c03b810b005e03ac88c877e821742ec0e54107808a041c014833f03fd041e0228411094d028e05180aa81db09ac0fd40ab802e0fac05540eb8c0a17842068491060216bc3038701094e19cc7558cf1055204f44b68975054225ba055c003002e008c02e802b015600f407686070c0a03c468e85e113b627dc0758c4a81e317840fc81fb0d2a00a40ef83010c3503b600b83eb13e902ae04a802b00ba000c00b80230bc202aa070c6731d56162c67890b51dd6256a055c3ef13b62ebc05586070c0a03840758d1d13ed03ae41a87410e6e27bc2d589fa812b017400180170c8a099c03d82410eb207e42988cfd14ee2ea203dc017055500ae0018017004601ec68e805d0bc200ac44780950dde12d425d8c4b0d420fa431689010edd02560158003002e025401140a381be005c1f94095911e10b436b8c410296310a015c02b0e0a008a015c26b014600ac04a8e310a410256051807b0006005c0118baf012a008c68e86a08057000c00b802300562ebc03d8d1d1ec63b7428e83ef0cfe03b2051c0e50006005c011807b1a3a028c19480eb0a42198c5d786a10c62432a075c003002e008c051833f175e1474011807b1a3a1a8420a81d08147147400b8003004601ec01580eb007a01740ff853103be347430e80a30cc62ebc4ef82bf13a628245068c670a4e166c3ee8578814700ac03d805d014503b655f8a9f0e6e27ea051c003002e028c1e28b8481d7347410f83ef1ec63b744fb89db13f61cdc61c8b1b17d2039e01b8f1681cb14742de407d8bc207fc29882068057005c03d824107de1914015407b80461c14011807d0c0e01ec7698029111e01740fc86950bc204a422784211c3d01ee00b8003004601f4303805d00f603841f5803d03f6077c25281f919fa281462240e187de266c07289da80fb0174001801700461784080807d01c2039a04acedd06e60dc404a40e784d600c40948ecb03f22ebc290833f20d604f40f740e180460b04677407d80ba000c00b807d01c238c41f78ac71751038603d805d002e02ac06ac26b007a178430a8d7f1af610042528215040d01f63a7802280f71914761405d8bc2008c2ff860b0aae159c0ca804f802e008c2ff85e1020e17fc2f0804e80a317842d881db225d013e76e912e8047005c2f0802300a2178402e817700ba008c085805d1e5a01ec0278023002e178403e86030236035468c80e10db9035600f85670ad2155c01e80170bc23fe4056c23506a2345413f863f0e4202c203ec5e104d6185a02ec07b009e008c02e80ad00fa033602c8e33204201fe0c783a080fb104400b83eb002e008c027807b007a017488e8609015a334400184130bc201f45d7818f1c820e840d3915706c20d9407782a90662306c363813c80fb017403d80170046013c01e911d0c12129466880031c82091462585950e4231dc6ef405d8822100403d804f0046005c06a860f0e421c747c0808100fa033402e8e3307420c1c03f40cd810200f40f385b300fd01f62008023002e0354390807b0e3a3e04040804f0c02183c2ab8411007a178402d86390a6221d40fb85b307d6394203dc5e100fa01ec0bb40ad8c8a427203ec07d002e0fcc0278cd1000617b430e89f513ee27c407586770c6218b44e0812d13e501f600b86011cb101ee00b856907de0332027c023002e178402780518c861c5c89780b8809f178403e8177015a03b411a82450046014404285a51c66016481080f100fa005c0018411009e18c4201404f8a4a0fac5d7804f00f501462f0807d02ee014400b841107d501462f0807d00a205da05fc2451b2e144a028c0ed0006005c03e80f1015a008c209805102622eba058c0e70ce5014630484390826037c11a86450bc2014405882e10e420d5c2378671017e3eac2c989f113e6166c62640b1a17608d4122803d05220b94073827f024219ca028c051089a02c2090c3fd08023aac0ef862d0d1903b62f0807d01da10440bb40c78dd2031c2df40ed81da01f4090812e826314942b6412f8bc205da090c0ad00fa03c43048e4081e3447403ec0170ad20fac00b800301e218045d7811b00fa33fc0f888a50f3228ba03ec0f10c0202b401e811b003e01f208dc0230bc20d1c20640f1815a008c00b85e1225e) (ReplayFast.packedGroup 6 0x2745d980dd16162efc113826311c20a9c8158b3881bb11d44268e9e81b7107c78240cf8a36055c1cc80cf1e4e3ebc0ea40d59a1e415406e40cf8a361bf414b40cd9ade2a5a062c001193902e61f1858319ae0f6a059ce911b2502c60018c42815b147c2b840a5820a25aa04ec6fd1a1a0114207839905ae3c9c28d848d091636443b88dcb03be1a3c57a81fc80e710446b88051216d007604e801d00e600c200ec031003a1b44396809d0a3a3aec447401d8026141400e872d081202c405686e4803b1cb4572801d014a1cbc6688ae280e701cc20440b1806210443968013118232c486186b30d56371479c83c305ba0b6c335801507e611b429783e0803b1cb4573904d1a420072056d04d0d450296396826f003b00747e140738976223a018c013015a00c40588bcb016602945c582751ea60984039805d0a6e40d45a940a5815a2e62018c0b300f21cb40528013015a02cc03c8c1d04d22e647fd853718a602e404c805d006102e65b48b3b02c2450a059c0790e5a0cda058c079183a02b603c872d0a460272055c3e70aa1029629185f8813b1414505407980f22eca04ad00304d2093203cc0790e5a004c04e8729209a348419d8095030232f434f83ed159e2b4439e8aa081430194282870b0c5215bc6cf83e107ee0f4a04ecfc501010256394833b030240b2040c013177101e6396801680eb0a544e44017802e1c1407240679f46334a018c067076d009609981350652006200bc4a9002d008e2098407091a122c7c08610804309ec4e4401d8e521c8c16c86670d59005e00b826b0c26159c2b48013003a104c7dd8157212e43b42058e2b11820fac01183870042020403a402384d6184c2b483eb00263e4c1a58ab103e2008a00ec01704d60084012838701b601e41388095003a00c204ac09d01050076012838704d6005c010807904e200f430981e5003a159c8798013209a025460d8003022102560e3867880f300941c8826b002e00841c38d970c2600f42b48ff8804b09ac00b86130ace004c0128d4503e20d0c7468ab10061009613580170c26159c01282d90d5a1a8c018c003175d00be0a9811520cd00961358017004200f43098569004a028403c402584d6184c2b386aa804302cc309401784d6184c2b390050026005c2098fbb02ae425c876840b1c561794264842311823e6414a802107220e1c0e18d3f1c9e0c742cb834880430d2c55881f1061630d200bc26b0c26159c2ab8013004a102c7158017052a00bc1c883871c9e0084018803d01b63782017c01700260094860826b0c26159c715840b0aae15a43558c4f0a3a2ac40178c3500be0314010cc6921fe110a00bc0250bca09ac30985671c56102c2ab856900260e547c18021002e0e9483a81f505963bbc14d8e4f07c2109c441402584d6184c2ab85690026185c200802507220e1c7278c4f0a3a00bc06d8cf718d2110c46782708063004c826826b0c26159c87985690a6e40141858c350cf2070c0e381c9183620040188133026a0c7c00c403189464392012c02504d6185c20086130ace155c2b480130d56313c28e8fc3186a00bc02f80c518d24164221402f87ea27ba012c26b0c2e100430985670aae15a400983951f060084394801720ea1aac1fa8eef1562008e5358c5880430e54309853705b21ab401082bb03e20a241b6402185b20b841ca8ced06d9005e0f2823f18d242940f980fb2255004e009855f017217840098641004200ac0178d8b04ee154c2af809504d6109400b802307fa0092017c28f152500960c8846508a9008e2af82e504020b0200bc013012a0ff42af8553002e19041358021084a12a401585e1010a362c15682771c66060c1f6802f0b96170c12380230e4218d420140239d5213f414784650431008600986410bc200840118031004a1c5c32085e11ad6154c2af809504d612a40c7842507fa0ccc1d081f91dd6080423280a502fe13dc0e480fc804300c40098641004600842f080ab0e960092055c021004600c400986410bc200941b38edc8147060c1d5409b891242aa04ac55f01d1024e2488e6280ff021c1ac407d8aae06e203dc045194501de33b81a280bb0564873405b80263872028c3bf220d013e34b8cd48043008400940318046004c61883331c51008e00986410202004c18180130abe008c1248003002e04a408640238026008c00180170aa6157c32085e104d612a401880b90de23b2c21283ed005600bc2e5823700a2013c292837b1895013e5658893009d0146009801707da19042e58003089a014410087210d5e312a028c0a51ccd013e18e8845152500be71d8c95048e07e2015c0130abe02e42f080310c820392011c0130c823b12009c0230df6004c00b80230bc200ac3f480450ad2013c080805d0c0e0ccc01781ff1c6214c48ab404f8056013c3f484110ad2011400980170046040430380f100fa00ba027c0230e0a005c01580130046040428e8c4f0c0e15a40228223066607fc29881a4805f15a4022833303f207fc18281671ec63972015c013004600ac04280f7009e00bc0668003002e008c0158085009e00bc00980f7044617841f78ba900a2181c302805d0b62171c0b38f6301261c0424880e0809f005c0118013005603dc027805b00ee017471883050c4101de2f08d6b1c6201fa02dc0170006008c015804f0026))) (q (q (ReplayFast.packedGroup 6 0xb7424e861d215a3b8c0328df5017e02a43f7815d018a006c5d940a980ca02147a383e107c63bbc53286330ce219b420680a9077a00ca062cf5b20060b74236841f111e2eda05fc2db05ba01940428153059a043c06280d91e8e0f841dc83e3017d03160878082817f3bbc31982248107010c687846d006611041678f4c80ff01946a6807f010602de7a383e107c6299200dc2b708ae006a058c2e301f202be1f085910a5e089204dc41106021a6419a8dce8107010c662844108d900265f6800917ad01d62208e6480e3298c59b40158c9e0f8c20882b9164e157400a90412141001e5dc800700df3e6c06e401b8a021382003cb95166e2ee4038808300ea004c00d872d0c960e7c003403597663cd45b240078092022c78981a10baa2ecc0b780071b7e3c5c1c189028037127428e85d5006a026c00d8bb3000e3cd46af85031c7e02bc5a240358092022c0ae83950292073c07f8e3f006a001c0378b5281372f3479a8b708107004c5db80711e2609b4024808b02ba026c009808280370e5400d408381063c4a04dc64b0ab5020e13283950baa12745dd801b0dbe2d3c2fb85f3006a095429b8f170256087c8328b648037054c805826505a22b2c36487070cd619a4224801b145101e65dc807580262eda038cb3700e22ddc75b8b6500de2d3a038d0a916ed00260a18008809b11d48534019a21a1b1c05380191afe0c6c3e4404b8c92160c1f8863c8013041428680b71c7a01c463e81b7086e0024026804b04520d4c643812680d30b441358e17029a01a46d590bd1c260c5c380834880d30b44256403b803a0cda013c6470139008e0ab86f30eb9005e00b802701b9005e00b801d004600ec0118017003a00840348656804701d401080dd0fc6008c17c4075802e0074010844502a6045400b801d0732008403a8519039e01e485d8e2e80f3005c00e80750006054c08a83990a32073c0ae8e33170a2e9459a807900263a6c5d64079802e007407e800316c611ec7198b35170a378c5d5407582a6008408080dc80d30e6420781570dfa3c9c16b8075080e1234718843d0a36103c7c7806880eb103c15a40699b9636941f481d105d6067c7874027804238e43fb802107ca00fc00b86570cb2009c717811319f2168c0908d7107920ff4849871b19b1009e2d68cf880432e1c5ca8017004238cc060801300d21934013406980d2008601080ab01b90086010801700d6007428d81571e4e0e6401d842d0cae07440ae822b01ee0aba034c0c1002641f402c803d05d23fe2028c27517e900ee20986f904d60b5c246848b1f023f82013cbbb1772176c13a8d9f176500865ca8bb10176054c08a803b01060b44013802d01b22b4c349869720221ba405f8387068a0dac5ef401d8cba004c32d4017970e005c00e8e0900a1005e00b805100f238cc0098bb9052a008459b401d81e201440348e33002e007471980b080d303ac02880130112000c624827b002601d2028cbb700d2026c062840f111635c41f2805f1bb23704028823507ba336455d8c76818b03c4034809b081e03746e08d7103da098c4da409b802e026c36f8bb08137005c396806901ba017c1f28dc11a4e28841f2805f0136222c7bd84010ad6110c1ee87071a1e03d4364913c81371a4c092870680d32e1c5db8b95192e086a00bcbbb170e01a400980cf002e01a40098e3301362e545dc80d51d2e0ed40628b2a81ab10b475a84708137224c5ca8bb902220e8c5b286eb176101a65c3811b01aa005c06e8bbb07ca026c67c8e330e3601a47d68e33166e01a41f2809b0e36017c1ee846919f200fc5dc812104f6237407e810c8243161c11e8c771c5d046e5db8bbb002e046c06a8b951762122438d80dd00be2d3c22d8bb507ce424c1ef84690b0e08f463b803d2211046e10980d5970e005c06a8c5d1c6603544708b4281ab146406a410d87ba3e5c34340fd8732146406d40698a320f9407e8069022a31dc04d82c4821700fc1f28ddd0fd903f63fb871700be14641f28e2f07ba01a43b68469071903561cc80d481b705ec0a481d081ab045407e402b8006310200bc09d0056005c067c07301b903260018c48804710441f2888b1ae2159406d844e802f005c04e802302ae26cc5dd4023972a2ecc04e802b0746197a00bcb87172a027401580170046033c5dd402397762ec406a80ba802f027401580170216104c28d86f9021a2f2c59d8c9d00020ed401180c8821b1be4209851b1f1e0432088c6f90a3605547b68e211d79043659b8bb916ca09ec71b410b976602740158b3717622ee413d8c9d1c6e00045b283b5028e057a06ac059007604547f18d8707d63b8c3f78f75041a05f485a838d197e3dfc06c80d5217a31a41f041078502301a04ec09d170d040602f83e5007e0b4406a83dc81fb054c0ea40f1800630aa04ec0f1013a2e52078c0f1176d03ee0608b1681ef39fc59e40f191c203be0608b3681d7000c59a40e984924422072cf191c9503860018b928173000c62340a580ca3c0458390591105027604e8bb6800f001c6df409d813a03743f182f8813b2ecc04e800317462c245bb88cb015a02941f18bb5044e268c0388b3702ce03fc082806507a2406c5a740a597c604740528b4e813b2eec04e8bb300062e8c2b181b107c6253405c884d17620c945dc409d813a03760018ba2813b) (ReplayFast.packedGroup 6 0xc4011829d01822c4457d805384f6301c00183a3193a3c2c80a800100a60edc1da87ff0a8a14f42be841b1bad012e018804b002101062478087029e027c0208e8b1106062c656902305c9018614e80fa8097376c01ac29d01dd00c658480031746004c5dc8031093a004414e8037002617b41d19137076a1a0c01a8705052a09d42ed83cf061e0fe44e6852708361afc35e4035802200dc1da842d226e14dc0188413053a004c032870500da09ac2fd8fe102ae130c187856f1dc61fbc1f08e9109d60f42018c081006200446ed8b39002200dc1da8435085a376c01883a31656385c3758b2c8063004401b83b5226e14dc0188261053a00b400980651eea3b8c0208f011ae64332018c081002200dc2f683a3226e0ed434185db0062106c1fc403184ea0c3c153859d005100b65a78435176100a62eb83f90c4e189435f85271bfd008e0088b088037176c1408d9e801f12242098085081a178c3f78065160e003c03083e080232e1c0148023000e004401681a100360ec401880350a22026a01ac037076e14dc133833c8063193c01b909e805b004c01680c900262ddc11d83b1176a3b54037402d803600b41d88b77002602ba016c01b00260ec43278031005a018c5bb402d8c9e02545c0401b80062e8c00983b10036193c0568413010a1224206830104ce2c64618833d024635fc231809309760bb2008c02900461274003804b006a000c03c8bab000600dc0088ba7175a44dc1458cab0a6e151429e8ba9014609dc1da847d090211fc3bb8b630f6e00b4023809720f6121203cc007004600a40258035176e068401b8011014e02c489b8cab00f214dc04e828b211a41ec7a540b180ca2ecc28380b1051619246808583197a115c272863c816300445dc40a79f36004401b83a3179617541da8e7d085a41245b74035806a02e401a8b77045a38440648bb30143173c1218109073a2eec1368d9e806b00d405083b1014e307a054c3a31c45028660f8ee304da3e6c0508bd4806b00dc01a83b10152029e7cd80ae806b00d403283a301620e8c2e780a716f639f460240b19b6a17545b78e7d1795029e771826d1f3602860318bbb01422eca025c0dd176e00a4053800700222ee4025822c814f00a4011800716ee060c28b8fdb1d7e3a844688287008e0b941cd8ecd01fe3ca204dc3f50a4627ba03ccbd51e4a2f42014cb370052298c03c402d9c7a10ea011c007005a008c04d80a7176102a67928b7c814f3e6c0018013174e11d45d580a387463a7a04dc013176e0764116404b851601940258cbc8047001c016801300462edc116800680471664011402d814600b40038bb1176e2ee404d803700060ec41fa8ba31c0e39841db8b4f14ca14dc88a409b8b3200dc00183a317460ed41db8433085e026c2eb870d02e1026e85f8bb280df0fd45d18f5b015100b606e800700522ee41d185cf002200b480e8b65006b42b45bb402d96f23d6c8568bbd1cfa2d9a014c007006e3c94011c03704fa2cda00fc0651a1a01140428e43111e040c75d85850ede383487082dd05c203cc0594007800e2e1a00dcd5707ea02c47a340079612001c00d8b9500de03745d8801f00462cdc0248bb31c962dda011c023166e2ddc8548b4e80472cdc03a8be3081e1224789826d1a860574686809b1ade1c7478184fc803f2ec400f840f04ca008c043848f0ede17a42f380291dfa05746a18b36805300b4053807a804700d459b401f881e13140ab875d1ba21c0c21e8d77004635bc00f80290b123c7429a878307bd006e00d8b948163104c042848908c60c0420685e30c6638ac6348cbd0dfe13ac03080d30642396a057c3f5015102b60328085016a118c8298f468153400c7308f4705ba0b6c70d40638a360e7c32980651eb6400c6fa86a91c05006e06e80a3000e2ec400d8063176d0186244846309d6161437f84c280372ec40d880a9177217b400d804500ca02148018df51dc61fbc16e82db047e02b41f08a650c663bbc65a80330ede018487040ad840606d2054cbb91eb6006a051cb3714c62ee204ecb7d16d61b9c5e3409b9e5e372c22480cd1b9d00ee32b809d0e5a00ea047c0c71c19020e7b18d72800f001c5c3407f89d218fa003c0071611010e08b8043164e0b6c16e8411010602ba026c013163d00560b58015009901c61408fb91fe5005630f808e800f2e5400380dd00e202a400d809b002a01c406e80a30a1a03740388015013602a408e861d093a01fa051c0a90fde028c5a3407f80ca3b8c3f78fe9050604f40ad897d12be149427580d7208601fc7a3409b81ba01c4054801b01ba01c400a80a9010a1274056850b0a1a307c61084110136101c16a40ad81ba01c400a8085176e12741348699013610b42398e851fc21b5c255401b80222dda00ac0dd00e202a400a80110fde057400d8c1c80ff169c1f0401581ba01c4054849d0a3e107403280850c3a1fbc03f811d12d2035c2088015015a02c41e840ad893a02a420e851f00ca3fac1c789df0fde061c77182831eea021430e8015015a3d1c1f085a71dde410c33490630e521aac4fe8a1106aa2832056c49d083a147c420861d08da080c335866f083e387c39589fd0b9a28441fc8355093e28340568a0f0ea61aaa03fc0651eea1fbc04280431d5e00cc03f83d101f202da03fc14d030e01fa054cf5b2006)) (q (ReplayFast.packedGroup 6 0x1fdc02f803b048212240048541180e3c9422d826d00020ecc726808b085a0574132803f168a054484480250032425c2638f1d0a5a01fa01dc0070482002401f803a8083001c02480ab1772010c0248021003e0304025804101ee09ec603804480832e34598845b00822d22025cb7300a62cba024c043001203240018b85172603040298b34808301142a08f25180e0ecc000827b085a39340208b5e808b014c5c6404397720994003803d0042037402180e907ce424c7ca846308d2161c2c086f3008a047c172815905a20e141a54045848202641c7907b0b462c9483a4043800e026400f8241001200fc5da845b020e2caa01fc159017900ee5be845b168d008600480070042037401d8abb00be00f41208fe51b92415a01dc0070012008406e9073000e002401080dd00be0e2428b824118fe3f946dc839502ae0e74825826503a219545c88f27009e1292019c00901c1007e5ca8009800e03743f18b370012022400f801305f100c600b8b76803f001c73480dc8013000c004401580b202440c98cb71ae6176414940099746001c085800300122e8a006c0011b6d00260048073000d0026006800719f215bc00a800917aa0c3c5c7401597622ee400f8007001a026401d801f000e003404c800907ca00c485b8411085a36a42aa80151676442c0a1813f165601545964015802a2eca018c00701322f2400a8b3e803f00cc006c00707ca017c01f8017192608e46938dc105be33e46598c6920c63dea004c0090bda00c40068bc3001a002400f8bbd16f22ce401ac16b228500360048035000e01ac5e586cb16fe11d4725800d1d3d00d6004801f006a00ee5bd8071165d00d65d98015166d00260048bb88067099401a40098012173c0038cf90ade007c59c82810c490026004803304c200d600383e500be0f742348cf9007e090472880350a5a158c7cb859103ee0b6c08f80d1041e1004445403587ca017c1ee8463007e3dec1ad81f901a20492019c5cf000e33e42b78625003e00cc1408b2e8067173c0038cf90ade0044311862506ba133c83b8cdf035e20243d283e504a214dc7bd842d0db60024812831507ca36a42008f7b00be0f74231803f0482031c01981d704b9002600383e500be0f742348cf9001217b401f8dd91b8237745ec81191a62305c6d48f7b109a0ff4065901d1d162d7a004c009053a17b4018c0071bca00ea00fc7e3000d00462588bb08013001c1f2805f07ba11a467c829d0bda00fc1318dd91b8237745ec8d311ef6030c42581e11369001e58480dd003e0044003821b0011007e771801f00120044003826d04c600440038227054d007e00f8bb4804f009c5d7401f8022001c004829d0bda0be406e803507c60024771824b1cc209b42b790151771002606e8b090012007c00880071b1a2fba004c0090022001c14e801f00260a5401a81b100860114113827300610116024804d0119010e01a800903620044003829d003e004c14a8b3d044e012c018ce430362037c44785690022001c14e8825132a059c57a8ebb00ee016c1eb876f21c20782004c011000e0a7400f8013052a0024018851f083a01444e14031806a10441468011000e007c00483cd002601142b480610062010c028c273009709d45f84043806a1044146888f15ea15a40228011000e0a7400f8013052a272432d872d0086418c025806700f1010e0088007053a007c0098295104a00d4208828d1ec6059c06f888f0ad201142c6804300f2334c061820a80870f5c0218c708063004c208828d01be223c2b48045053a0a5440e89a3132a196c026827316720eb44ce875f133e29941eb80750066110406340098022001c14e801f00260a5401a8411079a00c40228569111e0a34030805102ce252457a806500ae01bc32d872d00f209cc59c800917b901e64e289cb138e01dc4b1867705f6149c2a3406f853a0a544e48a13143e285c2cd804c80cb1044146888f002631a402b906280a31044146829d00260a544ca806f009900c60088007053a007c01a841100260f340228569111e037c146806100a2196c396851900ca01bc7b1826b1f161bec7be9063024a036c634831d145e0bfc0f18031225501de4e289cb0b36271a037c411051a223c2b48045103a01bc03ad0630096267c3478e871e7e0f82037c4110602037c4478569008a01d46e7807d07ae023a032c011000e0a7414a804d138a26542a5816715ea1f4c4e587f30cee200c35289bb1ef2258a028c011000e0a740098295134627245098af5143e09cc028859b142e08446348cd305ee418a030c29d052a087c1138061138a27242a5865b0fa21f4c39687d70fe63ddc43089c7139629941644061844e01361398050803f2edc00f80350022001c14e8013010a0114052404b94ca31a4076401f810a00d4208830100260044003829d1dc6007c2b4888f051a020c5dc804500ca0214187856f07c2118c1ad80c704c239e40194037984e097a01ac011172900c6231807a80470e8c20240118022008c4708030802300d4008804c806b00440258b20806300c400880610045004601a801111c200c40018c47006e004401a91030062315c018804b006e004401a8c5b1ee20edc34191030092160c0738231044215ec4f98a17011a350c2dd827901c601dc50c4035806200d40084063993a00041da404b8096) (ReplayFast.packedGroup 5 0xa001c0008003001603741f38e448007000c002c0810031000e00f83a3000e002c14e80190012000c000800500d2176c1fc8b65000e006413582d11f12004c23d8f0100550016005801f002a000c003829d002e00441d1802d176a3a5c1da83b316a2001429d85430bb609d41e780a90e22409412f84770f563b92001c00300160a7400f8019082602a4239826b0e0a0564168805d09920d2c3b2801c8007002c00f8001001e0a74001800d1699003e14e8003000e016400c841307463a5c5d1842d0bb60c3c2b7806d07c2003c8074015800e002c14e8030801b0214003803d002e0064009800d002a0292007c01904d6021400380130602118c7c084a51e01002e0058b86801b001c01e80850032004c00780a48003000459b400b800e0964000c01900262ee401080070016166405580330bb609ec1d180190bda018c64e800107f20edc20d86830051002e005801f001a006c0d080890032004c5da8011052a008413d8c9d1392270c000801d0ebe0edc4e5859b061d002e5da801f003600340448019002617b414a802104f6327474d89c9001600040b08169003a0edc39686f90a8627342ed803680432e1c006c01f004214dc00683b68043007c00d801904ce001c12087591afe075c2ed82810152450c12f847302ba0584189813916c9006e00380310036007c5bb8019000e004c22e8241005e02ea00dc007006203745d88b770046001c02f80211776006c5d940239f920062010c0071b72006413382410112004c32882bd05860e2c25c4019976e008c003801f192e000c00c80ab166900660038021002e000c00c8023004a02ac0788b771c9605ac7d48047175a37c42848026804b000c00380ab174d0086003801f192e008c0128021166e00d406e80070fee2ee2012cb7700322ecc0038023049e412c32480a11771008e003801f192e008c73f88e11679008e003801f192e0064011801717162dcc5c680e51661008e0128039176a006400f8bb3000e325c0118b7901ca2ce201cc02500322ecc5da80070482007c64b80091e4a00e401f8b4701ca2caa012c025176900be004905f000d009600f800704821504132802f076e00e45a740219766006600c801f01820be200cc019000e026406e87f707ce3e542b78b3717720a0480a4019803e00640118bb48033007c0128019000e02645bc8b39177e0084792842d005a00047268e1716cd00960018007004a41cc5d14025803e001c00c80251a2e017c06e4025805a2ed4010c5410765006600c801f018208cc59b4019800e026459b8041000e03743fb8bb50042010400f800701ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25365 : (runProg 6 (evenMask 217) (s25365,get4 s25365 0) p25365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h39 h44 h56 h70 h72 h82 h85 h94 h103 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6073 u6 6) u44 44) u70 70) u108 108)
  have u89 := (R (R (R (R Z6074 u6 6) u44 44) u70 70) u108 108)
  have u59 := (R (R (R (R Z6075 u6 6) u44 44) u70 70) u108 108)
  have u123 := (R (R (R (R Z6076 u6 6) u44 44) u70 70) u108 108)
  have u40 := (R (R (R (R (R Z7009 u6 6) u44 44) u70 70) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u168 := (R (R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u192 := (R Z3890 u200 200)
  have u132 := (R Z3353 u197 197)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3413 u195 195)
  have u139 := (R Z3422 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3472 u200 200)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3550 u202 202)
  have u162 := (R Z3633 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u174 := (R Z3743 u195 195)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s25365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z935 82),(R (R Z4876 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1893 101),Z7279,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2791⟩,⟨⟨(R Z192 u72 72),Z4162,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1164 21),Z5457,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u37 Z2291 37),(R u57 Z2953 57)⟩,⟨⟨Z566,(R Z4538 u56 56),Z566,Z566⟩,⟨(R u91 Z1423 91),(R (R Z6716 u6 6) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u40 Z2437 40),(R u94 Z3202 94)⟩,⟨⟨Z758,(R (R Z4763 u8 8) u72 72),Z758,Z758⟩,⟨(R Z1629 u30 30),(R (R Z6945 u6 6) u70 70),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2623,Z3439⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3990 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R (R Z4899 u8 8) u56 56) u72 72),Z995,Z995⟩,⟨(R u121 Z2096 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2824⟩,⟨⟨(R u65 Z441 65),Z4242,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1203,(R (R Z5713 u36 36) u56 56),Z1203,Z1203⟩,Z2339,(R Z3074 u59 59)⟩,⟨⟨(R Z615 u108 108),Z4596,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 Z1528 94),(R (R Z6867 u44 44) u108 108),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R Z2485 u104 104),Z3257⟩,⟨⟨Z777,(R (R Z4794 u8 8) u72 72),Z777,Z777⟩,⟨Z1657,(R (R Z7000 u6 6) u70 70),Z1657,Z1657⟩,Z2662,Z3579⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4023 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1027 82),Z5158,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2152,(R (R Z7776 u44 44) u108 108),Z2152,Z2152⟩,Z2886⟩,⟨⟨Z488,Z4322,Z488,Z488⟩,⟨(R Z1252 u72 72),(R Z5772 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2374,(R u57 Z3118 57)⟩,⟨⟨Z678,Z4688,Z678,Z678⟩,⟨(R u94 Z1547 94),(R (R Z6899 u6 6) u70 70),(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2553,Z3283⟩,⟨⟨Z810,(R (R (R Z4816 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨Z1755,(R (R Z7024 u6 6) u70 70),Z1755,Z1755⟩,Z2693,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5366,Z1095,Z1095⟩,⟨(R (R Z2195 u44 44) u59 59),Z7836,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u57 Z2916 57)⟩,⟨⟨Z512,Z4410,Z512,Z512⟩,⟨(R u91 Z1388 91),(R Z5843 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2404 u39 39) u175 175),Z3175⟩,⟨⟨Z726,(R (R Z4736 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1580 91),(R (R Z6922 u6 6) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u82 Z2582 82),Z3308⟩,⟨⟨(R u82 Z910 82),(R (R Z4853 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1817 u103 103),Z7109,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u101 Z2729 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),(R (R Z4884 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),Z7334,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2795⟩,⟨⟨Z300,(R Z4176 u56 56),Z300,Z300⟩,⟨Z1183,Z5488,Z1183,Z1183⟩,(R u101 Z2304 101),(R u121 Z2973 121)⟩,⟨⟨(R Z588 u44 44),Z4546,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z6724 u6 6) u44 44) u70 70) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2445,Z3211⟩,⟨⟨Z763,(R (R Z4767 u8 8) u72 72),Z763,Z763⟩,⟨Z1640,(R (R Z6976 u6 6) u70 70),Z1640,Z1640⟩,Z2632,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3998 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R (R Z4903 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u121 Z2109 121),Z7647,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R (R Z2831 u39 39) u56 56) u183 183)⟩,⟨⟨(R Z455 u89 89),Z4250,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R Z5734 u56 56),(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,Z2348,Z3096⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4640,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u94 Z1533 94),Z6881,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u57 Z2493 57),(R Z3262 u123 123)⟩,⟨⟨Z787,(R (R Z4800 u8 8) u72 72),Z787,Z787⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7005 u6 6) u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2677,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4032 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1031 82),Z5175,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2163,(R (R Z7780 u44 44) u108 108),Z2163,Z2163⟩,Z2892⟩,⟨⟨Z497,Z4342,Z497,Z497⟩,⟨(R (R Z1330 u25 25) u30 30),(R Z5776 u36 36),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,Z2379,(R u121 Z3138 121)⟩,⟨⟨(R u94 Z700 94),(R Z4710 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1551 94),(R (R Z6905 u6 6) u70 70),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R Z2563 u18 18),Z3293⟩,⟨⟨Z822,(R (R (R Z4822 u8 8) u56 56) u72 72),Z822,Z822⟩,⟨Z1762,(R (R Z7028 u6 6) u70 70),Z1762,Z1762⟩,Z2697,Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1136 94),(R Z5377 u36 36),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2214,(R u121 Z2932 121)⟩,⟨⟨(R Z534 u139 139),(R Z4432 u36 36),(R Z534 u139 139),(R Z534 u139 139)⟩,⟨(R u27 Z1395 27),Z5850,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2414,(R Z3183 u30 30)⟩,⟨⟨Z732,(R (R Z4744 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1590 91),(R (R Z6927 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u82 Z2586 82),Z3312⟩,⟨⟨(R u82 Z920 82),(R (R Z4857 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1860,Z7144,Z1860,Z1860⟩,(R u101 Z2740 101),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3974 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),(R (R Z4888 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1937 101),(R (R Z7378 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2800⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4184,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z5492,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u101 Z2313 101),(R u121 Z2977 121)⟩,⟨⟨Z593,(R Z4564 u36 36),Z593,Z593⟩,⟨Z1446,(R (R Z6728 u6 6) u70 70),Z1446,Z1446⟩,(R u40 Z2455 40),(R Z3233 u59 59)⟩,⟨⟨Z768,(R (R Z4779 u8 8) u72 72),Z768,Z768⟩,⟨(R u94 Z1644 94),(R (R Z6980 u6 6) u70 70),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2642 u123 123),Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4006 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1014,(R Z5038 u56 56),Z1014,Z1014⟩,⟨Z2126,(R (R Z7667 u44 44) u108 108),Z2126,Z2126⟩,Z2841⟩,⟨⟨Z475,Z4270,Z475,Z475⟩,⟨Z1232,(R Z5747 u56 56),Z1232,Z1232⟩,(R (R Z2355 u38 38) u174 174),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z665,(R Z4660 u56 56),Z665,Z665⟩,⟨(R u94 Z1538 94),(R (R Z6889 u6 6) u70 70),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u121 Z2529 121),Z3267⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4806 u8 8) u72 72),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1712,(R (R (R (R Z7016 u6 6) u44 44) u70 70) u108 108),Z1712,Z1712⟩,Z2684,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4038 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,(R Z5189 u56 56),Z1035,Z1035⟩,⟨(R Z2167 u108 108),(R (R Z7822 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z2900⟩,⟨⟨Z501,Z4366,Z501,Z501⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R Z5784 u36 36) u56 56),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,Z2388,(R u121 Z3149 121)⟩,⟨⟨(R u94 Z707 94),(R Z4720 u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1558 27),(R (R Z6911 u6 6) u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2568,Z3299⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R Z7032 u6 6) u70 70),(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R (R Z1787 u36 36) u39 39) u163 163)⟩,(R u37 Z2706 37),Z3775⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),Z4126,(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1150 21),(R Z5399 u56 56),(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R (R Z2221 u108 108) u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z548 91),Z4460,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),(R Z5857 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2421,(R u94 Z3193 94)⟩,⟨⟨Z747,(R (R Z4755 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1597 91),(R (R Z6931 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2597,Z3316⟩,⟨⟨(R u82 Z924 82),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1868 u108 108),(R (R Z7156 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2771,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3982 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4895 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2067 57),Z7447,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2804⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,Z5535,Z1199,Z1199⟩,(R u101 Z2322 101),(R u121 Z2981 121)⟩,⟨⟨Z605,(R (R Z4576 u36 36) u56 56),Z605,Z605⟩,⟨(R u94 Z1477 94),(R (R Z6841 u44 44) u108 108),(R u94 Z1477 94),(R u94 Z1477 94)⟩,Z2471,Z3246⟩,⟨⟨Z773,(R (R Z4788 u8 8) u72 72),Z773,Z773⟩,⟨(R u94 Z1648 94),(R (R Z6996 u6 6) u70 70),(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2647,Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4014 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1021,Z5108,Z1021,Z1021⟩,⟨Z2137,Z7740,Z2137,Z2137⟩,(R Z2855 u103 103)⟩,⟨⟨(R Z482 u138 138),(R Z4300 u56 56),(R Z482 u138 138),(R Z482 u138 138)⟩,⟨(R Z1248 u72 72),Z5752,(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2366,(R u57 Z3110 57)⟩,⟨⟨Z670,Z4668,Z670,Z670⟩,⟨(R u94 Z1542 94),(R (R Z6895 u6 6) u70 70),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2542,Z3274⟩,⟨⟨Z804,(R (R Z4811 u8 8) u72 72),Z804,Z804⟩,⟨Z1749,(R (R (R (R Z7020 u6 6) u44 44) u70 70) u108 108),Z1749,Z1749⟩,Z2688,Z3712⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4046 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5294 u56 56),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨Z2181,(R (R Z7829 u44 44) u108 108),Z2181,Z2181⟩,(R Z2909 u104 104)⟩,⟨⟨Z508,Z4400,Z508,Z508⟩,⟨(R u91 Z1379 91),Z5800,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2395,Z3160⟩,⟨⟨(R u94 Z716 94),Z4728,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u27 Z1565 27),(R (R Z6915 u6 6) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u82 Z2577 82),Z3304⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4844 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1811,Z7056,Z1811,Z1811⟩,(R u37 Z2714 37),Z3786⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4146,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1156,(R Z5408 u56 56),Z1156,Z1156⟩,(R u37 Z2284 37),(R u57 Z2949 57)⟩,⟨⟨(R u91 Z557 91),Z4508,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),(R Z5871 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2432 u103 103),Z3198⟩,⟨⟨Z753,(R (R Z4759 u8 8) u72 72),Z753,Z753⟩,⟨Z1623,(R (R Z6940 u6 6) u70 70),Z1623,Z1623⟩,(R Z2615 u59 59),Z3432⟩,⟨⟨(R u82 Z931 82),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R Z7231 u44 44) u108 108),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165)⟩,Z2780,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R (R Z4878 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1898 101),Z7280,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2792⟩,⟨⟨(R Z193 u72 72),Z4166,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1180,Z5461,Z1180,Z1180⟩,(R u37 Z2294 37),(R u57 Z2954 57)⟩,⟨⟨Z570,(R Z4539 u56 56),Z570,Z570⟩,⟨(R u91 Z1424 91),(R (R Z6719 u6 6) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2438,(R u94 Z3203 94)⟩,⟨⟨Z759,(R (R (R Z4764 u8 8) u56 56) u72 72),Z759,Z759⟩,⟨Z1631,(R (R Z6972 u6 6) u70 70),Z1631,Z1631⟩,Z2626,Z3456⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3992 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1006,Z1006⟩,⟨(R u121 Z2100 121),Z7478,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R (R Z2827 u39 39) u56 56) u183 183)⟩,⟨⟨(R u65 Z443 65),Z4244,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,(R Z5714 u36 36),Z1206,Z1206⟩,Z2341,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z616 u108 108),(R Z4608 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1529 94),Z6869,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R (R Z2486 u104 104) u108 108),(R Z3258 u123 123)⟩,⟨⟨Z780,(R (R (R Z4795 u8 8) u56 56) u72 72),Z780,Z780⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7002 u6 6) u44 44) u70 70) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2674,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4024 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1028 82),Z5165,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2160,(R (R Z7777 u44 44) u108 108),Z2160,Z2160⟩,Z2887⟩,⟨⟨Z489,Z4326,Z489,Z489⟩,⟨(R Z1253 u72 72),(R Z5773 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2376,(R u121 Z3132 121)⟩,⟨⟨Z684,(R Z4696 u56 56),Z684,Z684⟩,⟨(R u94 Z1548 94),(R (R Z6900 u6 6) u70 70),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2555,(R (R Z3288 u56 56) u192 192)⟩,⟨⟨Z813,(R (R Z4819 u8 8) u72 72),Z813,Z813⟩,⟨Z1759,(R (R Z7025 u6 6) u70 70),Z1759,Z1759⟩,Z2694,Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1099 21),Z5370,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2207,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z518 27),Z4412,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),(R Z5847 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2406 u39 39) u175 175),(R Z3180 u30 30)⟩,⟨⟨Z728,(R (R Z4737 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1584 91),(R (R Z6923 u6 6) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u82 Z2583 82),Z3309⟩,⟨⟨(R u82 Z911 82),(R (R Z4854 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1847,(R (R Z7111 u44 44) u108 108),Z1847,Z1847⟩,(R u101 Z2732 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),(R (R Z7336 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2796⟩,⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),Z4178,(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1184,Z5489,Z1184,Z1184⟩,(R u101 Z2307 101),(R u121 Z2974 121)⟩,⟨⟨(R Z589 u44 44),Z4550,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1428 91),(R (R Z6725 u6 6) u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u40 Z2449 40),Z3219⟩,⟨⟨Z764,(R (R (R Z4774 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1641,(R (R Z6977 u6 6) u70 70),Z1641,Z1641⟩,Z2633,Z3508⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4000 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1011 u18 18),(R Z4956 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2112,(R (R Z7653 u44 44) u108 108),Z2112,Z2112⟩,Z2834⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨(R (R (R Z1226 u8 8) u56 56) u152 152),Z5735,(R (R (R Z1226 u8 8) u56 56) u152 152),(R (R (R Z1226 u8 8) u56 56) u152 152)⟩,(R (R Z2350 u38 38) u174 174),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4644,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u94 Z1534 94),(R (R Z6884 u6 6) u70 70),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R Z2511 u177 177),(R Z3263 u123 123)⟩,⟨⟨Z789,(R (R Z4802 u8 8) u72 72),Z789,Z789⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7006 u6 6) u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2679,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1032,Z5176,Z1032,Z1032⟩,⟨(R Z2164 u108 108),(R (R Z7781 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2894⟩,⟨⟨Z498,(R Z4354 u56 56),Z498,Z498⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R Z5779 u36 36) u56 56),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,Z2380,(R u121 Z3142 121)⟩,⟨⟨Z701,(R Z4712 u56 56),Z701,Z701⟩,⟨(R u94 Z1552 94),(R (R Z6907 u6 6) u70 70),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R Z2564 u18 18),Z3294⟩,⟨⟨(R Z824 u72 72),(R (R Z4823 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1763,(R (R Z7029 u6 6) u70 70),Z1763,Z1763⟩,Z2699,Z3737⟩⟩,⟨⟨⟨Z141,(R Z4108 u56 56),Z141,Z141⟩,⟨(R u94 (R u82 Z1139 82) 94),(R (R Z5378 u36 36) u56 56),(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,(R (R Z2217 u108 108) u123 123),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z541 91),Z4436,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1396 27),Z5851,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2415,(R Z3184 u30 30)⟩,⟨⟨Z733,(R (R (R Z4747 u8 8) u56 56) u72 72),Z733,Z733⟩,⟨(R u91 Z1591 91),(R (R Z6928 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u82 Z2587 82),Z3313⟩,⟨⟨(R u82 Z921 82),(R (R Z4858 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7153 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2748 u85 85),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3976 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),(R (R Z7382 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2801⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4186,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1196 u85 85),Z5506,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2316 101),(R u121 Z2978 121)⟩,⟨⟨Z596,(R Z4568 u36 36),Z596,Z596⟩,⟨Z1447,(R (R Z6729 u6 6) u70 70),Z1447,Z1447⟩,(R Z2458 u44 44),(R Z3234 u59 59)⟩,⟨⟨Z770,(R (R Z4783 u8 8) u72 72),Z770,Z770⟩,⟨(R u94 Z1645 94),(R (R Z6992 u6 6) u70 70),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R Z2644 u123 123),Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4008 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z1016 82),Z5066,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2134,(R (R Z7671 u44 44) u108 108),Z2134,Z2134⟩,Z2845⟩,⟨⟨Z478,Z4272,Z478,Z478⟩,⟨Z1236,(R Z5748 u56 56),Z1236,Z1236⟩,Z2356,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z666,Z4662,Z666,Z666⟩,⟨(R u94 Z1539 94),(R (R Z6891 u6 6) u70 70),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u121 Z2532 121),Z3268⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R Z4808 u8 8) u72 72),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R (R Z7017 u6 6) u44 44) u70 70) u108 108),(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,Z2685,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4040 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1040,Z5191,Z1040,Z1040⟩,⟨Z2168,(R (R Z7825 u44 44) u108 108),Z2168,Z2168⟩,Z2903⟩,⟨⟨Z504,Z4372,Z504,Z504⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R Z5785 u36 36) u56 56),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,Z2389,(R u121 Z3150 121)⟩,⟨⟨(R u94 Z709 94),Z4722,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1559 27),(R (R Z6912 u6 6) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u82 Z2571 82),Z3301⟩,⟨⟨(R Z828 u72 72),(R (R Z4831 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R Z7033 u6 6) u70 70),(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R (R Z1788 u36 36) u39 39) u163 163)⟩,(R u37 Z2708 37),Z3776⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),Z4130,(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1151 21),Z5400,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2276,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z550 91),(R Z4476 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R Z5863 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2427,(R u94 Z3194 94)⟩,⟨⟨Z749,(R (R Z4756 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1598 91),(R (R Z6934 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2600,Z3337⟩,⟨⟨(R u82 Z925 82),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7157 u44 44) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3984 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R Z4896 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2070 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2805⟩,⟨⟨(R u1 Z411 1),Z4210,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1200 u85 85),(R Z5634 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2325,(R u121 Z2982 121)⟩,⟨⟨Z608,(R Z4580 u36 36),Z608,Z608⟩,⟨(R u94 Z1483 94),Z6855,(R u94 Z1483 94),(R u94 Z1483 94)⟩,Z2477,Z3247⟩,⟨⟨Z774,(R (R (R Z4789 u8 8) u36 36) u72 72),Z774,Z774⟩,⟨Z1649,(R (R Z6997 u6 6) u70 70),Z1649,Z1649⟩,Z2649,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4016 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,Z5141,Z1022,Z1022⟩,⟨(R Z2140 u44 44),(R (R Z7750 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z2856 u103 103)⟩,⟨⟨(R Z483 u138 138),Z4304,(R Z483 u138 138),(R Z483 u138 138)⟩,⟨Z1249,(R (R Z5764 u36 36) u56 56),Z1249,Z1249⟩,Z2367,(R u57 Z3111 57)⟩,⟨⟨Z671,Z4670,Z671,Z671⟩,⟨(R u94 Z1543 94),(R (R Z6896 u6 6) u70 70),(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2544,Z3276⟩,⟨⟨Z806,(R (R Z4813 u8 8) u72 72),Z806,Z806⟩,⟨Z1750,(R (R (R (R Z7021 u6 6) u44 44) u70 70) u108 108),Z1750,Z1750⟩,Z2690,Z3713⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4048 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z5320,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨Z2188,(R (R Z7830 u44 44) u108 108),Z2188,Z2188⟩,(R Z2910 u104 104)⟩,⟨⟨Z509,Z4404,Z509,Z509⟩,⟨(R u91 Z1380 91),(R Z5813 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2398,Z3166⟩,⟨⟨(R Z719 u70 70),Z4730,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u27 Z1566 27),(R (R Z6916 u6 6) u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2578,Z3305⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1812 u103 103),(R (R Z7061 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u37 (R u21 Z2716 21) 37),Z3787⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4150 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,(R Z5412 u56 56),Z1158,Z1158⟩,(R u37 Z2285 37),(R u57 Z2950 57)⟩,⟨⟨(R u91 Z558 91),(R Z4516 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),(R (R Z6713 u6 6) u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2433 u103 103),(R u94 Z3199 94)⟩,⟨⟨Z754,(R (R Z4760 u8 8) u72 72),Z754,Z754⟩,⟨Z1626,(R (R Z6941 u6 6) u70 70),Z1626,Z1626⟩,(R Z2616 u59 59),Z3433⟩,⟨⟨(R u82 Z932 82),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z1890 101),(R (R Z7272 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2781,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),(R (R Z4882 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),(R (R Z7300 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2793⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4170,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1181,Z5462,Z1181,Z1181⟩,(R u37 Z2296 37),(R u57 Z2955 57)⟩,⟨⟨Z576,(R Z4540 u56 56),Z576,Z576⟩,⟨(R u91 Z1425 91),(R (R Z6721 u6 6) u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u40 Z2443 40),(R u94 Z3204 94)⟩,⟨⟨Z760,(R (R Z4765 u8 8) u72 72),Z760,Z760⟩,⟨(R u94 Z1634 94),(R (R Z6973 u6 6) u70 70),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2627,Z3460⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3994 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,(R (R Z4901 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u121 Z2102 121),Z7482,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R (R Z2829 u39 39) u56 56) u183 183)⟩,⟨⟨(R u65 Z447 65),Z4246,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,Z5718,Z1212,Z1212⟩,Z2342,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R Z617 u108 108),Z4612,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1531 94),Z6873,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R (R Z2487 u104 104) u108 108),(R Z3259 u123 123)⟩,⟨⟨Z783,(R (R Z4796 u8 8) u72 72),Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7003 u6 6) u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2675,Z3591⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4026 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1029 82),Z5172,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2161,(R (R Z7778 u44 44) u108 108),Z2161,Z2161⟩,Z2889⟩,⟨⟨Z491,Z4334,Z491,Z491⟩,⟨Z1307,(R Z5774 u36 36),Z1307,Z1307⟩,Z2377,(R u121 Z3136 121)⟩,⟨⟨(R Z694 u30 30),Z4700,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1549 94),(R (R Z6901 u6 6) u70 70),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2558,Z3291⟩,⟨⟨Z816,(R (R Z4820 u8 8) u72 72),Z816,Z816⟩,⟨Z1760,(R (R Z7026 u6 6) u70 70),Z1760,Z1760⟩,Z2695,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u82 Z1132 82) 94),Z5372,(R u94 (R u82 Z1132 82) 94),(R u94 (R u82 Z1132 82) 94)⟩,Z2209,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u27 Z522 27),Z4414,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5848 u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R Z2407 u39 39) u175 175),(R Z3181 u30 30)⟩,⟨⟨Z729,(R (R Z4740 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6925 u6 6) u44 44) u70 70) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2584,Z3310⟩,⟨⟨(R u82 Z913 82),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1848,Z7113,Z1848,Z1848⟩,(R u101 Z2734 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),(R (R Z4886 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u103 103),Z7338,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2797⟩,⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),Z4180,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1193,(R Z5490 u56 56),Z1193,Z1193⟩,(R u101 Z2310 101),(R u121 Z2975 121)⟩,⟨⟨(R Z590 u44 44),(R Z4556 u36 36),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z6726 u6 6) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u40 Z2450 40),Z3231⟩,⟨⟨Z765,(R (R Z4776 u8 8) u72 72),Z765,Z765⟩,⟨Z1642,(R (R Z6978 u6 6) u70 70),Z1642,Z1642⟩,Z2639,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1012 u18 18),Z4988,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z2117,Z7654,Z2117,Z2117⟩,Z2837⟩,⟨⟨Z471,Z4258,Z471,Z471⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z5736,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,(R (R Z2351 u38 38) u174 174),(R Z3100 u123 123)⟩,⟨⟨Z647,Z4652,Z647,Z647⟩,⟨(R u94 Z1536 94),(R (R Z6885 u6 6) u70 70),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u121 Z2516 121),Z3264⟩,⟨⟨Z793,(R (R (R Z4803 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7007 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2680,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1033,Z5177,Z1033,Z1033⟩,⟨(R Z2165 u108 108),Z7793,(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2896⟩,⟨⟨Z499,Z4358,Z499,Z499⟩,⟨(R u94 Z1345 94),(R Z5780 u36 36),(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2381,(R u121 Z3143 121)⟩,⟨⟨(R u94 Z703 94),(R Z4714 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1553,(R (R Z6908 u6 6) u70 70),Z1553,Z1553⟩,(R Z2565 u18 18),Z3295⟩,⟨⟨(R Z825 u72 72),(R (R Z4824 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1765,(R (R Z7030 u6 6) u70 70),Z1765,Z1765⟩,Z2700,Z3758⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),Z4112,(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨Z1148,(R Z5379 u36 36),Z1148,Z1148⟩,(R (R Z2219 u108 108) u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u91 Z544 91),Z4442,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z5852,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2418,(R u94 Z3188 94)⟩,⟨⟨Z739,(R (R Z4753 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1592 91),(R (R Z6929 u6 6) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2588,Z3314⟩,⟨⟨(R u82 Z922 82),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7154 u44 44) u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2753,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3978 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R (R Z4891 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1957 u70 70) u104 104),Z7425,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,Z2802⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4194,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1197 u85 85),Z5507,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2317 101),(R u121 Z2979 121)⟩,⟨⟨Z602,(R Z4572 u36 36),Z602,Z602⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z6730 u6 6) u70 70),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,Z2464,Z3239⟩,⟨⟨Z771,(R (R Z4785 u8 8) u72 72),Z771,Z771⟩,⟨(R u94 Z1646 94),(R (R (R (R Z6994 u6 6) u44 44) u70 70) u108 108),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R Z2645 u123 123),Z3568⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1018 82),Z5081,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2135,(R (R Z7672 u44 44) u108 108),Z2135,Z2135⟩,Z2850⟩,⟨⟨(R Z480 u138 138),(R Z4276 u36 36),(R Z480 u138 138),(R Z480 u138 138)⟩,⟨Z1242,Z5750,Z1242,Z1242⟩,Z2361,Z3105⟩,⟨⟨Z668,Z4664,Z668,Z668⟩,⟨(R u94 Z1540 94),(R (R Z6892 u6 6) u70 70),(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2537,Z3270⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R (R (R Z7018 u6 6) u44 44) u70 70) u108 108),(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R (R Z1734 u36 36) u38 38) u162 162)⟩,Z2686,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4042 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1044 21),(R Z5204 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2169 u108 108),(R (R Z7826 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R Z2906 u104 104)⟩,⟨⟨Z506,Z4378,Z506,Z506⟩,⟨(R u94 Z1352 94),(R Z5798 u56 56),(R u94 Z1352 94),(R u94 Z1352 94)⟩,Z2392,Z3155⟩,⟨⟨Z710,Z4724,Z710,Z710⟩,⟨(R u27 Z1560 27),(R (R Z6913 u6 6) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2573,Z3302⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1799,(R (R Z7034 u6 6) u70 70),Z1799,Z1799⟩,(R u37 (R u21 Z2710 21) 37),Z3780⟩⟩,⟨⟨⟨Z176,Z4134,Z176,Z176⟩,⟨(R u21 Z1152 21),Z5401,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u37 Z2278 37),(R u57 Z2947 57)⟩,⟨⟨(R u91 Z554 91),(R Z4500 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),(R Z5869 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2429 u103 103),Z3195⟩,⟨⟨Z751,(R (R Z4757 u8 8) u72 72),Z751,Z751⟩,⟨Z1606,(R (R Z6936 u6 6) u70 70),Z1606,Z1606⟩,Z2606,Z3339⟩,⟨⟨(R u82 Z929 82),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7168,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3986 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z4897 u8 8) u72 72),Z985,Z985⟩,⟨(R u57 Z2076 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2806⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,Z5673,Z1201,Z1201⟩,Z2329,Z2998⟩,⟨⟨(R Z613 u108 108),(R Z4584 u36 36),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6865 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R (R Z2482 u104 104) u108 108),Z3251⟩,⟨⟨Z775,(R (R Z4792 u8 8) u72 72),Z775,Z775⟩,⟨Z1651,(R (R Z6998 u6 6) u70 70),Z1651,Z1651⟩,Z2651,Z3574⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4020 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1025,(R Z5144 u56 56),Z1025,Z1025⟩,⟨Z2148,(R (R Z7751 u44 44) u108 108),Z2148,Z2148⟩,(R Z2857 u103 103)⟩,⟨⟨(R Z484 u138 138),Z4308,(R Z484 u138 138),(R Z484 u138 138)⟩,⟨(R Z1250 u72 72),(R (R Z5770 u36 36) u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2368,(R u57 Z3112 57)⟩,⟨⟨Z672,Z4672,Z672,Z672⟩,⟨(R u94 Z1544 94),(R (R Z6897 u6 6) u70 70),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2547,Z3277⟩,⟨⟨Z807,(R (R Z4814 u8 8) u72 72),Z807,Z807⟩,⟨Z1751,(R (R Z7022 u6 6) u70 70),Z1751,Z1751⟩,Z2691,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z5333,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7831 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z2911 u104 104)⟩,⟨⟨Z510,(R Z4406 u56 56),Z510,Z510⟩,⟨(R u91 Z1381 91),Z5815,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2401,Z3169⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u27 Z1571 27),(R (R Z6917 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2579,Z3306⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4851 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1813 u103 103),(R (R Z7075 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u37 (R u21 Z2719 21) 37),Z3789⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4152 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1160 21),Z5415,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u37 Z2287 37),(R u57 Z2951 57)⟩,⟨⟨Z560,Z4526,Z560,Z560⟩,⟨(R u91 Z1421 91),(R (R Z6714 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2434 u103 103),(R u94 Z3200 94)⟩,⟨⟨Z755,(R (R Z4761 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1627 u30 30),(R (R Z6942 u6 6) u70 70),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R Z2618 u59 59),Z3434⟩,⟨⟨(R u82 Z933 82),(R (R Z4869 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 Z1891 101),(R (R Z7275 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2784,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z945 27),(R (R Z4883 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z7333,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2794⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4174 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1182,Z5463,Z1182,Z1182⟩,Z2299,(R u57 Z2956 57)⟩,⟨⟨Z582,Z4542,Z582,Z582⟩,⟨(R u91 Z1426 91),(R (R Z6722 u6 6) u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u40 Z2444 40),Z3205⟩,⟨⟨Z761,(R (R Z4766 u8 8) u72 72),Z761,Z761⟩,⟨(R u94 Z1635 94),(R (R (R (R Z6975 u6 6) u44 44) u70 70) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2630,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3996 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R (R Z4902 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u121 Z2106 121),(R (R Z7645 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R (R Z2830 u39 39) u56 56) u183 183)⟩,⟨⟨(R u65 Z450 65),Z4248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z5732,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,Z2345,Z3093⟩,⟨⟨Z621,(R Z4636 u56 56),Z621,Z621⟩,⟨(R u94 Z1532 94),Z6877,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u57 Z2490 57),(R Z3260 u123 123)⟩,⟨⟨Z784,(R (R Z4797 u8 8) u72 72),Z784,Z784⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7004 u6 6) u70 70),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2676,Z3593⟩⟩,⟨⟨⟨Z88,(R (R Z4028 u8 8) u72 72),Z88,Z88⟩,⟨(R u82 Z1030 82),(R Z5174 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2162,(R (R Z7779 u44 44) u108 108),Z2162,Z2162⟩,Z2890⟩,⟨⟨Z495,Z4338,Z495,Z495⟩,⟨(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R Z5775 u36 36) u56 56),(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R (R Z1329 u18 18) u25 25) u30 30)⟩,Z2378,(R u121 Z3137 121)⟩,⟨⟨Z698,Z4704,Z698,Z698⟩,⟨(R u94 Z1550 94),(R (R Z6902 u6 6) u70 70),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2562,Z3292⟩,⟨⟨Z819,(R (R Z4821 u8 8) u72 72),Z819,Z819⟩,⟨Z1761,(R (R Z7027 u6 6) u70 70),Z1761,Z1761⟩,Z2696,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4084 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1134 82),(R Z5376 u36 36),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2211,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z531 27),Z4416,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,(R Z5849 u56 56),Z1394,Z1394⟩,Z2411,(R Z3182 u30 30)⟩,⟨⟨Z731,(R (R (R Z4741 u8 8) u36 36) u72 72),Z731,Z731⟩,⟨(R u91 Z1586 91),(R (R Z6926 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u82 Z2585 82),Z3311⟩,⟨⟨(R u82 Z918 82),(R (R Z4856 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1854,(R (R Z7138 u44 44) u108 108),Z1854,Z1854⟩,(R u101 Z2738 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),(R (R Z4887 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1936 101),(R (R Z7363 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2798⟩,⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),Z4182,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1194,Z5491,Z1194,Z1194⟩,(R u101 Z2311 101),(R u121 Z2976 121)⟩,⟨⟨Z592,(R Z4560 u36 36),Z592,Z592⟩,⟨(R u91 Z1430 91),(R (R Z6727 u6 6) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2451,(R Z3232 u59 59)⟩,⟨⟨Z766,(R (R Z4777 u8 8) u72 72),Z766,Z766⟩,⟨(R u94 Z1643 94),(R (R Z6979 u6 6) u70 70),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R Z2641 u123 123),Z3515⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4004 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1013 u18 18),(R Z5019 u36 36),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2122,Z7656,Z2122,Z2122⟩,Z2839⟩,⟨⟨Z472,Z4260,Z472,Z472⟩,⟨Z1231,Z5737,Z1231,Z1231⟩,(R (R Z2353 u38 38) u174 174),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z650,(R Z4658 u56 56),Z650,Z650⟩,⟨(R u94 Z1537 94),(R (R Z6886 u6 6) u70 70),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u121 Z2525 121),Z3265⟩,⟨⟨Z796,(R (R Z4805 u8 8) u72 72),Z796,Z796⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7008 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2681,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1034,(R Z5187 u56 56),Z1034,Z1034⟩,⟨(R Z2166 u108 108),(R (R Z7818 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2898⟩,⟨⟨Z500,Z4362,Z500,Z500⟩,⟨(R u82 Z1347 82),(R (R Z5783 u36 36) u56 56),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2382,(R u121 Z3144 121)⟩,⟨⟨Z704,(R Z4716 u56 56),Z704,Z704⟩,⟨(R u27 Z1554 27),(R (R (R (R Z6910 u6 6) u44 44) u70 70) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2567 u18 18),Z3296⟩,⟨⟨Z826,(R (R Z4827 u8 8) u72 72),Z826,Z826⟩,⟨(R (R (R Z1786 u36 36) u39 39) u163 163),(R (R Z7031 u6 6) u70 70),(R (R (R Z1786 u36 36) u39 39) u163 163),(R (R (R Z1786 u36 36) u39 39) u163 163)⟩,(R u37 Z2703 37),Z3763⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),Z4124,(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1149 21),Z5397,(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R (R Z2220 u108 108) u123 123),(R u121 Z2940 121)⟩,⟨⟨(R u91 Z546 91),(R Z4456 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),(R Z5853 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2420,Z3192⟩,⟨⟨Z742,(R (R Z4754 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1596 91),(R (R Z6930 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2594,Z3315⟩,⟨⟨(R u82 Z923 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1867 u104 104),(R (R Z7155 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2758,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3980 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2064,(R (R Z7427 u44 44) u108 108),Z2064,Z2064⟩,Z2803⟩,⟨⟨(R Z352 u103 103),Z4204,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1198 u85 85),Z5508,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2320 101),(R u121 Z2980 121)⟩,⟨⟨Z603,(R (R Z4574 u36 36) u56 56),Z603,Z603⟩,⟨(R u94 Z1476 94),(R (R Z6741 u44 44) u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2465,Z3245⟩,⟨⟨Z772,(R (R Z4787 u8 8) u72 72),Z772,Z772⟩,⟨(R u94 Z1647 94),(R (R Z6995 u6 6) u70 70),(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R Z2646 u123 123),Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1019 82),Z5095,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2136,Z7673,Z2136,Z2136⟩,(R Z2853 u103 103)⟩,⟨⟨(R Z481 u138 138),Z4286,(R Z481 u138 138),(R Z481 u138 138)⟩,⟨Z1245,Z5751,Z1245,Z1245⟩,Z2362,(R u57 Z3106 57)⟩,⟨⟨Z669,Z4666,Z669,Z669⟩,⟨(R u94 Z1541 94),(R (R (R (R Z6894 u6 6) u44 44) u70 70) u108 108),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2541,Z3271⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z4810 u8 8) u72 72),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R (R (R Z7019 u6 6) u44 44) u70 70) u108 108),(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R (R Z1735 u36 36) u38 38) u162 162)⟩,Z2687,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4044 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1046 21),(R (R Z5273 u36 36) u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2170,(R (R Z7827 u44 44) u108 108),Z2170,Z2170⟩,(R Z2908 u104 104)⟩,⟨⟨Z507,Z4380,Z507,Z507⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5799,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2394,Z3158⟩,⟨⟨(R u94 Z713 94),Z4726,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1564 27),(R (R Z6914 u6 6) u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u82 Z2574 82),Z3303⟩,⟨⟨Z830,(R (R Z4842 u8 8) u72 72),Z830,Z830⟩,⟨Z1801,(R (R Z7046 u44 44) u108 108),Z1801,Z1801⟩,(R u37 Z2712 37),Z3784⟩⟩,⟨⟨⟨Z187,Z4140,Z187,Z187⟩,⟨Z1154,(R Z5404 u56 56),Z1154,Z1154⟩,(R u37 Z2281 37),(R u57 Z2948 57)⟩,⟨⟨(R u91 Z555 91),Z4504,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),(R Z5870 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2430 u103 103),(R u94 Z3197 94)⟩,⟨⟨Z752,(R (R (R Z4758 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1614,(R (R (R (R Z6939 u6 6) u44 44) u70 70) u108 108),Z1614,Z1614⟩,Z2613,Z3341⟩,⟨⟨(R u82 Z930 82),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1885 37),Z7182,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3988 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R (R Z4898 u8 8) u56 56) u72 72),Z989,Z989⟩,⟨(R u121 Z2093 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2821⟩,⟨⟨(R u65 Z437 65),(R Z4240 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1202,(R Z5710 u36 36),Z1202,Z1202⟩,Z2335,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R Z614 u108 108),(R Z4588 u36 36),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 Z1527 94),(R (R Z6866 u44 44) u108 108),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R (R Z2483 u104 104) u108 108),Z3252⟩,⟨⟨Z776,(R (R Z4793 u8 8) u72 72),Z776,Z776⟩,⟨Z1652,(R (R Z6999 u6 6) u70 70),Z1652,Z1652⟩,Z2656,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4022 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1026 82),(R Z5150 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z2150,(R (R Z7753 u44 44) u108 108),Z2150,Z2150⟩,(R Z2858 u103 103)⟩,⟨⟨(R Z485 u138 138),Z4314,(R Z485 u138 138),(R Z485 u138 138)⟩,⟨(R Z1251 u72 72),(R Z5771 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2371,(R u57 Z3117 57)⟩,⟨⟨Z675,(R Z4680 u56 56),Z675,Z675⟩,⟨(R u94 Z1545 94),(R (R Z6898 u6 6) u70 70),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2552,Z3280⟩,⟨⟨Z809,(R (R Z4815 u8 8) u72 72),Z809,Z809⟩,⟨Z1752,(R (R Z7023 u6 6) u70 70),Z1752,Z1752⟩,Z2692,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5356,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7833,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u57 Z2915 57)⟩,⟨⟨Z511,(R Z4408 u56 56),Z511,Z511⟩,⟨(R u91 Z1387 91),(R Z5819 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2403 u39 39) u175 175),Z3172⟩,⟨⟨Z725,(R (R Z4733 u8 8) u72 72),Z725,Z725⟩,⟨(R u27 Z1572 27),(R (R Z6920 u6 6) u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u82 Z2580 82),Z3307⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4852 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1814 u103 103),Z7108,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u37 (R u21 Z2720 21) 37),Z3791⟩⟩,⟨⟨⟨Z191,Z4156,Z191,Z191⟩,⟨(R u21 Z1162 21),Z5417,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u37 Z2290 37),(R u57 Z2952 57)⟩,⟨⟨Z565,Z4536,Z565,Z565⟩,⟨(R u91 Z1422 91),(R (R Z6715 u6 6) u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2435,Z3201⟩,⟨⟨Z757,(R (R Z4762 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1628 u30 30),(R (R Z6944 u6 6) u70 70),(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2621,Z3437⟩,⟨⟨(R u82 Z934 82),(R (R Z4874 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1892 101),(R (R Z7277 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2790,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25365 ok25365)
