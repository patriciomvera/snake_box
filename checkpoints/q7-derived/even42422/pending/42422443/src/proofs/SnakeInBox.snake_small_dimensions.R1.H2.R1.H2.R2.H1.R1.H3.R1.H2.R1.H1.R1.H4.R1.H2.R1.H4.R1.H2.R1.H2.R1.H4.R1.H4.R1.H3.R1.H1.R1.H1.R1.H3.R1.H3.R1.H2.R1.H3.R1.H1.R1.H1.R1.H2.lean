import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 1117002668952191000) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664488512300269574) (lf 1044909887320457224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127590573) (lf 140751448047696) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 900812294652502148) (lf 878297595049787416) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12483674274) (lf 9150620980841263448104) (lf 12483674274) (lf 12483674274)) (node (lf 1761367) (lf 891789696731414540) (lf 1761367) (lf 1761367)) (lf 1040503)) (node (node (lf 828750302635278472) (lf 1008922877850550356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482931) (lf 12013600776) (lf 1482931) (lf 1482931)) (node (lf 9298167940976408625308) (lf 720660606801412122) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841377)) (node (node (lf 105014032031887) (lf 13423198254) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 14764703795) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 8707655926492527198244) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 9150341751067296202780) (lf 6912598055) (lf 6912598055)) (node (lf 127557309112518) (lf 8707854069482969071624) (lf 127557309112518) (lf 127557309112518)) (node (lf 7315726417) (lf 8707854103567829532742) (lf 7315726417) (lf 7315726417))) (node (node (lf 9961448981879698046982) (lf 1144021518205829148) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 15906218149) (lf 7084387492795500675124) (lf 15906218149) (lf 15906218149)) (node (lf 6510272537) (lf 8117504218126684389388) (lf 6510272537) (lf 6510272537)) (lf 1153058410315186360)) (node (node (lf 2214830107) (lf 1144050657881211000) (lf 2214830107) (lf 2214830107)) (node (lf 93696104730989123072213014) (lf 1112511163147206668) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465621479638) (lf 108861986488346) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926620958785)) (node (node (lf 35736342732825) (lf 14228717652) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 999913478498795600) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099008067021611172) (lf 9445669804630327558180) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 89464347826477860678582308) (lf 8265096193911231774748) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027432077) (lf 5903651734897633214476) (lf 14027432077) (lf 14027432077)) (node (lf 2056437) (lf 9445777921807710224476) (lf 2056437) (lf 2056437))) (node (node (lf 3557007385) (lf 1116999921515298860) (lf 3557007385) (lf 3557007385)) (node (lf 105015240155279) (lf 1117002671636545600) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967087323) (lf 7674539167076483022862) (lf 14967087323) (lf 14967087323)) (lf 70926889492541)) (node (node (lf 4093878285) (lf 98966515908636) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 1062947927880466446) (lf 1515577) (lf 1515577)) (node (lf 6510321745) (lf 9445777885523826507802) (lf 6510321745) (lf 6510321745)) (lf 1157564758855778496)) (node (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 9445363544462503018504) (lf 12819226783) (lf 12819226783)) (node (lf 7047274537) (lf 8191246178216592326704) (lf 7047274537) (lf 7047274537)) (lf 3359035))) (node (node (node (lf 1188963496369373188) (lf 13087637548) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716705222793) (lf 900814494748737576) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027423944) (lf 6493992581253686394892) (lf 14027423944) (lf 14027423944)) (lf 8121131093)) (node (node (lf 10671546515) (lf 954870335869190202) (lf 10671546515) (lf 10671546515)) (node (lf 4362477613) (lf 1144050658216755320) (lf 4362477613) (lf 4362477613)) (node (lf 12839492374438441811996) (lf 9529950222) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1139548161054703836)) (node (node (lf 52229017165851) (lf 95668786282536) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526425) (lf 16577232932) (lf 12953526425) (lf 12953526425)) (node (lf 141302345474257) (lf 127554087092256) (lf 141302345474257) (lf 141302345474257)) (lf 3260685)) (node (node (lf 29140078338083) (lf 900812294651707416) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115288670369) (lf 738665109706276872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117020816129425608) (lf 17180917820) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260743)))) (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 9150539907251877609496) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 122054918258696) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554371768492) (lf 140752253354076) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1155085) (lf 1035935126880305176) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 8264952087519248678956) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631447) (lf 108861046964236) (lf 122609976631447) (lf 122609976631447)) (lf 2023655)) (node (node (lf 32437673631771) (lf 1035945575126450262) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 806222408020246540) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 90170288537626) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808577)) (node (node (lf 8191075032088930599054) (lf 138550545711156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 15570722920) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134604257418583777316) (lf 108862657576996) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 900814493943431196) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249747592) (lf 9445732839631948070920) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315529777) (lf 9445732873716808532038) (lf 7315529777) (lf 7315529777))) (node (node (lf 81605370723245044522893318) (lf 878300894658461736) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 8412580087702768582708) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120868889) (lf 8191345237617185357836) (lf 8120868889) (lf 8120868889)) (lf 8389615675)) (node (node (lf 1946378253) (lf 94568200896536) (lf 1946378253) (lf 1946378253)) (node (lf 1515671) (lf 1062947927746248716) (lf 1515671) (lf 1515671)) (node (lf 1144036915530088606) (lf 127553684439066) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304359002305)) (node (node (lf 87046201075363972919820312) (lf 15436677222) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8523358271) (lf 1062970466325332060) (lf 8523358271) (lf 8523358271)) (node (lf 15638257891) (lf 11811651632) (lf 15638257891) (lf 15638257891)) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 8264916051025648255006) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472298815628) (lf 7674539165976971395084) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2056439)) (node (node (lf 10182836931263069306884) (lf 954870335063883822) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564847) (lf 9298276011418640646208) (lf 1564847) (lf 1564847)) (node (lf 14967070931) (lf 90169483231246) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 999897533902471194) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 9445471644047699640352) (lf 53332555735073) (lf 53332555735073)) (lf 3227907)) (node (node (lf 1008911880453079196) (lf 139654889193596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738222010401) (lf 639585917903945736) (lf 35738222010401) (lf 35738222010401)) (node (lf 66527500738601) (lf 8707800048277673082928) (lf 66527500738601) (lf 66527500738601)) (lf 3277117))) (node (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 1008916278968844328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14698602707) (lf 8117306059743079727116) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 8412724220483030745172) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103053766869) (lf 120955809267726) (lf 139103053766869) (lf 139103053766869)) (lf 115457138711704186634616894)) (node (node (lf 86441664369572614550798358) (lf 125355600674856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 1466428) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564942032) (lf 8191291205416773091360) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 8264916047727113371672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 8117306057544056471560) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315742819) (lf 1044957166320730172) (lf 7315742819) (lf 7315742819)) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 9150593950447406153752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789314) (lf 8191246156226359771144) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114652847) (lf 129757942218856) (lf 17114652847) (lf 17114652847))) (node (node (lf 9887652997285959254020) (lf 878307490923020316) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 8265006130714777223212) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951382) (lf 127552744914956) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 113643749955258445950943288)) (node (node (lf 102814874558611) (lf 1144037463741677664) (lf 102814874558611) (lf 102814874558611)) (node (lf 134702591025317) (lf 98415686418444) (lf 134702591025317) (lf 134702591025317)) (node (lf 123710025195735) (lf 96767358402586) (lf 123710025195735) (lf 123710025195735)) (lf 8658067577)) (node (node (lf 8191210140077751713934) (lf 13423345728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311901) (lf 16577822828) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081112293) (lf 127554355527716) (lf 134706081112293) (lf 134706081112293)) (lf 3293473))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 7822230220953321111580) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 6493893502061884063756) (lf 876635) (lf 876635)) (node (lf 8657707057) (lf 9445723872015111913552) (lf 8657707057) (lf 8657707057))) (node (node (lf 95668115988614) (lf 1026927928699289640) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189316623) (lf 1008916279774150708) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900407449786155032) (lf 8707863078881247084556) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16980599003)) (node (node (lf 51129237069837) (lf 116558433779736) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466519) (lf 806241099852414990) (lf 1466519) (lf 1466519)) (node (lf 70925010329693) (lf 8191246166121964421146) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751841)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 6051162634893771505672) (lf 8523341871) (lf 8523341871)) (node (lf 15504007367) (lf 114361021104176) (lf 15504007367) (lf 15504007367)) (lf 3309873))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 9298023791147809767454) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989319) (lf 8707556834106585333772) (lf 6375989319) (lf 6375989319)) (lf 2056371)) (node (node (lf 10182981059645553180676) (lf 954870335466537012) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1450033) (lf 1008923977697722454) (lf 1450033) (lf 1450033)) (node (lf 16846119067) (lf 8191093037137563779086) (lf 16846119067) (lf 16846119067)) (lf 141304224719085)) (node (node (lf 87971467575436) (lf 138548935098396) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120639529) (lf 16577200160) (lf 8120639529) (lf 8120639529)) (node (lf 8657838113) (lf 8560081971703559094304) (lf 8657838113) (lf 8657838113)) (lf 3211529)) (node (node (lf 6644080675) (lf 7822122132363240767512) (lf 6644080675) (lf 6644080675)) (node (lf 70922862469153) (lf 8707502788712033533960) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608659625) (lf 8560289146082511536176) (lf 128108608659625) (lf 128108608659625)) (lf 3375425))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 7896161319033439420456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1744981) (lf 96766418878476) (lf 1744981) (lf 1744981)) (lf 16712114357)) (node (node (lf 270361) (lf 1035935129564659776) (lf 270361) (lf 270361)) (node (lf 97318457409704) (lf 9150611997831264501844) (lf 97318457409704) (lf 97318457409704)) (node (lf 139103322218701) (lf 140747018862606) (lf 139103322218701) (lf 139103322218701)) (lf 141304358756543)) (node (node (lf 122606352326811) (lf 102266124582956) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126004372998078618) (lf 13288128563) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214430625952) (lf 8560289137286418513952) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195157)) (node (node (lf 88255274414894044227608580) (lf 9150395792063801491480) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933327044768) (lf 7674638242969750470664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315742765) (lf 122059079008326) (lf 7315742765) (lf 7315742765)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 7895918118056491204636) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 8560226073697495678984) (lf 128107132035271) (lf 128107132035271)) (node (lf 2080942) (lf 8191291226307494019142) (lf 2080942) (lf 2080942))) (node (node (lf 112161729912964) (lf 1026927927893983260) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879686309) (lf 1144024268058640428) (lf 11879686309) (lf 11879686309)) (node (lf 6510272597) (lf 8117459182130410602508) (lf 6510272597) (lf 6510272597)) (lf 1153058410315284712)) (node (node (lf 981871590655615122) (lf 1144039662764933220) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134152566751396) (lf 891811141905858572) (lf 134152566751396) (lf 134152566751396)) (node (lf 140202833862815) (lf 8707655920994969059354) (lf 140202833862815) (lf 140202833862815)) (lf 8658067521)) (node (node (lf 53328528793629) (lf 125357211287616) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570745373) (lf 1112503470458011718) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008067021611234) (lf 8117459195324550135844) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 8265006121918684200988) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794243) (lf 8190993956846249820172) (lf 1794243) (lf 1794243)) (node (lf 13577380158383141290032) (lf 8707908152260916215888) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 10403111059) (lf 878300894926897196) (lf 10403111059) (lf 10403111059)) (node (lf 11879702671) (lf 9298023806540972556346) (lf 11879702671) (lf 11879702671)) (node (lf 6376104027) (lf 6051225688587089690638) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (node (lf 1368215) (lf 16577052686) (lf 1368215) (lf 1368215)) (node (lf 6510338081) (lf 8191345245313766752282) (lf 6510338081) (lf 6510338081)) (lf 1157564759124410592)) (node (node (lf 123708011454623) (lf 123159664394326) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 7674476113383164837896) (lf 17114341567) (lf 17114341567)) (node (lf 7047274597) (lf 129754184122416) (lf 7047274597) (lf 7047274597)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 1117002669354844190) (lf 128104984289445) (lf 128104984289445)) (node (lf 184724396580942) (lf 8117288045344570212364) (lf 184724396580942) (lf 184724396580942)) (lf 9224480056518695862450)) (node (node (lf 10268893331) (lf 1116999922052169780) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 1035953272043389028) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839492374438441861204) (lf 7674638246268285353998) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345131228)) (node (node (lf 120956816408716) (lf 123155906297886) (lf 120956816408716) (lf 120956816408716)) (node (lf 12416622761) (lf 1044923082466983968) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 108862389141536) (lf 123710025212065) (lf 123710025212065)) (lf 3326217)) (node (node (lf 15235063971) (lf 900806797093486616) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228420168508112928) (lf 8191047997842755108872) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 136904835899593) (lf 14764703804) (lf 136904835899593) (lf 136904835899593)) (lf 3547567))) (node (node (node (lf 900803497552822404) (lf 16913031292) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550774947) (lf 9150548923247225389096) (lf 12550774947) (lf 12550774947)) (node (lf 14765695186) (lf 8191147079233580695564) (lf 14765695186) (lf 14765695186)) (lf 16443547861)) (node (node (lf 101715631349897) (lf 123158725681248) (lf 101715631349897) (lf 101715631349897)) (node (lf 434227) (lf 9150611998930776129622) (lf 434227) (lf 434227)) (node (lf 8265136760400524181660) (lf 8560226076996030562318) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445881521099733975230)) (node (node (lf 122606352326799) (lf 123156845821996) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311931) (lf 13959299123) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 96768029491236) (lf 15504023779) (lf 15504023779)) (lf 3326229)) (node (node (lf 125905692565667) (lf 8265006119719660945432) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 9127297032) (lf 1728707) (lf 1728707)) (node (lf 8389500973) (lf 120960238452816) (lf 8389500973) (lf 8389500973)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 1135017067461705752) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736546106338197510) (lf 108860778528776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497500845) (lf 122060555403356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 106507) (lf 878307490654584856) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 6862999537914772619308) (lf 1417261) (lf 1417261)) (node (lf 6376054855) (lf 990868890009960460) (lf 6376054855) (lf 6376054855)) (lf 974951)) (node (node (lf 101165808427144) (lf 1117009268907638868) (lf 101165808427144) (lf 101165808427144)) (node (lf 1532083) (lf 16577003528) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 87971265249306) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 122606218076303) (lf 102266661453876) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 14764925020) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971941) (lf 11006345252) (lf 59930430971941) (lf 59930430971941)) (lf 3293467))) (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 6641602571436743295004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362699792520) (lf 9445723832432693313544) (lf 114362699792520) (lf 114362699792520)) (node (lf 7315726385) (lf 9445723866517553774662) (lf 7315726385) (lf 7315726385))) (node (node (lf 9961593097067773902854) (lf 878296495940796446) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218125) (lf 8412553066105004310580) (lf 15906218125) (lf 15906218125)) (node (lf 8120885273) (lf 8191291194421656813580) (lf 8120885273) (lf 8120885273)) (lf 2056315)) (node (node (lf 18143888236557) (lf 85772107743256) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 1044912086343639052) (lf 1515699) (lf 1515699)) (node (lf 1008928926708973726) (lf 114359544709146) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 8657838145)) (node (node (lf 53330676293657) (lf 14362935382) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 1062963873282097232) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 8707854084876131860516) (lf 1892455) (lf 1892455)) (lf 3408169))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 89464347790445215167578120) (lf 9298113862040845713436) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 15906611405) (lf 6493947545257412608012) (lf 15906611405) (lf 15906611405)) (node (lf 2007267) (lf 8707908159957497610334) (lf 2007267) (lf 2007267))) (node (node (lf 5704491033) (lf 1135014320024813612) (lf 5704491033) (lf 5704491033)) (node (lf 12819243183) (lf 1144024269400817728) (lf 12819243183) (lf 12819243183)) (node (lf 14832853203) (lf 87970459942926) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 6241361933) (lf 102265050841116) (lf 6241361933) (lf 6241361933)) (node (lf 4362543157) (lf 12013748250) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 90170691190816) (lf 8657838173) (lf 8657838173)) (lf 1157563659344150720)) (node (node (lf 864779649745649816) (lf 136354743648356) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 5682236760618164142088) (lf 17114325167) (lf 17114325167)) (node (lf 66527500754985) (lf 8560181059691454447664) (lf 66527500754985) (lf 66527500754985)) (lf 3522875))) (node (node (node (lf 1188972292462395396) (lf 13087653934) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128105521225897) (lf 8486276985408123666472) (lf 128105521225897) (lf 128105521225897)) (node (lf 15034097868) (lf 738667308729532428) (lf 15034097868) (lf 15034097868)) (lf 8121131061)) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 14429642899) (lf 14429642899)) (node (lf 4362477609) (lf 8265105231896812109908) (lf 4362477609) (lf 4362477609)) (node (lf 123709890978005) (lf 1044913185855340558) (lf 123709890978005) (lf 123709890978005)) (lf 1153060609204256988)) (node (node (lf 18144022421519) (lf 105564391079976) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711688377) (lf 891811143516471332) (lf 16711688377) (lf 16711688377)) (node (lf 123709890896033) (lf 129753110380576) (lf 123709890896033) (lf 123709890896033)) (lf 3293453)) (node (node (lf 55528357437477) (lf 6641602569237720039448) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 90169080578056) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425576) (lf 999907975236206652) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342663)))) (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 8265105198911463276568) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 127552476479496) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307430383788) (lf 127558247841886) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1206980094170578948) (lf 1116999920173121560) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 9297969755648862617644) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211661586583) (lf 114358605185036) (lf 118211661586583) (lf 118211661586583)) (lf 2023639)) (node (node (lf 85232590831888008332066826) (lf 1026943873429831776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538930286629) (lf 806229005090111500) (lf 33538930286629) (lf 33538930286629)) (node (lf 105785658228184424664186958) (lf 7305649328194964455450) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658083937)) (node (node (lf 8191210140627843104918) (lf 105565599039546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 15570231400) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132963) (lf 114360215797796) (lf 130307766132963) (lf 130307766132963)) (lf 3211553))) (node (node (node (lf 73733) (lf 3441009) (lf 73733) (lf 73733)) (node (lf 11745419399) (lf 8264916049926136627228) (lf 11745419399) (lf 11745419399)) (node (lf 127557309112456) (lf 9445795890026731372552) (lf 127557309112456) (lf 127557309112456)) (node (lf 8657903697) (lf 8707908146763358076998) (lf 8657903697) (lf 8657903697))) (node (node (lf 10604372102) (lf 878307491728326696) (lf 10604372102) (lf 10604372102)) (node (lf 130303739076749) (lf 9298023803242437673012) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967193) (lf 8560280119092047478796) (lf 8120967193) (lf 8120967193)) (lf 8523833403)) (node (node (lf 4093878299) (lf 98966247473176) (lf 4093878299) (lf 4093878299)) (node (lf 2023609) (lf 1112518859728715788) (lf 2023609) (lf 2023609)) (node (lf 1843297) (lf 129752707727386) (lf 1843297) (lf 1843297)) (lf 141304358969569)) (node (node (lf 10625756967207516225564) (lf 16644636792) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 1062977067421630568) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 1044931877553012784) (lf 128108608643271) (lf 128108608643271)) (lf 3440943))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 7822230222052832739358) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 8117261023746805940236) (lf 5436465223) (lf 5436465223)) (lf 2023635)) (node (node (lf 10182981046451145162756) (lf 1116999921649516590) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1433743) (lf 1008922878186094676) (lf 1433743) (lf 1433743)) (node (lf 16846151899) (lf 7305649321597894688782) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 121506840682651) (lf 117658213859356) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543129) (lf 10737836064) (lf 4362543129) (lf 4362543129)) (node (lf 70925010313249) (lf 96767761055776) (lf 70925010313249) (lf 70925010313249)) (lf 3547567)) (node (node (lf 1008911880453079192) (lf 5829873772398985314328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738221944865) (lf 78074452492296) (lf 35738221944865) (lf 35738221944865)) (node (lf 8121032745) (lf 8191345257408394657840) (lf 8121032745) (lf 8121032745)) (lf 3309885))) (node (node (node (lf 110511187370119) (lf 1638595) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 1026930677478359080) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 8560027917512914272268) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 7895918115861830975622) (lf 963877535526600768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 9150593983432754987092) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510733455517) (lf 122055320911886) (lf 121510733455517) (lf 121510733455517)) (lf 17249067259)) (node (node (lf 86441664369572064459407374) (lf 136350717116456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 2023484) (lf 1531963) (lf 1531963)) (node (lf 1013431976714698912) (lf 9445669802431304302624) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244303)) (node (node (lf 88255274414894044227608610) (lf 9150359763266782461976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231119024) (lf 8191093033839028895752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8255283307) (lf 1062977062656868412) (lf 8255283307) (lf 8255283307)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 6641539521041959993372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 8560181037701221892104) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2080998) (lf 140753058660456) (lf 2080998) (lf 2080998))) (node (node (lf 112711552966797) (lf 954870333855924252) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723173) (lf 9150449846254446313516) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108003719927611542) (lf 129751768203276) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956283625)) (node (node (lf 120407060603027) (lf 1035953271707844708) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217918116) (lf 135799081762828) (lf 101167217918116) (lf 101167217918116)) (node (lf 140202833862875) (lf 7305703371390492999706) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590881)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 17180917811) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307766132901) (lf 129753378816036) (lf 130307766132901) (lf 130307766132901)) (lf 3326241))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 22542605918217) (lf 7084387479601361141788) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063621130) (lf 78074720927756) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1657395038865129552) (lf 8560289163674697580624) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 1204243) (lf 1035935127954047016) (lf 1204243) (lf 1204243)) (node (lf 1360121175547961382) (lf 8265096207105371308084) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1549304248956272664) (lf 8707908114877520871436) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980598971)) (node (node (lf 51131384569883) (lf 117657945423896) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564839) (lf 98415820636174) (lf 1564839) (lf 1564839)) (node (lf 53332690051105) (lf 8191291202118238208026) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751809)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 6493884492663606050824) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 120958090969136) (lf 15503777959) (lf 15503777959)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 9371810767442782191646) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181903) (lf 720652910220017676) (lf 5302181903) (lf 5302181903)) (lf 1859795)) (node (node (lf 2080579607) (lf 1008913530995081268) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 1117010368754810966) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956933029675162) (lf 792711603769704462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719069)) (node (node (lf 990879889489084556) (lf 94568603549726) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639513) (lf 936847139521822752) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 10737909792) (lf 70925010214945) (lf 70925010214945)) (lf 3227913)) (node (node (lf 10699552943005363372067) (lf 8264843990133075312664) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 96718788228421268288241712) (lf 9445372551661757775880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835915977) (lf 8707863098672456384560) (lf 136904835915977) (lf 136904835915977)) (lf 3440961))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 8265096200508301541416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6241820755) (lf 7305703363693911605260) (lf 6241820755) (lf 6241820755)) (lf 16980549861)) (node (node (lf 204809) (lf 1116999922857476160) (lf 204809) (lf 204809)) (node (lf 105564995961004) (lf 9298185950421209350228) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218653) (lf 7674737325460087685134) (lf 139103322218653) (lf 139103322218653)) (lf 17114816735)) (node (node (lf 88521357582479) (lf 105564659515436) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 13289021510) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 9445732852826087604256) (lf 6913040483) (lf 6913040483)) (lf 3227925)) (node (node (lf 95119098552483) (lf 7822257240352062128152) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027619828400288) (lf 8117360100739585015816) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 68726792478821) (lf 127556637229126) (lf 68726792478821) (lf 68726792478821)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 8264852999531353325596) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614601) (lf 8707800026287440527368) (lf 114912455614601) (lf 114912455614601)) (node (lf 17047535790) (lf 8560226107782356140102) (lf 17047535790) (lf 17047535790))) (node (node (lf 112161730035853) (lf 1035935127148740636) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686285) (lf 8265096202707324796972) (lf 11879686285) (lf 11879686285)) (node (lf 8120885333) (lf 8560181039900245147660) (lf 8120885333) (lf 8120885333)) (lf 9445854497302812360888)) (node (node (lf 981886983818403986) (lf 1117019164512288870) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516153) (lf 936847138179645452) (lf 516153) (lf 516153)) (node (lf 140202699612375) (lf 10335256602) (lf 140202699612375) (lf 140202699612375)) (lf 70926889394241)) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919687708) (lf 999907980940656710) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1062977070778040484) (lf 8191246171619522560036) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3260709))) (node (node (node (lf 90169349832837) (lf 3424633) (lf 90169349832837) (lf 90169349832837)) (node (lf 31338833158153) (lf 9298023790048298139676) (lf 31338833158153) (lf 31338833158153)) (node (lf 14631403714) (lf 8559928838321111941132) (lf 14631403714) (lf 14631403714)) (node (lf 958563) (lf 8560289170271767347292) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 878304193461829676) (lf 14161207443) (lf 14161207443)) (node (lf 1450159) (lf 8265096210403906191418) (lf 1450159) (lf 1450159)) (node (lf 8255152219) (lf 693632411967373326) (lf 8255152219) (lf 8255152219)) (lf 1144052860663316666)) (node (node (lf 33537319477261) (lf 86871887822876) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 936847138313863182) (lf 2023591) (lf 2023591)) (node (lf 70925010329681) (lf 8560280126788628873242) (lf 70925010329681) (lf 70925010329681)) (lf 1157564759124410560)) (node (node (lf 106113677893785) (lf 125359358771296) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 8117197971152999383048) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 140749300564016) (lf 66527500755045) (lf 66527500755045)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 13087506460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 7896161313535881281566) (lf 101716168319113) (lf 101716168319113)) (node (lf 123709085556937) (lf 8191075021639542636556) (lf 123709085556937) (lf 123709085556937)) (lf 2007157)) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 3288719401) (lf 1117018065336205412) (lf 3288719401) (lf 3288719401)) (node (lf 12839366271999406669852) (lf 8191147080333092323342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153060609606975724)) (node (node (lf 120957017759884) (lf 136350046027806) (lf 120957017759884) (lf 120957017759884)) (node (lf 12416622745) (lf 1062947929088426016) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 114359947362336) (lf 141302345490641) (lf 141302345490641)) (lf 3178765)) (node (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 87970057289736) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899561) (lf 14898937916) (lf 136904835899561) (lf 136904835899561)) (lf 3162439))) (node (node (node (lf 900812293645844612) (lf 17047249022) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11678351522) (lf 9150593959243499175976) (lf 11678351522) (lf 11678351522)) (node (lf 16376307922) (lf 8560081960708442816524) (lf 16376307922) (lf 16376307922)) (lf 16443547829)) (node (node (lf 87971199107208) (lf 138551888470140) (lf 87971199107208) (lf 87971199107208)) (node (lf 483379) (lf 9150621013826612281444) (lf 483379) (lf 483379)) (node (lf 9298167940976811344028) (lf 8707800029585975410702) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105473)) (node (node (lf 122608365609119) (lf 136350985551916) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 13960110160) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 7305703376888051138596) (lf 15369789603) (lf 15369789603)) (lf 3162395)) (node (node (lf 125906229436579) (lf 963880281621315608) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 891787497708158984) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 122059750096976) (lf 68726792429613) (lf 68726792429613)) (lf 3342681))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 7896161310237346398232) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504384708614) (lf 114358336749576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127393965) (lf 127558113624156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122891) (lf 954870333587488792) (lf 122891) (lf 122891)) (node (lf 33538393350181) (lf 7084360466799689891884) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839052823) (lf 1044912086343712780) (lf 5839052823) (lf 5839052823)) (lf 2040055)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 1112511162878771208) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 8117288053041151606810) (lf 69825498701911) (lf 69825498701911)) (lf 8658083961)) (node (node (lf 122606218043535) (lf 105565196386356) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 14899634270) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 891802890870947876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440927))) (node (node (node (lf 873787397950718084) (lf 3441003) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747592) (lf 8560289124092278980616) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8657936465) (lf 8560289158177139441734) (lf 8657936465) (lf 8657936465))) (node (node (lf 9961593105863866925062) (lf 878300893987373086) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 9297996781644673400884) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967253) (lf 8560226075896518934540) (lf 8120967253) (lf 8120967253)) (lf 8523849851)) (node (node (lf 33537319477275) (lf 86871619387416) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 1044933529236733964) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479582) (lf 120956614574106) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304359002361)) (node (node (lf 10625612834976808796184) (lf 15034024032) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 999920075568562268) (lf 4362592303) (lf 4362592303)) (node (lf 57731273252903) (lf 8560289139485441769508) (lf 57731273252903) (lf 57731273252903)) (lf 3424553))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826477860678582280) (lf 9298167905236374257692) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832738445) (lf 693631312455745548) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 9445795942803289505896) (lf 2007251) (lf 2007251))) (node (node (lf 5704687641) (lf 878300895061114926) (lf 5704687641) (lf 5704687641)) (node (lf 11879702671) (lf 9298113881832055013440) (lf 11879702671) (lf 11879702671)) (node (lf 16846135515) (lf 6493992582353198022670) (lf 16846135515) (lf 16846135515)) (lf 68726792364093)) (node (node (lf 6241624093) (lf 105563585773596) (lf 6241624093) (lf 6241624093)) (node (lf 3825639449) (lf 891811142845382682) (lf 3825639449) (lf 3825639449)) (node (lf 6510321697) (lf 7674584212968361459744) (lf 6510321697) (lf 6510321697)) (lf 3162371)) (node (node (lf 1008894837821505688) (lf 138555109113976) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 5903597689503081414664) (lf 17114325151) (lf 17114325151)) (node (lf 8121032805) (lf 8191291214212866113584) (lf 8121032805) (lf 8121032805)) (lf 3178813))) (node (node (node (lf 9740061028098481635332) (lf 13087703092) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 9150359772062875484200) (lf 128104984289417) (lf 128104984289417)) (node (lf 15034097864) (lf 90169349013516) (lf 15034097864) (lf 15034097864)) (lf 8389566565)) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 8412679184486756958292) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218715) (lf 108861181181966) (lf 139103322218715) (lf 139103322218715)) (lf 2089087)) (node (node (lf 52229017165839) (lf 13423149096) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416524441) (lf 12013928496) (lf 12416524441) (lf 12416524441)) (node (lf 141302345474209) (lf 140748226822176) (lf 141302345474209) (lf 141302345474209)) (lf 3326221)) (node (node (lf 55528894308389) (lf 900814493674995736) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 7305649318299359805448) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129196200) (lf 1044943972181000252) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 9150548914451132366872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007083520135) (lf 129751499767816) (lf 127007083520135) (lf 127007083520135)) (node (lf 138554371571884) (lf 129757271130206) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1206988890263601156) (lf 1135014318682636312) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 7084387488397454164012) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976533143) (lf 120955675049996) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 85232590957988797898440714) (lf 1117015865977405536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074917) (lf 1112473779751305228) (lf 4094074917) (lf 4094074917)) (node (lf 105784551419033653416149022) (lf 7674584209669826576410) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658083905)) (node (node (lf 8191210140627843104910) (lf 13423296570) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221912093) (lf 16577790056) (lf 35738221912093) (lf 35738221912093)) (node (lf 128108474425509) (lf 120957285662756) (lf 128108474425509) (lf 128108474425509)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 6862999529118679597084) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 5903597691702104670220) (lf 745551) (lf 745551)) (node (lf 8657903665) (lf 9445777909713082318918) (lf 8657903665) (lf 8657903665))) (node (node (lf 11678113926) (lf 954870334661230632) (lf 11678113926) (lf 11678113926)) (node (lf 1062946280693858444) (lf 954873084245606452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1549304248956272724) (lf 9445723834631716569100) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 8255266875)) (node (node (lf 6241361947) (lf 105563317338136) (lf 6241361947) (lf 6241361947)) (node (lf 1564851) (lf 806229005224329230) (lf 1564851) (lf 1564851)) (node (lf 6510338141) (lf 140747824168986) (lf 6510338141) (lf 6510338141)) (lf 141304358969537)) (node (node (lf 10625756967207516209176) (lf 16913072252) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 5239505895649074839560) (lf 8523341883) (lf 8523341883)) (node (lf 15638257863) (lf 1062946276330930224) (lf 15638257863) (lf 15638257863)) (lf 3506479))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 7084387480700872769566) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 8191048000041778364428) (lf 6376005711) (lf 6376005711)) (lf 2056419)) (node (node (lf 10182981059645553180690) (lf 878304193998700596) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11745419407) (lf 1026937276695609428) (lf 11745419407) (lf 11745419407)) (node (lf 14967070875) (lf 7674584203072756809742) (lf 14967070875) (lf 14967070875)) (lf 141304224768221)) (node (node (lf 121506572230797) (lf 125354795368476) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 12013797408) (lf 8120705081) (lf 8120705081)) (node (lf 8657838161) (lf 8117360113933724549152) (lf 8657838161) (lf 8657838161)) (lf 3383707)) (node (node (lf 1008911880453062808) (lf 6641530511643681980440) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567473) (lf 7674485120582419595272) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835916005) (lf 8560280138883256778800) (lf 136904835916005) (lf 136904835916005)) (lf 3326269))) (node (node (node (lf 110512261111943) (lf 14228676692) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 1035937876733116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14698569875) (lf 8707601870102859120652) (lf 14698569875) (lf 14698569875)) (lf 16712114405)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 9298167936022699835476) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103053766813) (lf 127552879132686) (lf 139103053766813) (lf 139103053766813)) (lf 17249067231)) (node (node (lf 88521357615255) (lf 95669054717996) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751533025091634) (lf 108863664209980) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1153045214564941984) (lf 8191345248612301635616) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260687)) (node (node (lf 88255274378863047984037892) (lf 7084360455804573614104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 96766150443016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1630370142566047842) (lf 114362497499206) (lf 1630370142566047842) (lf 1630370142566047842)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 8707754990291166740488) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17047535790) (lf 140753327095916) (lf 17047535790) (lf 17047535790))) (node (node (lf 94568470126724) (lf 963877533110681628) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926403915789) (lf 9298023798844391161900) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553853078) (lf 140746884644876) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956283577)) (node (node (lf 120409073885339) (lf 1117018065000661092) (lf 120409073885339) (lf 120409073885339)) (node (lf 134152768102578) (lf 12013633548) (lf 134152768102578) (lf 134152768102578)) (node (lf 140202833862871) (lf 7674638252865355120666) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590849)) (node (node (lf 18144022470681) (lf 117660629778496) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 17180917879) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 140748495257636) (lf 134705812644005) (lf 134705812644005)) (lf 3522851))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 9297996768450533867548) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 7674485122781442850828) (lf 1679555) (lf 1679555)) (node (lf 1657395038865129520) (lf 8707863116264642429008) (lf 1657395038865129520) (lf 1657395038865129520))) (node (node (lf 188435) (lf 1116999921246863400) (lf 188435) (lf 188435)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956256280) (lf 9445777877827245113356) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 17114816731)) (node (node (lf 2214830093) (lf 136349643374616) (lf 2214830093) (lf 2214830093)) (node (lf 1564823) (lf 12013649934) (lf 1564823) (lf 1564823)) (node (lf 6510338129) (lf 8560226083593100328986) (lf 6510338129) (lf 6510338129)) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 136353669906516) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 630578718649188360) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 122057602613296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222821) (lf 963880282023968798) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 87970325725196) (lf 6375989263) (lf 6375989263)) (lf 1859763)) (node (node (lf 5838675991) (lf 1026927929504596020) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622125) (lf 1135024767264325718) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810525) (lf 96766553096206) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 120957017759898) (lf 98966650126366) (lf 120957017759898) (lf 120957017759898)) (node (lf 94300641436780481642561560) (lf 1112511164489383968) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123710025212113) (lf 990879885126238240) (lf 123710025212113) (lf 123710025212113)) (lf 3260681)) (node (node (lf 11208532131) (lf 6641539518842936737816) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288176160) (lf 84671522357256) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835915945) (lf 13288128572) (lf 136904835915945) (lf 136904835915945)) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 15436636262) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468579) (lf 9150539916047970631720) (lf 11745468579) (lf 11745468579)) (node (lf 761941) (lf 7674638245168773726220) (lf 761941) (lf 761941)) (lf 16980549845)) (node (node (lf 2214797321) (lf 1135014321366990912) (lf 2214797321) (lf 2214797321)) (node (lf 105564995961000) (lf 9298276022413756923988) (lf 105564995961000) (lf 105564995961000)) (node (lf 139103053717661) (lf 8191246159524894654478) (lf 139103053717661) (lf 139103053717661)) (lf 17114816703)) (node (node (lf 122606352326807) (lf 13423181868) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026797) (lf 13288529990) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181492323) (lf 9445777888822361391136) (lf 7181492323) (lf 7181492323)) (lf 3277077)) (node (node (lf 99517145063587) (lf 900825488791437336) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 8191147077034557440008) (lf 581699) (lf 581699)) (node (lf 8389501029) (lf 129755660517446) (lf 8389501029) (lf 8389501029)) (lf 3211609)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 9150296715071022415900) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147913) (lf 8191345235418162102280) (lf 128106595147913) (lf 128106595147913)) (node (lf 17047535790) (lf 9445669823322025230406) (lf 17047535790) (lf 17047535790))) (node (node (lf 918828892453707908) (lf 1116999920441557020) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906250925) (lf 9150539918246993887276) (lf 15906250925) (lf 15906250925)) (node (lf 5839167513) (lf 8707754992490189996044) (lf 5839167513) (lf 5839167513)) (lf 1153058410315284664)) (node (node (lf 981886983952621714) (lf 1135033563021803622) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466983) (lf 1112503466565697548) (lf 466983) (lf 466983)) (node (lf 140202699612319) (lf 990876586591354906) (lf 140202699612319) (lf 140202699612319)) (lf 8658034785)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919622172) (lf 1112516664597741638) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099005867797004452) (lf 8191291207615796346916) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 954873082634993692) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832771277) (lf 8707502790911056789516) (lf 14832771277) (lf 14832771277)) (node (lf 111830139851395718072385586) (lf 9445732885811436437596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 878307491996762156) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 9150539925943575281722) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869851) (lf 84671925010446) (lf 6241869851) (lf 6241869851)) (lf 2072701)) (node (node (lf 51129505521677) (lf 92369446043676) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023575) (lf 990890333842407438) (lf 2023575) (lf 2023575)) (node (lf 53332689952801) (lf 8560289133987883630618) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171569856)) (node (node (lf 123705863938201) (lf 136354475212896) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 8190984947447971807240) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 7674737344151785357360) (lf 57731273498665) (lf 57731273498665)) (lf 3522871))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 8265096195010743402526) (lf 128105521160357) (lf 128105521160357)) (node (lf 123159329734856) (lf 8560009903114404757516) (lf 123159329734856) (lf 123159329734856)) (lf 8389599349)) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 4362477615) (lf 1117019164847833190) (lf 4362477615) (lf 4362477615)) (node (lf 12839492374438441861148) (lf 8560081961807954444302) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153060609606975708)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 98417297031204) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 120957017227296) (lf 123710025113761) (lf 123710025113761)) (lf 3195149)) (node (node (lf 1859747) (lf 9297870665461944008728) (lf 1859747) (lf 1859747)) (node (lf 141300197744817) (lf 8191075019440519381000) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474212521) (lf 15570108476) (lf 128108474212521) (lf 128108474212521)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 878287699444989976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12483674284) (lf 8486529186987256873000) (lf 12483674284) (lf 12483674284)) (node (lf 134155184283858) (lf 8707655913298387664908) (lf 134155184283858) (lf 134155184283858)) (lf 16443416757)) (node (node (lf 101165808427158) (lf 963886881576763476) (lf 101165808427158) (lf 101165808427158)) (node (lf 417827) (lf 1112466082901360648) (lf 417827) (lf 417827)) (node (lf 9298167940976811278492) (lf 8707908115977032499214) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841401)) (node (node (lf 87421577519247) (lf 138550008840236) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 13959618640) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504007331) (lf 7674638258362913259556) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 99517413531813) (lf 1008916277895102488) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 990866690986704904) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 127557308317776) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 8265096191712208519192) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 120955406614536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 138554371768524) (lf 129757136912476) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 221195) (lf 1008913529116033048) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 7822230229749414133804) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 1062926485121630220) (lf 122609976631495) (lf 122609976631495)) (lf 2089207)) (node (node (lf 17044376608787) (lf 1144030866671910996) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466515) (lf 1062947927477813256) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 8560009910810986151962) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808609)) (node (node (lf 7010483411371519295630) (lf 13423247412) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 15570108467) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134568226422340206628) (lf 1062939679261163556) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3490079))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 7084324429206577840156) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325832) (lf 8707863076682223829000) (lf 127556839325832) (lf 127556839325832)) (node (lf 8657936433) (lf 8707863110767084290118) (lf 8657936433) (lf 8657936433))) (node (node (lf 9961593105864873598986) (lf 954870333990141982) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304007577765) (lf 7822284277342989189172) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510256153) (lf 9445669791436188024844) (lf 6510256153) (lf 6510256153)) (lf 8389615723)) (node (node (lf 51129505521691) (lf 92369177608216) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 1112516660705427468) (lf 1515687) (lf 1515687)) (node (lf 1144037465621446814) (lf 122056126218266) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304359002337)) (node (node (lf 10625756950164884652056) (lf 15302459492) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592287) (lf 1044956071842349148) (lf 4362592287) (lf 4362592287)) (node (lf 13208400238713586335782) (lf 8707863092075386617892) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3457321))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 89464347826477860678565896) (lf 9150611967044938924060) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15906480269) (lf 84671790792716) (lf 15906480269) (lf 15906480269)) (lf 2007219)) (node (node (lf 5704687645) (lf 878307492130979886) (lf 5704687645) (lf 5704687645)) (node (lf 1433767) (lf 8265105220901695832128) (lf 1433767) (lf 1433767)) (node (lf 14832853147) (lf 738668408241160206) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658419804)) (node (node (lf 51131384569869) (lf 13423050780) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639541) (lf 936847139119169562) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 8191093047033168429088) (lf 70925010313297) (lf 70925010313297)) (lf 3195139)) (node (node (lf 8265006124671624773784) (lf 139654620758136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 6051171642093026263048) (lf 1581121) (lf 1581121)) (node (lf 7047258153) (lf 8560226095687728234544) (lf 7047258153) (lf 7047258153)) (lf 3195197))) (node (node (node (lf 1188972293469052932) (lf 13087752250) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128105521160329) (lf 954873083440300072) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430150867) (lf 7674584201973245181964) (lf 14430150867) (lf 14430150867)) (lf 8389566549)) (node (node (lf 14429708439) (lf 109964250579008) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 9150548947436481200212) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709890977949) (lf 114358739402766) (lf 123709890977949) (lf 123709890977949)) (lf 14093889002893577470014)) (node (node (lf 52228882915343) (lf 123156577386536) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622825) (lf 16577331248) (lf 16711622825) (lf 16711622825)) (node (lf 141302345375905) (lf 7674737335355692335136) (lf 141302345375905) (lf 141302345375905)) (lf 3162383)) (node (node (lf 55528894341157) (lf 7822194189957278826520) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 7674584199774221926408) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117020815994978472) (lf 1044956066809086012) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 9371909843336049639448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 140746616209416) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413527748780) (lf 140752387571806) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1206988891270258698) (lf 878300893853155356) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 9297996777246626889772) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951430) (lf 122055186694156) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034793)) (node (node (lf 102815008792731) (lf 1135030264486920288) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337380) (lf 806234502648332300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105785658228184424664121374) (lf 8191093043734633545754) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969)) (node (node (lf 8191210140627843072142) (lf 138550948364346) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 15839158380) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681061) (lf 122056797306916) (lf 130307497681061) (lf 130307497681061)) (lf 3277089))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 7084360458003596869660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647179) (lf 6051171644292049518604) (lf 647179) (lf 647179)) (node (lf 7047094321) (lf 8191345275000580702288) (lf 7047094321) (lf 7047094321))) (node (node (lf 11678236815) (lf 1008913530189774888) (lf 11678236815) (lf 11678236815)) (node (lf 1433647) (lf 963880283500363828) (lf 1433647) (lf 1433647)) (node (lf 1549291054145634328) (lf 8560289126291302236172) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17114833147)) (node (node (lf 33537051025421) (lf 13423018008) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466535) (lf 806234502782550030) (lf 1466535) (lf 1466535)) (node (lf 53332690051153) (lf 7674737332057157451802) (lf 53332690051153) (lf 53332690051153)) (lf 141304358772929)) (node (node (lf 88521357631641) (lf 17047289982) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228243487) (lf 5682227753418909384712) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 108863462883376) (lf 15638257831) (lf 15638257831)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 8265006123018195828766) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465167) (lf 8559982881516640485388) (lf 5436465167) (lf 5436465167)) (lf 2056403)) (node (node (lf 10182981059645553131524) (lf 878307492533633076) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 12819226767) (lf 1117009269243183188) (lf 12819226767) (lf 12819226767)) (node (lf 14698569883) (lf 8117306060842591354894) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 121506840682637) (lf 136349911810076) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825541145) (lf 10738393120) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 8191147090228696973344) (lf 6510223393) (lf 6510223393)) (lf 3178761)) (node (node (lf 1335331) (lf 7084252369413516525592) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 8190993954647226564616) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659657) (lf 8707854091473201627184) (lf 128108608659657) (lf 128108608659657)) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 1117002670025932840) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8043744303020015894674) (lf 792710504258076684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114389)) (node (node (lf 2214797321) (lf 1026927930309902400) (lf 2214797321) (lf 2214797321)) (node (lf 864788446912544936) (lf 9371954912317672259668) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103322218709) (lf 129751902421006) (lf 139103322218709) (lf 139103322218709)) (lf 17249067199)) (node (node (lf 88521357615247) (lf 98967589650476) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 127555362160700) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564843680) (lf 8560280130087163756576) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326223)) (node (node (lf 88255274414894044026257412) (lf 900818891721572376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231053472) (lf 7305703361494888349704) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1941613) (lf 120959567364166) (lf 1941613) (lf 1941613)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 7822131141761518780444) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1035945575395639430) (lf 8191291192222633558024) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1884334) (lf 8117504250012521594950) (lf 1884334) (lf 1884334))) (node (node (lf 112160656171140) (lf 1008913529384468508) (lf 112160656171140) (lf 112160656171140)) (node (lf 59927477723149) (lf 954873083708735532) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 7674737324360576057356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956185273)) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319140) (lf 16577036300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025162911) (lf 8560081968405024210970) (lf 123710025162911) (lf 123710025162911)) (lf 8658067553)) (node (node (lf 35736342749213) (lf 123158187999296) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 936857586157355078) (lf 68723570810909) (lf 68723570810909)) (node (lf 134706081079461) (lf 7674737337554715590692) (lf 134706081079461) (lf 134706081079461)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 7822284264148849655836) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794253) (lf 8117206980551277395980) (lf 1794253) (lf 1794253)) (node (lf 1657395038596497456) (lf 9445732879214366670928) (lf 1657395038596497456) (lf 1657395038596497456))) (node (node (lf 221203) (lf 1135014319756378152) (lf 221203) (lf 221203)) (node (lf 12819243183) (lf 9298185932829023305780) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 9445795892225754628108) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (node (lf 2023615) (lf 9530433550) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 8707800036183045177370) (lf 8657838175) (lf 8657838175)) (lf 141303956119745)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 76974940848136) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 127555160834096) (lf 1908841) (lf 1908841)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (node (lf 97318121808009) (lf 1008916278297755678) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 7674566187574735667212) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 5838725143) (lf 1035935128759353396) (lf 5838725143) (lf 5838725143)) (node (lf 3288719405) (lf 1117015866312949856) (lf 3288719405) (lf 3288719405)) (node (lf 68725987057749) (lf 7305703364793423233038) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 990879889489084556) (lf 117658348077086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526453) (lf 1044923081459916832) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 1044923081459990560) (lf 141302345490653) (lf 141302345490653)) (lf 3293449)) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268019740704) (lf 7305604282303086018568) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608430249) (lf 13959299132) (lf 128108608430249) (lf 128108608430249)) (lf 3522881))) (node (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550791341) (lf 8265105207707556298792) (lf 12550791341) (lf 12550791341)) (node (lf 134155184283858) (lf 8117360102938608271372) (lf 134155184283858) (lf 134155184283858)) (lf 16980549813)) (node (node (lf 88520954929289) (lf 1144021520621748288) (lf 88520954929289) (lf 88520954929289)) (node (lf 105564995944616) (lf 9150593984532266614870) (lf 105564995944616) (lf 105564995944616)) (node (lf 9298167940976811344076) (lf 8191291195521168441358) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114587327)) (node (node (lf 105014166282383) (lf 116559775957036) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 16577511494) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913024035) (lf 792723698397610020) (lf 6913024035) (lf 6913024035)) (lf 3293461)) (node (node (lf 125905424130211) (lf 7822284261949826400280) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 8560081958509419560968) (lf 1630403) (lf 1630403)) (node (lf 7315693613) (lf 140750776959046) (lf 7315693613) (lf 7315693613)) (lf 3227993)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 6912532515) (lf 8412471988117571960860) (lf 6912532515) (lf 6912532515)) (node (lf 128107132035209) (lf 8560280116893024223240) (lf 128107132035209) (lf 128107132035209)) (node (lf 8657936489) (lf 8560280150977884684358) (lf 8657936489) (lf 8657936489))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 9372062976718496792620) (lf 11611185293) (lf 11611185293)) (node (lf 8120967255) (lf 9445624755439914237964) (lf 8120967255) (lf 8120967255)) (lf 1121531563521933496)) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 516135) (lf 999897532962947084) (lf 516135) (lf 516135)) (node (lf 140202699579551) (lf 1044919782925107226) (lf 140202699579551) (lf 140202699579551)) (lf 8658034753)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714816837451367415836) (lf 1062958375723958342) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1099008066820260004) (lf 8707800041680603316260) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 7896161312436369653788) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906513101) (lf 9445372553860781031436) (lf 15906513101) (lf 15906513101)) (node (lf 2023669) (lf 8707908158857985982556) (lf 2023669) (lf 2023669))) (node (node (lf 945853788618670227) (lf 1026927928967725100) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702695) (lf 954873085050912832) (lf 11879702695) (lf 11879702695)) (node (lf 6376087579) (lf 7305604285601620901902) (lf 6376087579) (lf 6376087579)) (lf 70926889492573)) (node (node (lf 51131384602653) (lf 94568469331996) (lf 51131384602653) (lf 51131384602653)) (node (lf 9076653869361316282518) (lf 999897533097164814) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 8707908122574102265882) (lf 70925010329633) (lf 70925010329633)) (lf 1157564759124213952)) (node (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 8559919828922833928200) (lf 17114325179) (lf 17114325179)) (node (lf 8121032807) (lf 8117459201921619902512) (lf 8121032807) (lf 8121032807)) (lf 3309881))) (node (node (node (lf 9740061028098481635332) (lf 13087604776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 9298113863140357341214) (lf 128104447385737) (lf 128104447385737)) (node (lf 123159329734856) (lf 9445453618654073847820) (lf 123159329734856) (lf 123159329734856)) (lf 8121131109)) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 3288703017) (lf 1135043458961997944) (lf 3288703017) (lf 3288703017)) (node (lf 12839492372788973043740) (lf 8707655914397899292686) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153060609606910172)) (node (node (lf 18144022454287) (lf 94569274638376) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 12013830180) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 122056528871456) (lf 141302345490593) (lf 141302345490593)) (lf 3244301)) (node (node (lf 1351717) (lf 6346436649659320827928) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 8707583853505326350344) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835670185) (lf 15838576700) (lf 136904835670185) (lf 136904835670185)) (lf 3227975))) (node (node (node (lf 900812294652502150) (lf 878294296514854936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12483657890) (lf 9150611973642008690728) (lf 12483657890) (lf 12483657890)) (node (lf 16376365269) (lf 9395732492) (lf 16376365269) (lf 16376365269)) (lf 991351)) (node (node (lf 101165338640520) (lf 1008922871206674499) (lf 101165338640520) (lf 101165338640520)) (node (lf 417811) (lf 98415417982984) (lf 417811) (lf 417811)) (node (lf 9298154428528259072156) (lf 9445777878926756741134) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8658083965)) (node (node (lf 122606218076311) (lf 105564793733166) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 16577593424) (lf 68723570860085) (lf 68723570860085)) (node (lf 1035953273856082082) (lf 8117360116132747804708) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244315)) (node (node (lf 95119098552453) (lf 1026930676404617240) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504854511682) (lf 999873890375663624) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127590605) (lf 129756331606096) (lf 139104127590605) (lf 139104127590605)) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p30764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f462af86ed0e7d3f3e11f8e889f9b006c1084f9f86d620461658f9e8f0f20443c347c59cce1f1274bc2cb1d2d3f2e41487549f9311d426d4fc78aa206aa7e2c0db1e153f0e07a80669f83058429c8e749f7f3d6c3f64fbd86c20fa419a80fe9f77032c7dcc7510ee3210c3b84fb7866a0fa27dac53915213ece3b0878f03593b9e27b85219e9e1bb4290868b1dcd3ec607880ca8ee720d43b94faf8aaa10f42314fad847e3eae07980678056019a7d4c1d704253e9e0d2877b8ef621043c44fa586d20cfa77ec4c11df91e4e3e787929f470b2c30e4fa1879606aa7cfc2811f3b006c0584f9b82ba02c27a1c1711e853e66265843a9f2f150c5764f95887a158c22f4f9388823e462ae84629f1f07741404f2b8abe3caa7c6c3eb1f170ecc16482809f131bdc2924f87806e03e412d80809f0b0abc1394f838cd61b827afc0391ebd3e061fd86589eff00d404b4f7d898210ea7bdc29f13d53de629c80f503593dde0eb820c9ee305247b880968f8f210c3e34f7586c20fa27b9c53109b93dc621b81189edf159c2314f6d887a158c2314f6b82f23d627b4c52b08c53d9e2208f629ecb0a7c7564f538072075c7a94f638ab6118a3e4c8290f911d963e787649ddb006c056442f885e10b47764f61809202b27afc29f01391e3e414878e9e630a04798827c9ebb012478c4f5b90861ffa74bce9705013d6616580ae9eaf1bb47994f559e8200440554f53853e08327a8c2af015d3d3e26086ed0aae14927a6c2cb13d53d2e33a86da9e9304fc26e4f4786d60a027a2c04901553d0e26681189e8311140a780969e7f00a40464f3d8d161a1c2904f3b83ae009279cc08b0eb61d7442088430ef61d44085800700c53cde01480629e6b048c78680b71dd51e0641487809e670b2c30c4f3183ae0ab2797c1d705013cb62a0854f1ab93cae37685249e5316b43094f2783ae0842792c3df07ca0cfa791c4351e430c1c18280249e3f15042a78d6c9e3b03e403c4f1b859602c278cc2cb01593c5e2a08ce89e2b153470447b1901a1ec271ec6ed0a4138de3f9880508b210b426d4e2f9c5e38dc29a85411c7938de7178e310a5a38da717c5370a9a150c7174f138026111c04e4f119cba1052787c44308753c36041802f026a022a785c07b00f20d9407e4f0982e605dc19f4f07843a391a782c36502011ee60718490877f1a1c1df87b88df31a1c37c4f0386ce09c2780c30106b60c523b3c76710821d3a77fc329064a064277ec55909f93bee0468ef988b23bde3b287cf0fe53b461dc83ea94f31a1453c4753906a1d4a350c6850d412136768884c904f210c4134e878d0a3a1a77ac3691d0d061e1948325030d3bce427884c9de312fc0b3810a9ddf06fc1f74eed816e042a775c10b1dd3399c3ad4a798bbe29e2773c0e708ce124a772c7df106a1daa3e0c84f0f813b8e11385b49dc3162c32c4ebb8d0a0d9c75d4edf8d0a176c34d4edd8d0a3aea76dc3b707e13b6632786dc9daf0f0c30b4e7984820c8473c87a08f6f0514625474b8e961eda76ac12d1a053b4e18083570cee0c52768c84f106d1e9e41787a68fa71f4c41dc83d10753b3e33986dc86330c0418c4ecd8d5e1b6a765c7a7105e20fa3d9c30106ae0c520c6c7b3107106260c4833503193b260d38ec78eba3b16421878a9d8719dc36e47d78e961f5a760c6850cda3af4193869a9d7f1a14338835d0d353af62bc85b48f67211c3d947b98d6e1be23a6c74d0f720c823d2c83d0f492076427881c9d7719ac34d482d905e20b275cc3030d0e1adc32c431786020c5a75bc6a906db0bec1b64eb5903a213c3d049eb83ae09ea4f3c9eb094a279a539c0df01fd1dd641487748dc7131c08c431386020c4a36fc6e30c821b7a2d0c68b01be119c248459b8d0a19b450543f38d0a29ca081c59b0c86168207dc103065203ea1f7c3f3064a0fba759c325066609ba758c72f07721be2757c36504e13ab601c8e629d570f8c1ee833e9d530aac223803901313a9e1af82711d4b0ccc1f5441587ee105253dc68514f30d9c350447f86be0d940e5447988f2191423f4a118c82193c23b4a0d854a0262139c6ed0c3109b6136832704e5282e1b3869e9413282c5048a0d0932284253bc3690d4129ce1b4869e94e329c453c8a7b093229d2538ca7114ee126c5394a71893e12945384a0b940a282c24d8a06940b127c2528a049d4719b434c4ea18576185a74fc35707d93a763b08e9b9052200a74cc02d047a018a74bc02308753a56151860a8f3b20343ce4e9389921962748c2a30c193a3e266843a9cc300c4730808d81060232746c0151d013a2e11b8e898082018a743c66b0d393a1604280a49d070a744ba4e818536398a73fc2b9015939f600d80151cf7099403d47db90821f6a3cbc79710861d4273cc84f0f7139de12b807a9ceb03bc0d34e73808e0292738c25f00f539be21f84609cbf0f143578e5e9cdb1d6c735c8410ecd39a607b833e9ccf21043bd4e658efa210c3b44e6388820262730c1ed0f331d7c41a87989cbf1a1c28c87270df139763448227067d396e1df86b706e139660fb82050049395e1b081bb01f939561d3819f07ad394e11082b2950316e42e38a809ca316e42b985849c9f037c2484e4d84c6094419f4e4b80ae105a724c34306e60f4a723c5730b4d07ce0f981ff004927c61a1834b13e1) (ReplayFast.packedGroup 6 0x436e41282c5059a05dc0b98f091c9a0f8417a50d9859640f240fc81f0fca161286bc4430c0e435636b86cf1fff3fb47ff86589fef43347fb506b825241aa869c0410ebb00a40a180f30eba022a868d0070115433e153860aa19b401c79f50cb82ce028a864c2a10c15431e2238035218b0a8c04c50c382ba3d12860c8090a1942fe14e826505e142f67368e72a177401404850b9849e01da85bc6d10cb142d622190b38daa181a06ac2a701a942c63b49005011d42be234851b092142b611b90109dc3164477050ab8e4a1b72854c0ab00a20cfa853cfdf0d661832852c3590629428e25e810c81ab00dc12b82f120560bdc15f8e6901a9428625c84da9cd303e4734509f891a03aa839c4b920e507860f08744a13b1d94045509b855e40f284cc3bb1fbd425e286909590161f82849c6750db942463ed874e9e531bb4794508f80720a9404a508d84be01da845c0b7025a042a844c6b906e1421e07080e50049421673580a2a1071e043b680a2a10311ec27f507f853641f400a8094a0fb0a6c80b507b8b5a104283cc237005a41de01f80f300bd41d63a2874f00c541ce29684daa0e3013c0124f47839e3d1a837c02d046e018a836c7690efa41ae05b810aa0d30d6c18b506789061d3c3ed8400a0cb1efc400506180724182831d02300ed418614f80949de30764778505f8dda417615d8618a0b70f9c0e550598c9e124a82bc26505e9101e30e85270b461204203505587ce0bd2829c7c310a941462d8857e886310c426e4f2b899a3caa827c5a3080d41360a1808ea0970c844285049897a02dc0865047806e095c03b50458052022a821c6ed0c25410672682f4a07f12fc4064fe3807e028a06ac0d500ed3cd61478f3e9e0f0a3c4224ef18b1a16a42bf4e798b5a185a724c03f00c1391e01f8e84940b015478c484f80aa02c2117c5af045d211e8028845805e0232421c0471083120c200483d82ce201c41ac007014509862d68414849f093c130833e9067011c200482f80aa02aa414c04f07ee3cea412c2c5015d20660148e78902f19247f14815810e3cd2406c02f1dd5201e0438ef08ff31a0c78347f789562812374c6831c8d169e34185a68d2319fc34846818d021ba2373c6810dcd101e1fa8406821b021c08643ff87ea0ffa202c3f50809100e1fa84028217021c08540a7810a029a187c2f9061d028604280a08153021405440a3810a028a200c3f508011f661d18e488117020c045408f8106023a048c0830121074e3ec81d28f871f643e14321907a0c823e7c83d102d1f363e787cc8ef31f3c3bc476f8f9e1dba3cac8430f29003e421800e8fd320bc40c47e7908e21123f2c84710291ea642787a886ab20341aa4223901a088a3e5c80d0f951f7e41487f88e9320d43a447bf906a1fda3ddc8350fbd1d1e42087468e8b21043a2479f9082201a31ec8330c7917b641285ec88671fa421947958fce10ca3a3c7e508650d563df835486431eec19042238f3e088a0e9c79503a5003e3a3800e8e931d2400747458e8a003a739c453010a39ca77ac6851de93b8e3448ee28f7311ac3dc4edf86ce3b7a760c5cd1d813af63448ebc9d631a1c7584a778d0a29da751c6851d45282e3428a0a882f0fdc20b441187ee1042725c3f71c9527c61a689f088df0fe4237469f8d0a1a7a34dc6850d351a663428698817f0c1c05f469d8d0a1a7218ac301062916d634485b488270fdc209457f87f615fa727c68b1c9d123e345848e892f1a2c24b44918d16124224ac68b092940f615089ea8b37176c2cd503b80aa39fa405c82910153bae0418129016e3bac0485039857640de14c89eaa06b0a641084fe7811a1d763ae88431fcd3fb62628fec9e7700dc79d503382de3d1215ec2bd067d40c6162861681ab0f8481140a5808e02141fa87510ed21f7403080630146029420080d5075e086c73c502f8d6609fa816c0850ea21da403080a301da05740e250238096408a815c3db05860bd2814c445204f053c812c29b0135408e026833e9cf33cdc030834f1cf1408619087bb107a1eac15950198056406275aceb50481407e222814f1efd1d663e78758a03b052c371501b8eba210c3a8901981e60182040c26500ff01fc0088080a02f0aec13d5015887a158423150138d8a1372808c0411e6d403e07a8545035940360208fd6842f097419f420f842e005410742cd80a60b34056500b8ce61b82804c17d067d3fb626186589cb7396c7994fcb8a723e82133c267067d1ef619087d90f793e0e39f8f830e811df6421877c9d8b0a7c7a647ff9d8a1ffa401cfcb100535560b78f589a0313340c18fec98a734046298c45024e320a680cd01024604f468e4d019aaa04c468050078ea24016421875ca00708041365001813200547ee4fff87f210ea7fec02b1d113fee0208ff980563f5a7fbc0291f9d3fd66ec86bf1bc13fce1e88de09fe30c0c72d4fef894e137a7f6cfe502313fae35a86f89e7300a479c4fe9864a03fa7f3c75100c13f6e34580510929312e1db8fdb031d0dc618183bd06e13106620813b024a04fc6254fe580323c6a620cfe5028e04cc6204fe598b204bc6824fe38c9a16d430e4fe18a9613727efc30306e13f76165827a9fb70ca41f444938d16124a7ecc75d10861d447ebc0f500c13f5614f8fd383ae09fa410c83d104132860a081451941)) (q (ReplayFast.packedGroup 6 0x1a7a67dc4c7098233ec69f8d190c5e34da67dcdeb016e38d4922812b15d6337c3178cfaa48b36b43178dd69c6b374c3178e349bd7390c6f5924519f9491e6eb8cf91c66491605b924382562baa68bcd170c5234d2920ce6b1ce53e3e310862319b12bde31086231b892bae8938ae79cca201a571c2811f1e0c147f64a098c221ce23fbca090fee2b8c250849d15d52b8e57384a715ed1fde25487f709462b8a91fc5cf1d792e6e7398b9b22362d125cfcb411ce62e7a91ed23d0b8e172c56d523d94de1714535523b8026004407552398d16131c26080e70322422491bc32d07823e3c7f651eb898a131c21b8439059647ac0e390891e620a0400a8f40838f071c8fe8810a46b11d4916523382ba148a918c835021548be09884bd021548b60a1920924573a7426d52299df23c32913c4b9089a1e52912c0470805140629a845889f713ec21b8500a447110404b52218a821162217c121085d487e08b8280a41b4014735920d011548762208460a437039406d8078a433120c2968ae2a42f00d48bf52158026025a909c36504dd484626681710a4542e673490b8a11712f4845520f854609fa839c47520e51f363e68804903305bc05542d3805200fc72380a31e6e01841d780d305a6086c40c520d8002028a905d005241300bc0a1808aa40f0104200517f888e45fa758c6af0a2a3ac2902c6b10875480e1d886e6859f004400d821482ef0b3c0bb80aea28710748a15201888a053c27c51ff8e821cfc3358a0aa3fb0ecc7ef51fb80aa02b22e4c6a50dcd170e08783708b77170c5378a6d0b7629aa2e1d1fb0b92170c56c51fb95ba16f456d51f98d5e1be28fbc011082947d621f845c9ee712e47b951f3a05231fa8f8c031052a02328f7c001011547b68df8e72a3d70ae473f88250876006c0b791e6a3d31bb430d51e7a1120a028f2c29903ae131c26289eb04fe0adc7ef51b5827a46d48dd51e38d7a1832506c039141947860a584c709f11e8e72887e50f45477e0288eaaa3bb1a443e983d2a3b7155c71e51d9823e13728ebc7651c6d475601491d3827a022a8e8d1b908b1473e0a79134a10b42143a751cd8d0a178a8e5c02f025202dc045875b0ebe1f6c3b991caa393052c8e451cb880245d425080ca886741cc25c8432a39305c40e451c782ba3d3a8e2d005238a1fb422c51c580821d6c3af87db0ea610042508060a3870f9c17b51c182be46f622791bd08b146fe3b787f2a37b1fac7358fe2a377152422c51b98eb21fca8d8c44b2361434601490d0a35f1b5427b511f889600a488f91aea36f1eec3f75105858a0b34882860aa36b3bdc04551af80821d443ee91aea3673efc27051b18082022c3ad875f0fb61d4c8d7c4030b8240428d6c4bd0f2946ae0bc88248f5f39ac3d751a99cd646728cbc67b232d469e3598fdea34b00b48af47978f2e07b2862c4472189468e11882f0a3430a6c8d04185830a02aa8d0c2b9015a006c13d519f8af219628cec04708a6028a8cdc53902ca115402384830a1a203c8ccc76f2289465e1038316a2e703d48b951958a1a12042095193806a45c28c8c3f7098e10ea8c7c2a304f5463635f854b09c1462e1a38690a30f461c0655189898e11148aa5187800e01828c2c0b722b944ee7f1913b0ed5460e0c18f44a3031f9c364517f855202628bec7df0fc145460b2853322a145ee376852888673a6c2195179a14245148bbc76f100910be015803f1fae1d443a7877d1cd610ba860c77d21813f167e28078a2eb12642005173807e454a8b8c29b013145be3dd877ea2db120c286516b8886182a8b4c0e70929099e1298266a2cf110c8aa516589823c3a15ec0ab057a02b28b1c779100943d60eb90f4a2c312740d342bd87820af2850c533214144fe89f900ca2bf4034020906788a2419a89fc751200a41123e1c029227e40320fdc1fb004918f63e1863ca2bb058425f810aa1a304d48688fd6a01306048044eb5843a3ad43fc515b897a057c08591598ef6069a7ecc03f1fb1420e25e815f2106042a3d0c01b04251d363a687a10489455e803900c9f6311d47d8515587ee10ea8a9c1650a7245468a2914f834e45363c7876ca297016419f514588aa45128a4c0fb124510be0af842f0145451e05b80caa28b05940515143809e09828a0c04708a6057c0918e6d814639b4045503583ae40d2744c23d1d1144fe3a8913da00a3c3289dc7531fad14c629884d8a26f111c89b5139888e0aac01c809ca26f0a8c04e5135888e0aa404d5133811644c63ba8760a25f1dcc3bf512d850e0232895c1dd0afd44063389100a253059c406508d806e4232893c45502ce029a892c1791e89448e1668f091e8944862b284fca23f4014046511d8cf60c6288dc0b70252201a88cc673202e445e0ee859ca22b083410885970629444e36a860ca223100c157910f8b46185a886c4032217168c75051098f76200287bc59321ed441e1658280a20b3af430b5103853a182a865c455219544061ae869ca137426c74250cd850e08dc8669010a1ff0d7418a50fd9cd6426c73950fb880643e67728e72a1cf0a1c11b90e6a1ef3bc486b50f585420842879c28721e308dc877cf3f21db401c79b501ba0363cfa875c29d04f543a62c990ce9cc3002473050e79e7e43963af87531f55438e7f68f0ea1c300fc3ae50df899e196286ed0070119) (ReplayFast.packedGroup 6 0x2d146eb8d9d17420c347f681f10b1608e49234b45855e39cc2278e471d0a00243178b4503de0c345ff8de92286378a5a2cbeb1b4a450c6cd4aeba24e2bac3b4800321752cc634586850fed016e21b8f6f00b527ee92780b71a5520a661e8cb11c6a3142104c4c3098e130477885d91fda123c5a2925301cb00bc925405b8872131c0e3814f04f236b48f5827f1cb60aec1568b310412039410082c709d6072c4fd8ef11fda3c84414805b0b5a491492485e490533bc47f6833109861304414807f092e17643fb49fb898e071c0a782791b5a47ac13f8e5b05760ab4598820901ca072c10082c9058e130c26083e50872166432a85791e4a491483189fb00ae105c59dc0e3004927ee212848f13f52cc66d68e5b0576071c0a791eb04fe0ab414184ed21660abc21b84c704f213ac08f8eff2472084c008802716623bc489585b11ede131c2608b3b249a49443118cfa9677131c26084b701221d6c7358b3b1ce634bc2278e47014e2f5c0b38c109677131c2608deb19f6188c3148cf896630abc0a784ed023e131c26084371fda49a45048f6f24ce02443ad8e6b1cce2e6c5a08b3b0c522cc25cdc4c1098e499c19884c31736124420b52698646130c26384c10d3e0cc421b849124d216b42e9845d168a492c9295269882e492c933cb0b24a72c7c71a8b08a49702443ad8e6b1cce2e6c59a523985760b1c26184c1087207fc91c8fed06620c8c02d8f2104e216b492585df09221042925c5e12493102c3fb523985760b1c778912b1e06282277fcdad1cb60aec0e3814f23d609fc15684ed216620a477f91e6a3d70c140ee8feca3cf075c01b8212a1671ecc18a835d0e8520a601b84c3098e10e402788291e4202fc07192531fd93bfe12f84c7038e09e401b8dad03ae09fc07284eb1cb613b477f912b1416282277fc4c309823fb47718331092e072c92287f69cb734dc5714dad898e13140e384ed1fe247f439f4279859602b400d82810606396a0e3c4c5098e09e41658d3723d6071c36a926321122b4c5714d878c4618bc6ff4d778082406269fc7810ec2024269bc6890d0e187213cc4c7038a422413c4ad18cfa0c5a13cc2790982131c0e28eff086e09fc13e9259060a075c0ee82af05760b240c8833d06263fb4369860d051224fc49480c112dd0a265688c6d0512321e14b82951aed31b66368dad05223602636c28b050e361a568d2510512321c2ddc28518d909e626381c5211209e407286d31a6e13ea13cc4c1098e071413c90891dfe10dc00a81ff13fa0a040c882c705760cc419e826b04d23dfc15686d524c6162c5698fec84f3071426384c1087216ec5688d3f077a09e484381909a7f2b442dd81c501ca1b4c69f84fa81cb131c2608439246e064419e80e501c22b8c13a80249a7f07142dd8ad109d234de69b866f0e8534de26384c1086e10e41ef83e7012e064419e80e501c200940eb8275055a2b8c569926295a316ec0e284c7098210dc844827f04fa006c18281dd0592064419e80e71fda1b4c27d866f1412392c7b78077084627ea2ddc4c7038a00542dd908904fd16ee00a81c5098e16ec15d91e68b7734dc2dd8ad1038a1304263801513fa0644073833d066210dc8448281216618441568e4b225600dc7f686d309f619bc2f1842713f534de2dd8ad1038a1304263801513fa06440738437203e3dbc0e690890e521cb41408a091c96178c21289fa8b77071426084c7002a27f40c8833d066210dc5698fed0af216ec2c58617055e0aec7b7924a8b77130426382830b7649241518ad7896e4972569c6d30cf213ea568c1c50982131c00a89fd0322039c19e833115a213a40e687330fed2b4630984c1098e3bfc27d87390cde34dc7f64a01935a269c2fa8d3e93fb0f041de828093f727ec56889fd093e2802568c4a309422b5a4fdcad113f612ac56945bb8982131c0e28eff086e10e42db85bb09f61b4c8449239246e06441988339067a03940708fed15c6077492982bb004a09fc93392690b6e3dbc21052698b6e1a7c0e687290c2615e491e526783fe09aa91bc337246d499622780a68b7716ec92a40a9808e114c05452538b62392a2ddc4e9038a131c26084370c8619e4337926321121d0c1f283df07ce3dbc0c8833901ce03949298f311412039c19c85b71c9610842dd826b04e200dc90d52538b6e10dc7af901f04d610ac20985b50b7536ae6fd816719cd345e68b80b71b55493662780b7248537ae68880b724a5318e68880b724990a261478289051a318a69fcdeb1a7d498e21b8606a317198c8c552618e96212a92fc83b10552b762e585c115b949466218c31016e494292ecd2919da32448948e0aa487313c6428c3b248632ba697cd2f192e38648948cf2a4b71a243438612a4b310dc04e801504fd495e02b8414a4ab130c23d524fa49e34aa929c1292499494663c924318dd346668c8dd31b5a490c66f405b88720cc402d8f20a497492c05b9250a497492c928cd2b1a4618a4688524ba496493e6ef8e0d248633ba925d24b0c5249340958da8a49b36d45758cd4a497375c0958dfb15d6339a6d5cdab15ee18847c78aeb0256375a6d5d2470c5233746e892431b552abe26384c119f6345c3108dd70c4234cc6978d0d09060c3455752498412040a922c72d0c252d165a48b47168a120c29a8ad09c6b02dc5754d378b52))) (q (q (ReplayFast.packedGroup 6 0x37606e8a8d06fe2a1206ec37907162a0a02dc69501ba1b4c349805b1de2278a02dc4371ede037436984e90d2a039402d84eb07ca1ca492d86130c323fb42d8897b0412109406f89a11356126c4d144eb80b6037436984eb09da072239ec0291fcd13ae26384c1211248dc72d82cb09d51a4e06e86d312b21a4c36a84c5098e0ab439e925b23d5256626382bb1cb620a67f886188e7b256413d469381ba1b4c276805b086e3d7c834901f00b6131426386931fbe0cd47f44693886e03742768f5f20fe407c36986d50d2a039402d84c70982396c7b782af058e0b2c16484eb0d261a243088fed0e8216a42d88f2501be10944c646938982131c02d80dd0da6396c16582c909d613b43098729039116860958d1089d7036c0c840dd898620a423d843701ba20a4275805b0d26025c00884c10b42039426384c514aa3d7c568873d002a0a04504841713ce407c1638269055e06d47aa925905463dbc33c84230bce26364fd8aaf128e04244c6469381ca1d0a06eca551052039434a805b098a131c21b873d14021834150869324b619e457191eb12f6082401d80dc940310dc02d80e513ce131c262873d0e863dbc0da8811098220a42d0869509863cc415782c71412496c4bd8f251c9611ec21186790bc23abc91e8a0094ab039402d83610e8527ee52b8a59093e29524f4cff10c39037621c80d981ba036401249e3a4b63fb24acc2bb05920ab47ef827e92ab426413f482981ca016c27d81bb0e851a5621b8f6f0c8e0c0c72d82cb098e13045bd8331065a064459a8b43170a059c29a89588513113c7424209858e0b2419f41c78b320a842ce40e5838e016c1b4869f0d0a03940a7901f01fe0cc406d8fed0b5249140e440e586d21a7c26184c11c9e1a148f584c7051217642e686170822184c15d8ff104fe082416580e51fd90826778858b0559039614185cd0c261c9430b82af086e176422e868509860394156820908f6047c27d40e58986131c260847b09f6047c0728b0b16110a2618a91eb05123fb418383030662396c13f80ff057620a415686938daa498a144c5a92255071e02d83690986131426384c1086e1b4c33786930ce219b427d9263023e053c7b7827912aa12dc54e828901ee02fc4148695038e0a3c63646958d2a324a4bdc2c7059239a2414c9e300d2479a144c0ff066a3f7c79882af05122bdc14181c70d2a20a2144c42b05120ab44ba495580b61b4c33784fb03761a4c32383690d0a0aec8f290550e7e185c11386ef1cd209ba0e3c1c715d6188492e41c799de38348948d2a80b710dc7b781c7023e2a2402d8955098e09e4260828f0c522baa494c977125212a44bd4955898e09e44aa89e9055e13044fd49e980b60b444aa84c7098a071c0a789e91e612a264aa81c7029e324c02d81c7029e1a524f1c4391e751a563148c8a80b7255402d84c7038e053c13c84ed023e130425b89e315121a4c34a8671153a0f9c15d873f1fe209f41418ad7192647940a784ed23e63194598830d15462aa41bc8ab69663160c6484ad7823e131c2608ad7011e1d6c6778e0d107a34aa56bc11f098e13045758621029e131c2608ad6963f18846764aeb99ce023c3ad8d231bf620f67338e6b08aa20f254eca9d1bae31d466c8dc51a2a37240178167052e3baa54eca9d15d631ec3108c7c8f031e043f84aeb95d60a0c57b8c8718d92bde0eb89eb042a083c163803704e12bae04790050fda2bac6e88af71ba52bae2278500953b337c3108cdc9513255426384c5038e053c13c84ed023e13044f3873d1e620abc63149e392aa016c26384c5038e053c13c84ed023e130433689e70e7a3cc4157925113c6375c66c8dc51a2a372414b8aea93c7130426384c5038e053c13c84ed00b619b44f389550e7a3cc41579251010613ac08f84b7005e022c3ad8e6b1512113c7428007001634643a386210be2278a544c66d13ce1cf479882af24a2334c66f8f8f052e278e68b8595055a278a39ecff123fa1cf24f3c3e70e85255602d8437098e071c0a7827909da130425b92630c1a160433d866d0b22165c141829d0e8606c45448a9d186231e462189e712a92a760178d111dd62a6e6da816719a92a260a7811f098e130425b8a89153a2a6c6eb8b1f005e02443b1875b0f3a399c5988d9d22363432598c239061a07c258fce33225234d254dc14f098e130425b8a9a953b2e8454dc62f24b92a266198a9b0c5e375c6338ca3151231224aac16712a92a6e6358c4f195e3214544c167061a2552543c3e520c527a62e191fd0395279e637830d18c1278e33d866d13ce2a2454384a713c5279e4f380c5153a12ac54d49e793ce27a202dc4c7038e09e42758dad1cb60aec59891eb00b609fc150828309da13ac0a7811f086e3dbc93184c1098e2cc41578b4524a22c2c5848beb18692c2e26084c724a22f5c58f8b0b17d73fb42c5862f24992c7e26084c724a238d458f8fed016e162c317924297af328c71a8c48968b0abc5a284c7098237aa5a2d263168a2f5c2c58b351fd92f5e2c08b471743375c6668cf9006208e418680910f3207c25a3c62f19d92d169318581098e2d145d08dd71a1a2d1c0188fed061a02442c587631a6a1e7411c81f09743498c5a284c70c5e34a4263858b16863fb25cdc58b1fd92d160179263055e2bac2c084c101221d8c3ad879d1cd6) (ReplayFast.packedGroup 6 0x832854c6410c9a1672784cf0921514b4634580e7067d473634491cca59f16b4818426f85e20bcc1af826ea59b19cc2ce52cb883e39ba93cc0db01f9420e0939082a2b7049c8ad51dd8cca49e26e4c2e323b933e62298cf892f711546e44381870225ea964c44b237544a625f9128821b04a408651b1805246c273dc41f1cf50be601582f8831b0d1c0c6527788823dba84fc71124ed210e229884298fb00a463e4c87851e321a02dc56500b5015e02b909e83a70bf40e9421185420842963c41f1cf949ee2dc927a9c9700dc725522588a64892929c3ad24a54b16220809a9e5705c47955049825a41223fcc5bd0ff14b0e33b8f008f731a2c3dc4edf8cda3b7a960c9c7133e1c544e442b5856a0adc73452bf8886464295ec315041d39de027841b1ced4aee20c8e6ea573157494c52b78836118295ac7ed2567153c50052b189721432957c283202d428e15d82f285f70bfc17d90a29daf3b5c309526d806e49b2934c41f0102099493484649f2b106c7ca42f985fe0be407780c8a55b00a480d52ab8ac21172954c7311de94a9e2258c50a54b001c3c5877101954a8e29c848308a2143273bc0371ced084601b825f03ae164c10852a186d21a7294fc44f24414a762a791268f0349fc3c09184974300d4027841b17414a6e1518fd2812b00d414d8094a53310fc231502d807e40b294bc4e508754a56226852f08b149fe226927ea52700fc8a25291897213727c0c3f91f0146160909184a51f38dc3ac8779230d451e0909146a32b4654739528d9a2e1d3a0f6c05f001207b2945c44b0052471404651a3855e468a944c7e30eb24062943c7530fde4882942c0411081452e8a5875ea50701043ad87db1081475e26d844d14133a6c50450d18a8248240a1847523ad422601f90d0822f045c84452818882409293fc53d08b1203e0b284550a6612e4407527d889e46ea93ac1b700f125564aa827a902f205c7ef5053883e48721b6c3ad0d560db482986e6831b49d40c6918a908311444204c5381be03f2620cc4118a549ee11086e8a4f30e3c2fd86c88f831f0475b51dd8692172c331871f23b949de32e85cb0d2149d6331830ea4e70d5c938c677062d49be39983631d0d20c63eb8830a4db095c108526b8cd61a62934c1c105ed499e53d8212a4bb3bcc37352598ba6184a3f3c7e710711e663cc81eea4a71aac340525188320982927c67106ba1a7a926c35d0ce20c5a68bc4531a2d1f263e48760a4970abc17a467d8cfa1eca924c3f707f22a3a923c87100493b461b1872d1da13dc60b78fe51ee1486e03d921b04cd4916157827ca48704d4048523986c203f291bc9ab246729dc53d807e901f203c286522b94f229dc03b516d897245b2905c13d011d47f66ef828b192502760a6809ca3e7051c047512d806244b27a6c2831e9947960b386929f5b1d7c3a98faca35f01540125199828202428cac2af1ef5452e3a9901893f711544fd513f8796403a89ec1391ce93f161e68fc49eab05e47aa513b86b60c4a893c0f1034d4446027807a9f7f3efc26e50bb853624fa859c03f227526e624189b89597150423a8aca82c71efc3f740438086058c0515085a10a0182853c0491cfd427601f8ff8a13344f43f64fcd80223f32744c02d1d1140d601b90349d0300d47405069883610560278414901f203c3b780a280cb01947dc80c89fd30efc30e4fe78fde1d4c7fc4fd3806a398a7e2c6c307393ea625e880c9f1f482c3b44f3b888a3c2e0a68f7e8217157c70a40a182be06ac3c587890efa39ac05380a1085a001c0854eff817205b408c4ef986b20c4a775c13f1f41396e02a82609c97092c0ea820c9c6b3a740474deb84ae0bda6f4c5970b1e19626f1c1b3105d374e21b860a9ba30bec1d587bc9b9305943494dad80aa16c420a483388a620ca6d2c54f01ea2a2269fc2a11fa534d62218f7d1a5f3fac21d4d198b26111c155860a9a2f011c73587db22223a1268ac01504f609fc15b90a699f701247e28f4499f3210c02391990fc5337e2208a0c99bb12f4093810a99a704fc29984b9202531f609d809098df153422c4c6b89721e7c7358533228a059401e919490671f6c73580471066028c631c48124653146020840298230a3c0464aa787a22a9a5ffc029027a44fa5f5c5930c112f5e20d845e974301e420980df1e152d1626e909d10092c2e21f8af78ab61172575c4c10aae46ba571d22b011d2b762208f7e95af00a45444ad180ae452a55bc83d0eb5288e186828514452abe7d482ac954f15440d64a098fe211624f6ca0913da030c5534aa99df2022a553c0c1154d27de01f901893db27b44e749cd81de0c344e649ed93da031c4fb4aa380aa104a54ec36107d92a3e06f8492951b1f9441c41e383c607941d0494b929e252424d894a951300fc2278a83a3a201823d0c0110f411cf601f873c94b3112c52bc54f08b129560788930946f0dd44c24a2788a620ca512c923128203144a44a09939e28bc0628a369403113c22c49fb82ce3f8a4f3c14113c70a4404849a3999233bc2c18cec931b12443fb4381871a0e4c1c08aa089d713ac4bd8a2306e6289a4bdc4eb06ee0df4542495995ba29bc2df8a6c8d2b0a9c3064693807e42140314501889a1402086c0b7005e34fc08644eb944a2a0c1c48a8c81cb31b463e40dd81ba2a545458373151d)) (q (ReplayFast.packedGroup 6 0x26640f1808f161e2c240f28e730f5e0b920f1c7630eb61ec43e58e6b05ca078c597494386fa4fcc5a683cb060a0c0c14082af27ca34fc168832d06460fa44fc89cf06022c645b1813b011e1d8c3d882e504624ffc9fc860113310df64e793f305a22d341e583f727ca0c0c196832307d20c049ff8985131618141be843b128613b40ad49f985064f924e7d3f527e618a45c7419d879621a20ccc121253906560cc819d032a28e20ccc9f90332273a9ffc30306024ff64c2898b06fe26729fdc303060a441a9fcc96303ca26129fbc2af265d4fd61828303241d4fce9bb8b64a41b1fb490687eaa6b300a49ac533d86060c1c99e53b780664eda9f8c44523254fae9f587eb24f94fbe01a9070a7db1fac9595377860a0c0c9bb53eb9cd6399c41a53b1854e4ec28d4d1a90eb526de36289b6a7d30c14181829d04fd4ec612b93b0a7ab112c9ea53e781de2492554c02f155141c6182830707ee41c27f3c44b00823f9c8dd4a3b94760dfc51953e5860a0c0c13f494386060c044a1894106e625129f1c4c725b9438e2c890e2a7c3048c68d53df8f12069a9e5c13f2795165609c8c8c86230c442ca820ea7bb3a7427053db806246d252bc13b14ae023a5cdc59117354f660918d24a7af060c05753d5805247429e9c92f01194f4636a8608a3a3153c8e853cf8fc2202c285504b805a412a9e6c35104814f2e36284e0a79311d449850dd8cee0c62825d00d052a43721e4c3c92095490e0179242a78f40143f68500a18312fc860906a94b33c3480287ed14b14f160a1904d27873a7483953c18062278a9dfca5701194ef60198137061a03229ddc0df09294ee614b82951b054ede18681eea76b00bc0198c64a453153c914479982820c343cc8090a7670ae487552cd87f610d430692cd0c154ec601b9380a75f056c08c53ad8a9214bc62d53aba27601fa76ccc85024a317268ec1291a3907263228ed880e301c40e453a98cf211dc329859c9f8f0f3c7e353a78a9a4b527cbc6c31f2d33762a192d484ab16ac106424984aa092419f483582be20d466e53a5897a137a9d1c41b1cdd4e860e78744a73f013c20d8412a73b112c22c539b8a2a105a9ccd02f12a94bae8aa8426984719ac36e4c1da5d6307429d8c22a72f0a743065395887e440a8e2c555253124be22591c4873726ac254892e861334fc0eb836b0c1a083435e830907354e4e36184e0a72311548424a57a00a1fb452b52b5a00a4ad29c7c2af05e14e363258476a71705948ce53898b464c8a9c3c3b90c312cbe5978e7316c54dfe15f937e87c70f8c17753858ab611929c1c6890d0a17929c0c301060a08329bfc2c3067d4df672682f0a6f710f49b753799d0e1a7433784fea66f0c0499b537785760a02724c7591c914d6604690050fda1d6c735844f26b23f8c0ce8a009f3b3e7480b53759d8e022a9b9c257006e4b929b8c3e720ad0dc616282811e661adc1b8536f884e11829b6c5ad20f6495c3098ed70922193c37c512b8a2a184a2d5c67b1e0116362c685ab225540d612b9034a6d72b442468416a6d305046f353678282375a842c03f21094d9625c84d8a6c739ac3a982d2a6c310dc230535f8aba11929aec2bb05e14d6e8fc8618a6b33cfc8038e48a6af10243fb4f218d0a1a1c3a041c99e4239a206dc1cd01b607229aac38b12dd4d4e86f811ca6a3159c232534f883e11929a6c76b0f76210a888c41d22214d2e2d68ea0a69310d423153478596443a7f0c6bf1fc14d161e381aca55710f495548119fe220429a1c53925fd458624c9160a683048c0d352918a664a4299fc3d103594cf6263811ca67719cc2cf484d909a1b9a99bc357067d4cbe1818305050139c601b8e709ee34cdc7b84fe582de3f9499740cb81e604b40654f898ab213047c453398c22178a7cfd08b1f3e412299bc01110314cd68db884084cf099c734807e82f305e47a753258596075c99253338d8a04cc26e53319fe23cc2997c16f20394cb60249123265700dc07c92d8a6530ed41f547ff8d8a1ffa3bdc77b261945763be915c9f4f05847d39184a64f16a43094f9f82ba3e7a980c0f126014c964f48280a6470abc30a5321888a3df28e8d1d120194c7e2d98416a5b70b2c79992db01613e6e0ae8eea9e4f00f47cd481f80720a7c79345bd8b7a15cc40f85a6a63b1e4c0d54fa38d0e1a247d1531b89724a8a98cc6ed0aae1d0298bc38b03194c5605c8024a627000c66e465583fa3be2323c301060a191c32a859904254c4612d824b067d4bfe24192fea61f036c19f530d82c24c1a985c53d1e3d4c2600f820ca60f04947d044db897a136a3ffc1ad0ffe13823c1c0ef230a1e0c3bf879d0ea607b2982c00d019d136e09384daa607111404e424d87a214fc0d54217849a085a7acc1831eb14c0609b81aca5ff058425f850c876f0edc1f452fd827606aa97dc3cf03554be60248055084d4bde16080af076e0bca682c129026a050c68241fb841607ea0c2c05103094bd625e813109b94bce1fb842510d54bc621b860c857b014c15e52ef8d121a2c02a8416a5db393c32b8e68a5d714bc2a38c2887c30f8413182f6a5d3050c6b752e78d12105a972c42100f54b8e09e90a0a5c3110c30352df858a09ca96ec3070606046a96dc15d0dca143a96cc25b00ed437e26890dea5af04a404552d58d1e12d2969c0170046) (q (ReplayFast.packedGroup 6 0x11c3ae4a5b9e320b2c00d801d087602bc08b8280945f106422e4647805242ca26cc41f26a1116e71393c51c4102e67a2804924e901b603680b9087e0aec2b381f583ea384470a862d1b7107d60fa8db70c3e36ea0fac6270c46384a05cc06d0aba14ac21f843d088202e46498e07235e383205cc0b9087a01b42ae84d91c06120c2208c8d08b607d421b84790c8e28bc5668081214e099493481bd036e33a45608283023244a46924a2f887a01b426c85670ecb189c70446478ace38242ae86470c4e36ca323ce030102429c13281bd036e4eec6748ac10232296c0b38d2489b302e4036855d0ace14ac0fa844108ea13640a186471c1e1afc27088050eca4134141828f24d236d2323d3c505060a3c14b92691b51136664a8c8f0d7e12e4228848309b21ff43ed879f2562142c0ae86e51e8a4a3c8278612817301b42ae856703ea10fc21e8441191237bc6fa8df101524f14141828f24d236ba054cdf70c3e37ca036c1f500da119420f864701520aec6d740a98c4637ca036c6470152119420f843f087a1104588912520663d14853815d00da36cc7018a2f1a4901b623c815d214e449423a814318da01b4643904d278a1d6c6938e67173d01b68538049086e10d4036932b017131b60d7894896232c44232841f19da191c15d862319a92c4615792410c8e02a421e875b16222cc2631c03101192cc60178dd9052e4662588c75b0c8e02a4588904d051e0aec6d44b11852e47ca56dcee5144d191e21e843f1c0e07d46fa80a90c8e33bc89290331e8a3834695815d0a5a114424190c08c8f381c1578f8f1ce50e06419875a856b124c32985b48153119420f81f5087e11046498c91191202a48538380815310dc6198b15162e324c1578b110152057432382b515b52c463b587bb1086289c6478481057638f46388ae18c4e325256dcc910c8e416c325c61f1929191e64883818c4631c219ec4370152318c51340b9867a02e2036c0371e4601b432340b9870200dc8319023044a02e4988463f82ce2d8a19ec33d0c961a1431f8f3d131907163ed8a2681c342f482640b9865209ac0eb802501c202e40ac81c4959b11d46d94a9b95363442564cc6516622b32561cb3118c92b06009801900f52a666438c6c9527006c00a807a945f0a3c81f465788ea32321c0c3b50782072a0fac41b08ca07d4834822d0d12106c0278413087e10f42b3855d070201e401b92e920d2106c02784130ace15743088441087a10fc344822d03ea0e0403c80370b5a040c9198a2f0cae2a4c23c85c5159a12a44ff4a9388f22b6c56785f7162128be5178ae10e1a2b02517c71f0e0a2b0a32bcd91196a0a547224381850603e40de8a2f25da393c1e183bb0c8a193c34e86d9062a0e046f082b7a5821c1438686ff159107d620d804f082610d415b8e71006e3e1c03c807b1e4603dc78883b507860eec2328567037a157491987b903e600940fa838115322a4c6f042b7a546110421f841b056e195a974c1bf03724ba232bc07f05ce0ab215bd2a320d208b4344841b009e104c21f844108ca157497682b705591246198865709214ba6027807f03860bac1af826104d54b5e175835f26512a4e382870d15254a8e20d8974a51f32240238c32a513111c72351278a72449a8a8c13922a1490e0b3908b1cca4672917d20902864f0a8dbc04125124a128d7c4b9246945e6971813d22f22014000876523a5467e0948aa8a2af4cd422c4ee9805e41ac77492d6a12b210484a92a2a2431fbc861c75313ed425e29a8459236e210a808c6d52241391e0a48f7e99070b1482a4c45802644da5d5c475251d20d63be8e6b10692e7e05b922e970b05c480e4b73813200544aa4b6f8992132c376860d0c16184c368919e96db00a48ab8c1095d700a4048457d88862baa114c2290afa16d22fec15f233910c621885fc96c711542419097144d2d761b1866d0e6e1a72519c715262d28be0e0836118a528b6516828b050e360a516cda9052235e231fc63f271913ae23a8dd8870313ac1c08a33145a0dd45174a33870e0dec5194b5b990604b46224b438c4a37825a0c2cb1cf114862608520966b02b41e080aa96672ccc9748c5c966704e409a8caa965f144c21d4b198886444a588c4751c0d2c3e098808a961311042314b078a964cfa071c46b01c602fa57fc66f0d3927e6213936092c3258c16e8960939f01bc5bd4305819e129c06441e3971e078c9fa8b1483c727e45c788450eb60c1459a81e316024fa45b2862f1712450c68b8b7283c72e3c1828b3503c62112182c37d16be21143af875301122bfc580803b060a2dcc8088237139d2bfe0378049224a20645c28b43218640fa4e7d3e916c926662278e46930b052489a4305860a0c1c1fb91ae9287052c9f141e38eb6113c0f147af9d0a39ac3f5922086fb0c0c69f41e39cd64fdc723406fa7f64fdc0f189cf27e64f94141806f16522d6c5a0844f0c5e2eac1be8769200a490a1becb41173e391c8a18b0680df18a49f9406980de01a401241e3939e4fcc18283031a7e0a0415781e316222d74896875b1cd618bc5b7837d05962ccc7398e4716da450c57f437d889e0b2c59941e3969a04dc9f98b4d07960b44196832307d24ffc4a1837d27e62d341e5830506060a0415793e51a7e0b44196832307d227e435e86010596273c9f98301130a) (ReplayFast.packedGroup 6 0x4e643065447888e10eaa22c35f044a09a2836c9fb02ce12fc8365443816e003a065cfab1f72032aa20c487082d50fe2348de8a87b0b844a2543b8516354aa1cc677062942968528214a86f34fc81e84470b260eec8d3860ea86b2cd40c55433887e182aa18c2a314c150be157918ea32b1fac7359194a85b2cf4046542b8a823beaa14c0d901f90b4e8f882d2a84f0a5479f5425807e3a629d0c43f2532118416291fb2741508e020928d00c550862b582730ae14bde056805105e24bdc124541f927a0b8c4a2529787661cd41f644f189e24a5a99ec3c30d5e47e436e91650db54c3e39291f8836b06d493c52a186c61a6a8adc3630e6e2bfa87fc3c1261d3f1e334838b061d2d6e1ae8b5a967719bc9504a778ce243fa074c0e916751ed653b83f30cd61cfa133c7e90f69094e1329110809b094c026804b04cd094e03c807b04a639a25d2c15d1f8d2d262778476967f02dc8ad4af18b8a26aa572cae509462bc259ecd170eb52cb659f816502c22cf499e8b2c967f2cfc5d2815f267a2d22a0ec16f1049506e25c852f168950663af8773282f02dc0655415883e4d7aa09c03f28214ac629992b0a82339ac144540f855e0a224c7c98906e6263aa06c5470a96356aa05c51b1fd54f6620f8102a66f4cdc646513187721be22cacfcd0b2a315276ac1391da93f360a181351ab92a7e01791308677095c19d47138e261c0454f433b806e3f3403d42bd86760af299bd3d91ab931ee5d98c7b047a3182898c143241244c4068531f90c60b6c42f52bd894a21da080c05d02013fd622386069e3f14d478f4ed99fea3b646ae81251a493fd66ec8d1b024e354a76cc13f0266340a6abc1451bad347e0a08da89a3b10dc292422b876a08ac99b405980b24c7a683d0a719d92d6e33892bd24991ede3db8b5b028634725adc7b716b5321664281431bcd1f9e3f386c6968739342f34afb9bbe2d0c6eb4ad995b23b646274ad995b2347c09d8d0695b304bc0918d56950334a46ee812f192129fe53f8ff51bbd29fe36186c11c0d29f62c085c514f91ede0a0812b0f6d29f645a85c7122929b653e8a8114fe2bea535ca6d14d6170456c4a6b94d629b62dc85c714d95026241886ea80f05145215405828605046ec54038812124a8fed1fd051a0a3c63f40cb805611d40654ee9897e3ba2a00c12127bf057c41e93dea7ff113c91453f99cce1e2489351ef805247ba9fbc1650a6612e45b152f580623bea7f7c4bd1fde4bd2952d1bf0511454e0b29153254a449a8cfd1cb233d4fae0a69136a72305949c8510588a644129f1ced723f14f0e1508d3f03ae182c30685970b1e4e643598f810cb2133c21d53a1859a0b14818923f015e186472f8606a1f7011c22990fa8d331a64751866b0c0d3ece8ea813d1f65027622282a9013a005483e539d806a026297fd3a1050146ce15d827ca30307f41ec465f8cbe171434844ad890614dc256515d861a00127edc549236646ea60fc82f1fb602aa600c36326f1198e27986de83e3198c8c59181107107ae016805e800b07c400281ea8d731ae44aa4bf397e635fc6008be897e72fcc6e68237183d2fce11c823d17e542562c18e04901314e425f816108a24bfc84a8809000e457299fc3f7084d4c2e99f8d60904f171c98546538ca6193426944319eb6209c218538da3fe0bd253fc5c114fd34f60b2815f1a792a86550869094fb172c2df85c514f94df692f8690a67f358c99ac5831a854c5e2ea8ee2892b1ee4012840f01d21252429c6e70c6e20b4429530b83ca36426a4cd191a914bb622793ea9f7f15247df927ca5d346748df939ca5831864309822d0b6931ae22a813d18d54a8e3b587bb2509457e014915e9ccb446c73289faa4eb442483951df816e12f401591dea4e347543af87730ea603bc09a8475230d2a5609c8baa950701045414a8b82ca449a08ec281003e0472542c7530ee6461a1c8c3bf05010e361c6839107320e4c5554391871a2a541cb8a84871b0e341c8838915153ade410882a9543497c31b43d986b249c21eac30106b20cfa1d5c3ab1d6d0c6e1ec831b07a90e0e1ca838315412a961ba838f070e2a92934d27f237e451283ac3f5008241d2745c02d1d152f865f09241846e300611f8d9097c3300411c8be0a0a305848285011888640427cec2cb1f3948060d883b6a247064c9854f898ab2448a0ecc58f03b10c4612e831082f705ec7c4509f86a2427a5a9c06f16a52e8e0f18ba2814b114c0524f39810e3ce2032c02b00c9461e0159186a3e703bc8a851ef9fb247528efc4751f92458c0654fc98a823f22635cc6b101e1d6c8f74a89805615040798a88a3a31d3c80c51af82ce12fc29a8b62a2b300a44979044a2af112c8e8512389824802882c0470dda43ee30c8613055e168c87d50e3855e39e284bc44f212d43062288041217b14d48ab50b388321192005c455010a39ac3a3800b2289418e16681771e1141468c2853d024203bc8ac4ef79dee4a7a78ec0491e3a448a827c001000e3ec609c8fb0906b1fb441a87ea9f1f162c87141d983b241427c3c445029e3d7a791ce7f00a20b1497b937c9e2339fc02a91049d1b00a44974e71822a09fa722c02d1b491e5e016879720ed389e73f82cd23bd2a0e2258a82975700ac2a080f3175531b620f8460973f184c76b8fea96230a6c74690168ebb))))) (q (q (q (ReplayFast.packedGroup 6 0xfe41fb88770956127c42b8a8f10dd420603b933ea0eb16fc2e088b49167172c4594fd387ee37da0cec19d1929352606388e891bf233c1bf88de916322c42e58914833b067400b801d1c0235247e98f411b76337c8bf8e7b1b2a040c70a8de11c260c342c188d52276195403b4f41814a359416883ef10d20f2c6f04d49981e02946b280ef01f6215a64cd2c90fde318e3a9909c974f0dd41b988b8833b2e9c31482d1014a359470a819d1bc20fbc14283cb054622f20cec62f05a202946f083ef033a35246ba4b9590ca0dcc4334b939a2e1faa593c60b0c1a40bc7704acf9a2e4fb20d7cb3d18c5029600e8b271b76029473f8cf0814b2b3c0d78c0f193232549798435164e36ec7a08d9521d238542db802907ee37dc5ca8b93014a401404682971bc13d0664c8c95164e36ec7a08e151bc20a4414e88609e83326464a83f71bee2c9c6dd801d052a318c3ad8e7f1a2e33c20d7c1af20ea32520d7c017003a2c9c6dd8f411c26099403b8acf035e38027a0cb271b762b3c70093f30b6e18847a08e14a0eb2c9c6dd843523253d0692d83fb002e00741fb92e501aa3b8c30b82e72599193e21c86410c9d32665938ba79b7610d400b9170964f2c9c00b8c951e82382423c847510d92e1611b9074964f2c9c5678b3387ee108c4354b27959e3804593886b002e00741fb8df7089606bc03b8857211a177c6ca887700620a1c2558efa835f0fdc6fb843907f20084547886f21a2120c7048e0f170a15642918129035e216a593c86b159e0fdc2104b259202221448148fd802e0074915488587f20fdc255849f110a2a3c47e4acf9eda382423a8f6d08f221b2565d2bd248d2afe88d916f10852ac667c8c98947745f42574a3594760dcc1c58a34952f12f40968fc8902f0aec40b4a6f8b263242534c36f1a7d299e2a393928c9f110c32786cf210127d6228804702ca028c4f7d14d1f41279621f8694860f10fc7b7422d860e02f46f44027804e18049f280110bfe4554537822c804f164c0138037084d08b620b86892785082e707922f1c1108163158dba804f0814013820b0c022794398895927ca08b24f2c027040a164c2ff860127ca08b434c8958845b08b481e46b1a8de3af4309422d8b2608b43588ebc804f47dc01c80270b261af44fa89e50bde27d40f189ee93eb082c8fb8039002e009c2c985ff0d7a27d45338a69164a2c9c5674a699bfa14ac2ae843b166612dc5a24a67a3ee164c70249f5841647dc01b8039004e164c35e8c0b13ea2e9c71d86b1236e387a4fac52b1922382c25c81431689082e2c985ff041627d422e8dfc93eb082c8fb8039004e164c2f781e313de1af44f2ce051922279470546b1a4b61ac24f7d485290e184a4f2c14328351ac62ff943f22aa1ac46f447b58e664a82105d1f7041617fc300847914ce49bc3da845d1bae279423a8df893cb2a5c5568387157d1ed63008037041652148fb8a6724de164c3da89e508f22b2a4f2cc071bb203cc4f289ef070e27d2533d1f708f2082c10280390bfe17bc4ac845d14d2078c5338475191a521c7018535089a2ac40638aa8a90f1a2400b85ff159f10ec90284c91bd1132e2658de894cf2b3c5334a6988f237e45348475159f172c56752eba91625928fbc601040a4baca4391f712b21a242c786730bfe4f947f68017087547de00b85ff1efa47dc34480170b1e17fc3008673087652369f28feca3ef164c8fb80371c16302c8db8df2a3ef4bac8fb548b8b9626aa1cdc39b134152266f0828b1b754bae30085ff0b2600dc00a92eb098e4e62a43c6d50b2617fc34c496d92be0b6c4b654858c024f942ff8687278511be23c846ea9070ccc2da8ed6a87f0044209846922a929be34586b1287d29a65378a67094a29a2724d2851c921f8a0b1c44b095e058c22c4d6b9ad6052465354818d5e19ac39286da868f0d1c32f547f85c6090418f83d6a88b0f1c1718960a62b050462a51a78d661b8285cc325064e0c8c195832921712a4e12d803700fe2a4c1ad820ca017012c98a430f85d65112133c30f04ce39423e0c7c1106d0366300900a80d30d9406c806901fd0ef608783bd234d51f60dd8f7483cf17140f3818c87a70e941e9527b86ae0fa23e9c34d07ae1f4c32f4eb7a4f63adc31b547b898213f2a3ccad1082d51de11f8692a8eb04a462a94738242311a34ec3630d3937460698dd0a8e30d5c1f543b7830e0edaa37c613045a18624f3c03113cd425611485b507f600923a6c3a504360d243a6463b9c0e42546c645898d96181a2c3c5870c76162240bc2811fe2205a7ffc44324b63ffaa36d01117372e6c85a41298252050468d546b98223442a34c68f0959519e81c8d08831f0ca4192818ea8cb17fc21d4ee78982155c77350a5853e075c852881ea8c70d5c1af8212a8c3008c7c5545f8cea11daa2ec6cb0da23e02a2dc5cd0c25511e01190168a6312e435f853084fb0a8c165827b04fa006c01180b1022e511a7a5d2051e955166199832504e14f3610d82db2799515e21f8698a8ab113c05191bf24f9478e7ad91e309b912d607884b4a50305349405157805a455a8ebc04100c6170495347f18a5e12e48eb433b9d361fc494a425584ae0cec549825500fd514e132945185364d72124c24905e9513e26693aea89b143c15786e50c3136b62158daca89711a428d84d2a893) (ReplayFast.packedGroup 6 0xf6411888fd002e007419688a907e2070403b424781c223f419583231f02071e052890f087210d400b802107de3bbc0dc8119012e193c3db8e7a833b06741ec824705be21820cec0e111fa008c0ce83631f19067647e80e107b208c430091cd014a10d41fd8023002e178c0ce8619076a4ca4a38832328c6435418e81c712321c1448a41c787f207946c6847528be071a18ec8d90e0a23720e3c9030e0a241a0cec3d9046218048e680e1048e23f421a83fb07721abc308947107d60c8c1b090d521260b6c4628881018a2322070c4eb07b2091c07082df1179038605280e1033a0a8492690e8833b038412384eb07b206742f780a50c0223bc16d831d118e077c2c38813103a1fe4478861111a103861518283048e13ac1ec8231087210d41fd8023002e0fdc46781c70c0223bc10981e505b62d7c6c48b6118ca231c86b82771d2e36340708cc8838f10d430384eb014a0fec874866d10fe071a18ec0a507f60c0492690e9223618048fb868721ad04260848d1a848f22b421a88b50c0d090e123831d048522d645688fd16ce2d9427583d90462029421a83fb0046005c86a88b511de232c6bc82131d861abc468d1012235232e0ef81e523ee233a45ac8fd16ca2d9c6d4843507f64354456922b0046005c1ab9463116a35e2456c8fd16ce2d940ce8db700460fe477088ad0c0240ba456c0a509d6067447e8db710fe22b447c8b5d1fa522b647e819d1b6e17647e9487f91ce176487445c18bb223ea275c4eb086a181c0ce88fd0b8236dc27583c7014a43a42ec871911f5170617183d889d7067447e80a509d636dc1e68ddc89d723f405288ad09d60c0433b85c11f021abc8a645c196ce0f345b544eb91fa029421a83fb0b8221fc5b590d508f213ac436487f87b208c443f88fd014a10d41fd83cd16ce35e486a88b59b6611e445a48ad87b208c447e80a5086a0fec1fc86850cd63a1c880832310fe435423b88ad079a36cc6bc88b588ea0c3446848ad85c636a2454cb65160208dc5af487f8046005c2c982128b832d941e68b6887b322b41ec866b0d0a10d41fd83f91d0e440477a832306ce21fc86a88a908ee3b721ecc8cb115a0f642e080a5086a2e2461186110c16178c2f091810e3e0fe446c8723121a3a9445a89029d4b0314063888b113a01d40de80fa984702949f4911a97134fa4052911b115a18042e0859107f6008c1fc8eb904fd232e9f488ab115a02944658b492235232e9f488ad11560f6405283c323f2232c4798b4986ce3a1a465c3f90e3a23b428a88eb093623a445ac675169122b69f485c1014a22b4a1f90e8915b4fa45c480a487b34fa41ec88ab014a008c9978281115a232c38f88b4915b22b405248cb8d0a10d41fd86b321aa308a1ecc5c107f6008c997828107b21a142ed943f21ae1acc61143d980460a049f485c1014a0fec1fc83d911e6446c1df8eb91d4a19d438e88e911da14549f643d98b824fa4465903d11fa029475283d90e3e0b7446c8da9061a35e2465c0a5118e185c38f85d5119550fe21a85db0c0d506ea0d8da907a2354aa0dc3cd079e352a9f4c8fd0046217c1af8f8c9d4b10d430b85d10c0d2e3643b870510f51a6e0f18b7a8b83029434d85c1171a0d8c1af8ea5116d2e3605290e927d22e2645588ad8e3222da2e0c69b0b82067447e8db717122e34052843507f643546ee83cd0c261abc7619093115a22ac46788e906ca031444148ad86be0d8445488ad018a21fa76ec0c511591a6e76e869aa81b34fc83ac6b31d853b76052819d11fa36dc5c48b8d1bba0f3421a83fb21aa3b7483a88f322361c7435788ed27261be4849851511d24fb624d88eaa457008c7c6469b814a1a6c8749075a8c241d2752c711116917062d1819d11fa36dc0528ea51bba0f342e04ea587f60fdc2da88b3864e3a922e0c3fb07ee23c477188aa833b16dc21a869911fa02943168b650b6e496c2e083fb07ee22cc874911b2456244c7718a7d033a23ba489c91b0b8a244a459c5b7272617041fd83f720ea0c9c1af85b51166246a9c9c3fb07ee520a83ac8fd07d517069c985c120ea168c47e85bf11e63b5c1af83ea8b8316dc34d93e906c6170445553938b6e10d434c85b9033b0f1c47e80a5272606729f4c3670d3506762db83f921d22454316911b0c022d945b3819ca7271a3c05252cd8d0e1abc7c04fc786863f1a516ca2d18fe31c41428c64a57b19b42ce48fd91fa4af421a86988d3710d476e869b0cda181a95ec3f711fa0b449f9925b1fa64af491586b0a57b10d4881522b886a0fec86a86af1d9d23f692d88fca3ef0294761924d0d5e446a736c15d1cd945f6a068df90aa635728b7c01d05d202b2487d16f121a1c444875171913e1c4444e516f8e2e1c7448f48f991f21c5c47d48d391a61c3c46e48fda7d223f288dd11b229b1c3438f892091fb0a7447e511b91ee1c1447950e9a13a23d438888f2a13b1c7c38c891ea11b1c7c4864fd3814a3d0643b871110f139ee73d87110e3222740df88f29cf7227c48f81bf0e3e23d2593d1f92056175c76b48fd886a008c1fc8b26833b4b343578de8814b06747e988fd014a35943e18c0e91fb0fdc6fb88fd033a02946b28a591c0123f61fd8017003a0fdc7a08dbb1cf6384c43588fd10ee172c2df885f151f3b8c43a44ab8046005c00e8021248d117620f845c893f)) (q (ReplayFast.packedGroup 6 0x944060847907d9030605284eb018e0314084870311b606e4060888c8373030c275810911b6031459d8518818f031406181090372233c06080c711062cec47444eb89d6030c3358685018a047c21c8435002e00849bc809706463e04359811b025231fc0958c4681c306e42e084ff11ea030c062811f01c202941288a7e8b83030c062811f01c210e421a866b0d5e4b3436c832326f113fe0528719018a042406184ff1676236c28cc0c7120913fe385851884a310e421a83f904a213fa28cc0c50212223406088da82134404061c1b9014a43a40dc80a5018604241808677259a446a23bc67506ef0fe423b410983720424467837708f223a4254849b110649244754377814a03840dc80c50a320ddc47b870711da13bc6a44519971e189c9f943778d5e1a1c7c086751a91042605283f90e121a7427580c5023e10e421a84f9023e10e401083ed1cbe04647f885190212233406388e082130ddc0844519914a031c45343ed920e031c46e40c3818a06e405288f30ca213ac277890307da029406281b911e6194427789032586030c44543ed818e2362062c67b014a1c7c28c867b018a0fb405285c109e61946391890c8b833f4c28cc67b018a0fb407080a50a3213cca4087230e1a244228cc5190cf6029438c85c08a33146492685190cf603141f680e1014a3f4c27986771d9a194228cc1b9014a146487485190cf603141f680a509e61c8c84646518ca22444384890c8ca31c8438789208a331c5428c83ed018a13cc33d80a516921c8c45745198e2a19ac1f680c509e6146433d80e1014a1fe432886da8ff319ac3428f8129021acc46981e51b060dcc471870f11c91c5628c871511b623ec3fc8a79116d1fe633d834301c207946c987f91b22174c48e82e31d691fe630f80a48e2b19ec385c7190149146633d80c507da0384052870b07f613cc28c933b12161c8448a45198a321c8c485470b8cf602943858719122d1c2e05280e10cf6146484e467b8372038405283fb0cf61c2c2cf81030ce621fa385c1b911de19ec06283ed03720384052870b11ea43a42fa8d930e2a22ac0f2924d119d1c560dc871514f519ee40e81b90ff202948748881220219ea440c023002e3afc933481d818a0fb40dc80e1014a1c2e27988ed0e161c7447b948111e51fe606283ed0372038405287f909e619cc36d88ed0d5e1c2c47b47f98372038405283fb21d219b443f85988e2b177c473467b814a008c00b887f11ce177c10940c5814a038453f84eb018a3f4a337c67b0b3d031627585c1249a170438a88db01c2146448b88b703ca36340628b3b08ea2412062c3f9018a19bc23b40c5911a0314482451987f614622e0c0e107f61fe433685c10b311fe601180172202084c38aca7911f51466336859e89d7038436f449387f616642cf85db25a50fb60dc80e1014a22441f68493113a13ac38d870f113e228433586af0db113ae275888f0926440444e44eb912e124c44e83ed07f2146443e8715113e19ac23e84ea8e2b0fb40708a7f01491466249889d0372224405292a90e32227a249c1b911221c7c05243ed8372224405283ed0e3e22721f6c1b9112202941f68723112d0fb60dc889107da4aa443e84ef112610e421a83f907ee4de41948493093a22521f6c0a5087210d41fc889f09fe1c5444e82518cde11ea0dcc0a5087210d41f68251037e0bb41dc81b90a32156460091f922e114660dc83ed04a206fc07080a50dbe29fc44f41b987da09440dc81bf004210e408c82ed077210d400b8097014a1c5c1f583570a321edc2ac91f88e2f0fb412881bf004210e40dc811905da3fc4011828107da09440df8021087206e408c82ed1fe2008c174827e85db0fb412881bf086a038421c82ed0dbe30045c680a485db0fb412881bf004210e40dc8119086a005c04b80e1014a0bb453f87b7113d0bb60df843508721c5a128c2510ff20bb2128c3ed04a206ec07080a5121e1b7c27a881d121a221c2548900903b1c7443b47f981c252041b18435014a10e457f84f714fe21e2128c0e1087210d41fc82510dbe13e434ec67508f50bb6a30836320ba0faa128c3ed05da029421c84350046005c00e890f0d0a0d8c04b869d25ba3bfca30833f07d6094415f822e8a3310e421a869d0382146438bc4ff22b63d0228cc69d0f6e45c4447851910f91a7621c843509fa1edc44f8717112d0fb61f780e100461fe41f686df288e0ba48b793491f5e198c140843900420ecc3598fdf252e063c08c43eda8c21a741b183ec8d3b0384a30925b139e1fe41f782ed002e00741fb83ed153a0ca4131869d05d201dc30c86af0db619cc2118b428ff302943fc8f4090270ed49c347f987de0d8c34e83ed05d24e1a34ed44707dd193e2fa88be8a33456c275c0c511250fc66a581211a210f6628c83be863b1edc42d42ed80460f6418e92d705da09ea18ec0a501c2091c9a483d907e20aec18e43f1886a005c00e83f7038201dc9b743d981c207d218ec3fb07ee4e4c30b831d07d9091e123861f0c4a37f2123ce110c5637fa0ceca7d116103860ce80e107b208c447e824707dd0c7619385b4848f10d400b801d048e118c73781c12101091e00b801d07ee071e97292f2833b038421a819d0c0e164434e8435033a181c2c8859301c223f405283f9121e091c18e81c71dc20cdc1f5431d81c2) (ReplayFast.packedGroup 6 0x6e42f78879038e01e418fc2ad063901e60dc85ef10f20d440e38435002e007404c827706820c7c08185dd0b3e16dc03c8347076a1c221a0c879048606e218ec5f910c1099e1fd866e837310d40dc86070c1a099c1ac919684cf0d4421a81b90c1a09dc43c84350372181c18f8721063a0d44060873b0c22099a135c27704cf21dc43a85bf068d06e60dc8351044a071c1a0826704d50d066ef831d037221e41a881c7086a005c1ac857304ee026407288bd071622e2133cddf04ce2e8c18e81b910f20d440e3835304ee0d041d6924d0ae71c2c46f43ad86a208940e381b904d221e4060831d075a1cec1e1833f0dda00841fc801d07ee123c075807522761c2c473434781821bec1a34341838e0d44112826703720d4c13485b7174621e4060831d075a005c00e83c12436177c1a04353886a005c04c83448683167c1a043478bf621a218ec351044a071c0dc835f04d60c3c0608435068e181c30685dd076a005c00e80790e1210e401083e928fa09dc08d901106390d1e112835f04d60c3c1da8435002e00741a380970e12047c1f4807901c2177c24f4347855a0d1643080e59bbe2a642dd80e4837321e406086fb07f60fdc0ef81b9063e0804101887710c221941ca818d0b6e16fc54741b984ce21e40608351086a181c5d18345068e0d4c0dc86110e750eb634286870e750d4e0ef80c10df60fec1fc885710d221cc43a834b0cca394440d87e50fd21d2c41c88491f8e197c43288770ce207f4342865910c21a8c8ee434786a2099c11283fb07ee0d4c1a385b486a703040118017003a0084309872d0e5e17221a2c267068a0d1e12f8b32868b099c37f886a868321a406086fb04ee17ea133c0c12692159c1a280fb10f20d44112843508c20eb435583f7068a109c2db85dd0bbe0d041a981df0ae607f42c2866501821bec13388f111e6233c7288a8d068d099e33289f10b72246c46c838b04cd16e633280c10df61a44519883f11ae1fa4728435383be09140fe85f50b090d0621a846107ee0d1421385df10ee0d4411281c7068a09a41a08879086a118406083f7084e177c2ee86070b3e16dc22b86fb0d2220fc41682430c650d161fb83f9269221e4060855b091e0d44112843508c20eb422b86fb038e107c03a834504d60d041b383590e420d4c9ec85ef10ee16e49be86328b7316fc48484a311110d4e1a88225038e10d4230841f068a09ac1b383ad269221e4060855b0c0e16e412183f707f2123c71594091c850d1621a846100ea107c35583f707f24d2443c80c10ab6123c1a88225075a40542b38023003a00847b283450e761a1c1e1835304fe0c0c35b931101d6170c2ca885a86a7077c21c802104ee07f4100835302b6046a2dcc9130b7216fc48a43538e4231040ab887d1136223c44c8a35113a0d4c3cc434583be008c00b831f249e282c10a865b0b2a056c13b887d1136223c44c8a35068a1e662fa82668d574d240608351044a10d423083ad0e5e184a1d6c3fb07ee1e62061c0c3075a176e355884d23150d461a88618863f176c18f435181820d44397872d0c9d0d4643c88690f46218c16e80c10df60fec1fb88770cba0d3430b82270b6a16dc2e8869124be0d423d1c1b90c2d1e662eb85b48f070ca419c8270894b2c9425284a9094e2432252c887094a222a24bc3f907ee039c24b47218cd2197446c471580ba109a384c435002e51f404b46ff87ee1bfa31cc023002e007401086388dff01d4212464f8046005c00e80210b9118e643492470346215a2fdc87710ce0d3434883a306f21f022e4c49f248d161648b88ef122a28cc46a457381821bec43c887510ee21cc43488610cba0d342fd85730d222a342c2431f886a0fec37f866d040218342cc4245848a193c46142458bf217dc48b41c7838e21e41228265063e2cca1a8c5b701821bec43985f50c690c7e2db80c10df60b4421a845708c217742ef85d710e621dc43a85f51d6e18e4431882b05d620ec434834d0cbd091621a83f7048a4dbc979424587ee0fec0e38ee310ea095c12285bf0b7221dc37f8872848b071c1fb83fb1dc621e421a861705ce218430685f91c21090e2fa8872838f0b4442f8879038e087643b909f0b9620dc779821d048a01741218b32843b030437d831f043a172443d42438b9619741a880c10df6115c55041c781821bec16881c70b6e090c599845726921cdc39588690e1221ea121c5b710be005c00e805d00f617642e9887310ea19942fa824303ca21940ef924c84871e8c12141c7802e00741fb81c7249e219442f84350046005c00e83f708c2109c03b83f30cda21cc1098826843b086c10e88630c2221d22cfc3fb0cb6199432e859f122909161a882448e170e2c1bc88cc848b0914765909e8e131a941d488528dff0fec95e44eb806613aa255c331095502e605c8cfa892719b424944a5894a221236cc29f286d1a762e593cc8cf7057459640b9817211921c1c38f0705198e09691de8ca311449a1436986d229ca0dac3610369170639a86628a4319ac3da4519802a4312184c2a1061101c6015878280d701ac03844ff886e2dba275c2910f3112ae194936a87db155c290425182423e9a06ad3b101a906e61fd83f7262d04260b38d0281c312ac0df885a818f0ecca3840c58a2e062a061c7050dfe247a060c0c5023e030c070810909d6))) (q (q (ReplayFast.packedGroup 6 0xe1c5ca87a710c20c0c35982770cb2218c33981e50d39029601180a5043a005c03c87270df6174430c80c310ca21cc430838703cd030e10e827705ce2e546d440a5843a005c03c87270df60914156887b10ca0e8c2ed4023802e01e4393821d0d1219dc1fd83f906021964359826b0d461bec01188371de61b9c43d402380f21a2433b83fb07f20c0432c86cd043a0d3437d86910cc228444364021802e01e43938268803b005c03c87270b6e09a200bc19d10d2030c03c8023002e0074010924703e2029436a80c300f2046c27a886d07f60fe405286d30d9a038443280e506e6219c18186590d161a14103886e81cb01e406186cd0da6039208dc0c300f210e421a885b09f219d413380a50d9a1b540708865071203960e38ddf27e64d243148dd681c301e406186cd0da60fec1fc83010cb20caca1c40d98d5e19ac85540c3818603640118021002e0074923819d10d210d404c807926921c8c0528f2101c22194961918100ee2cca070c19d10d21c8c052807901ca127c33580e081cb01e400b843501320ab41b980e481c30674434807907f60fe49f98da90cb20dcc359886681b306744348079002e10d406182d1141a45fc327924d0dbe520433588650df621ec8d386e10752219c351811a8187067403c83fb07f2036416888690c9e1a143358267014a1c949a4887b27e60ea432c945d0d461acc433811b10ca0d7418b81b905ee030c07088728373096412b92f281870fe403c864f0cd6099c052868507f60b449f9872510f6067443486590d460ea43598867023621941ae831703be008c0108017003a491c061868110aa1f5c42887a510be0bd41a485c71caa0f5c120885d0c72086487f411b8fb249743e840d9833a21a40ce8267014a3c849a4807901b236a4072cdd70c52377c0f1945c81b301e408d80e5033a099c0528f21046a064c0dc824328ba0ab403c88670d660ef48d380d910ba19ac43983a70fa621da156c86704ee0b7443142438606219a0dcc19d04ce0294790807906e606e4121945d06022192121c0790dc21abc133807901ca0ab40ef8373046a064c0118017003a0084923887b0186219492992c323020384428885510ae217c43987a50fae0d2c2e3947e81cb067413380a51e4201e412293f328ba039433b91a704850396122819d04ce0294790807927e636a4a2e82350326046c0118017174e0bb43358493234e085407288ba85db09140ce80a51e4201e49f98da9174e517401180170e824b34339821505da039445f830f074e1f4a072c38701ca17dc46a430f91760ef445142ed91b20e1c460426b87520e8c472426783e221c2122c2e110c1090e6d4886106ea219a11ac15b023506e603c867710c9046e03c81b9023619d433584a4823708d40ce81b90c720734121807908724b34438885b10f6046c0618f3d16a9046e1fd83f90236196211ac23510e1090e9a48b52846b07c4052421d833a21a20f8c19d0e4621a20e3c0230042005c00e924700f210e41fd83f9259a196443d8f3d0186376a0dcc0790046005c00e8021248e492423b886f093221b20cec079037221b433a81c7002e008c00e802106ee13bc923819d03e20c94915419d8046008400b801d033a01e20f8c079037221b433a81c7014a0fac1918363259a21dc383887a838f10d400b81c7012e06e403c83fb07f20b4438b83e727e621b442d86750236496c32c411b8872008435986cd023631020e3c07903720fe4436867509ea11f20dcc07907f6008c00b83f9003a00840dc80a5038e1a1c35783b9043a491c0f8871d0cb219ac43b421d80f2071c758886f077206e4357868707f60fe40f886590cd6081e24d887683e30c8c9f982d107d5071e17681b980f2008c00b801d00421cd43998aca8187030c135419d8e6a1ccc2e440c38a06141424b886e80f3030c03c821c81c3081c13340c394ee030a03cc07910be21e406086fb018601e40dc8357038e10e421a8017003a4c7c16f83b510c249ec8cb8607048621cc13b8ddf0cca219c1c286a910b6038433e920128fa06fc436885d00ee215c27b84d7069e30843638ba9046a374442540c380f2217c1228877061e21e4432819d0b6e030437d831d05be218498f81b904ee219c35481f10c52030c6eb887b0e5e4d2218ec30f00f2217c16f8861263e219443c837f04ee219a187c245043b01e442f821d10f106761228079063a0674011801704260c3c6c8431d818201e400b801d063a01ec1fb842100f20c7c0dc83f726921cbc358431d886a0c7218fc1c71b6e0c7c1228876863f01e42e5885e863b4cfc23092f2848b01e4122831d0cda005c00e807b00ee17641f9431d886a091418e84610bb24cfa18ed2f30bb221aa122c24500f2008c00b8213086a181c0e3830f063a3602187c07903c9091603c8023002e084c21a8607038e06e41b18ed101821cdc1228aaf012e480418781e590be21940f28872861f10d4303830f063b090c43c430f8872149400e8023002e00846d3887b248e09ae284885c848b01e40118017042610d430381c7013209141a24269802e007401083f728de425430941b990be0b8c434407990f206e403c826903720c7443c42698402090a03cc1b90bde21e40608351044a071c21a801700f20c3c13483670b3e1cec308831f04d6026218fc879038e06e42f7831e80f3) (ReplayFast.packedGroup 6 0x1e7c3ed85490042177c64740218972120c28583ff0dca00822efc44b23761fac68b8c3318e218c47ab8c948b7703842dd844b23761fac2ef8d171eba33522efc44b23761fcc3c987eb0a92176c7ae8d1719c116ee070844b23761fac68b85bb1af2455c5f645bb889646ec3f787530b723a2c13e8bca8b3f3234070859f0a9e111c6d98dd91eba33a42dd8cf91db210ec701459f8b3e03822eec30d08ea03c400145db87964c022e8c4471d2917261e58ff28b87496c74983008b7727d4701843b1a4a17f40af89ee8b733f9c5f1459f980e36cc6c68e8b0eae1d3c3d887db254e168c6ec823707960a1417282af0c2d0eae31e83aa8b0b0a1418686c3074115fe04391ac81c303846ac45739d36299a2abc5351df514264a890dd1281141e5c9929e8a0b0b0c7c582f4880f05741578406802f005c80544f9802e5192034c01700d113de00b8f4a89e3005c27844f5802e421a074c01701d113be00b933c89af005ca144495802e125225fc017165d129600b8f8e80d7005c03541fb802e07ea24fc0171a69126600b9204892f005c7be4477802e3e6221dc0171d1d0fee00b8e588603005c21d41f3802e07ca012c017004907c637a86ba822f005c024843b05963c6c08b81f081c303841fd8301092e2f6c81c90a71986350c8f8900508ee18946b2449787f618a46a5422fa04608ba23bc04708961da43ee87ed233a39cc201840108b2141c15785a323d2357a180c30118a90fee18083fb1ac6354c81c8c5508ee352a249c08f08fb43f43ad447796a201bc23b8d5d21ee18bc6b04477a876051c21cc08f200a1fb4225922087f70c0407083fb18aa2f6c6a18d53262a429c9e08b3d198510d6157910f24490fee6b183fb1a9618bc6b08b5100de0fda1fdc3011aba434462a43f99df24eaa1fbc017088610ec1358f8f0c8616a48f5857e87af005c8b243d395ce432a1bac7ed253d0c061ba8035060245fc6b1829b0c423584132935c8603352c18090c706e90ef625f863e875b0dac92243a9a32a4a7a1d1d1bf25290e5e73583938fd64a7a1bbd1051b7509fe35c827e86eb03845ed4371897214bc26e4351802e4c821a3c46d1bd10d0616280af1cfe006c4fe828100a2393482e837105ea1adc0c18e2722610c5e400877300050bfe00b916504d63e3c2d48ff5216a4f8c30940e185fe35641a0831701c10c7e18f87ea862f00b418b8c54863f1f6c18f42ff85fe0d1c6ac8341005a01041fa829b20fa0aec8d981cf002a4c0c6818ff1010e18542d192a728861f72051c04109823d3c2ab80a31c790d1e07083411ab20d1c1a8435d805a01041fa87eb04ce0d5e3f583750fb61a0c9534353802e41747478ff08147057424080a31dca481a1a8c621198635745a78b4b06ea189494a83528657496c79140e181c2358a18fd10b254d038607083411ab20cac6a989e7063e1d6a195c32b18a90d16818925b0b5209aa070c32b06a20d046ac8357068a330c1ae823d01c10d762258b5916ae35bc1ba8459252a151c6b891051ae90d160168c5d18b230b4744834d0c564a543a78c5f18b61bb41a2435785fe3564818835704524aba1a8c2ff06820d446ac4357889640c42d192a70fba1eec80287ef1e7e116462c93ad0a8e4b7c62f43518b6e112c22b835719862d3c5a58d5d06ea4a5422c8d5f22fa0d421abc44b2062168c95387bb0fde3cb422c432b86ae0cac6b182ff055211141a081df0c1a182c36b859d069f15ec83e432b86ae358c00b82ff05523564225916516320d3c1958458869f0aa40378b93069d0d5e6b1835d0682077c17f8d5908960aa4223860d0c1619cc2ce8579206235741ab8cc286eb0214016804108960fd43f687eb0fde39ac3ed87531ce64674953920700c608841d780d704760c843de87851046169c2ba8795244e12f40b4435d9ab20bfc6b1844b00de0aa46ae834f06af2e4c22c92950a8e0d4e6af8351a20a35921a7cb511e46330a1a6c7eb0fde1f6c3a991d686930ee439491f8868f468417f4345808239ac3ed828927124a9a1a0c2ff2072350a18bc92f23e10bfe17f8d4a861f13048ed42ff8c52358c6a5830f1ab2433462a831705fd0cae6af853b1ac90c7e00b87db22ca0c769428d5e862f18c46b282a316310c3e6a582ff0c5e35846a185930c6242d46b242ff85fe352c180c6291ac50bfe6ac82ff06020bf6015854105f90c0662c8d4d005250ec9e942ff9ab2352c17f8d5d08960bb217fcea91a850bf60798a8285db4a1c74542dda3724a52156c147202509ae00b8f8f21ad09a68db8bb884cf0bf417f8744844f089c2e88ebc833f005c787419b8daa110c9cb41978ee64c120cac195033e066c0cb89d281a312f440a40cd88ea1fc2001c0d100060332122c04708a6420c0019140848712049cf4241872e0e4c4be4235802e45941df421d802e34ba10cd23d1d7a2562103d0d1176107c614081e78452185a0e3c123038d079600b843d0875071e85885fc814b0e2c05241b984f627ac88b419d99f2363a08dd0a71b5d039642387dc81c300a4a1140c38542183a060c3291f6d02963348fc724c21b2203cc18724f1008e16e83d2803b089430b40178182005c03c8727003a00862d18612803b005c03c873110ee007401088750d12008c052821d002e01e439386fb07f60fe443d886510be0ea48c58dc9107e)) (q (ReplayFast.packedGroup 6 0xbec23985ef04b2363414d8dd9061a0a4c4b78ef928a111ce06683e18c5236ca17dc0cd1c0e0fdc17d83aba2fe0054154944885f703346d98d25010e02dc17d8d8d0db20e4e3178e0485f736cc0158b851d16073c3a7918f1cd60abc739827d19d103361c980cd01120ff41f080e104563b5417d86211a550bee22591bb0fda1df47ad854907ea12f4976857f09b60bec26e86a70cce46846778b372116412423986390bd20eaa1f0c393019a1ab4695829b04b234243698d1a84b30a9401c81d712aa190432690a50b3209647a983e106291b4e14986c5061a25bc86e897c8727033415484471a2a45fa1bad1051b2903361ba8393019a18846dc40cd9d5203321c9c62f06eb03341ba86ad0726346469441d383a6208c2d340cd819a0dd2366c1551efd033631780cd06eb112c2f68d1085630bb46db40cd8d5a0e4c35682b101120ff4115844706ea3dfc08f8cbd224a033469346ad889617b62a08a09152d15d63148cee86eb0ff422b82ed181609b4212924112c90ac61588375072718a46954375a18e0b5a158c3750c52112c1fa877d0afe412435683931cd61f6c7399225056215d42d388210bd91b26606835d9b264a3483c42d781120ff4115819305da302c6c8835d05ad1b1e2238a0c8d77075ca2446b98546512235bc42512c90f4e02383d28d57112c85e46a987ae36d2176c27d05d9151e151851928910bb62a382ec8d0b05247a142ed88962f2c66a82ed1991151e1518a890d510b5e6d485d10b023a2c11b874f1cd639cc15782d7231e073c3cb435d810a112c1ae929508b2151c2e885810d561a146da46ab9d1608dc142874f0f2e39ac0e7942f1ce51aa62f781e3088e182c306858b0b2216ec604852f09724a543f68bf9028a478a351c62f1af23a245f6469d8c5e3352348c2bb13d246ca344c62f1b711a1e3188e148d0b441468b8d951b761d3c7454681a24a380a33ec6811bbd19c66068d2b20a23832115c377012a08ac648867120720c7a338c21119250ea616f8acc86ef0ea407083770ca32e4c96443a981c20ddc22591bb012a40e404a822b075219443148bb28ca31fbc3a98ffb01c10ea63f78753012a08ac0708651012a08ac64990d901290dde04a8c8d04570ddc1d490390ce1012e00d804b04560832338c6710c523b1466a437781c219c433e9039008e49a4314862506ee372a340c54f0bb519f67628ce88ce30384338867d089646548dd467d8cfa38fc223804724d238ec21d91051a7639040af855325d119f668c8e068ce33b146768d1919dd19467fd8bac897712ec052464f827e44fa1fbc4471c0d0256059809507ed058e2a7816318710fde070854f089611643f58d1718650256070809501660fdc0708c6522ae193c5db43f787ee32cc221830107ae131c6578781189d0fde0378c93033b496c1fb4199898e067a059c09501c20d440cc819d19f24acc3f687eb0ee239ac2fe919d1a4e05740a686e3016603c49de8dda83330d440708671088a112c2a784590fd61fcc3cf87930cfa066432886811e1632f2340c44514b506666758f3b1e8a349c0ae81988cfb153c22584590fd61e7c8ab8445181219445ea8675898e0c02338c3510ce203820b1c48301e2058a338c44b1b1e153c22c87eb0fb61e7c942865117c63cec684466f8cc22f8a334c65f1819199668890511b6918fe675905119790bfe7d182fe8b931724959463d879609422e4d1bf0bf910c62e48dbb079e36a21ffc7510ee2000a04ac0950a0e18fa08ec2930d8a04fc21840b1a33a39cc0ae82af023902561ff809518660ffc04a80b10c7a193e853831f8c5231c2058c0e107fe02540588bad22ae30ba058c0e10c7e152431e83ff012a112c314864f058a0c7c8dd87ed0fd61f6c3cf8665175e02c45de84b9108200f496d40b1858a060c058803d221919967ad8127097a19447f08bbd04e62f0218fc31f2591193e5d9915718c118fe1ff8095191918f61ff8095192517de21d8dda812b18f431f85f701c202547ae8ced0c5236dc6ee864f1c161706312905f1c25025631e80e10c7e17dc2e086290cca19a432782930d8a15243378265012919be3128dbb220a36d2334d4531b511996a298d788b8318a43324095812a0a6c4be89790b820bda332cf5d28a63352330ccc9214e35e231ec63f01c218f46c9465f99de429c6dc463f8bee18fc70245c388ee170a31fce070c52514c6d945fb801a4eda2fbc0e10bee17ec64c8c0d01c218a45f682bb17f218fc1398c090c9f4e2c8bb8cd28c7f1894607463d9bbe04fc18686338a9211d40788e370ef2000a2fdc0e10bee3f9c31985fa8c731b147a4463397964684307c62917d917ee07085f71fce30322fbc0e1159e17dc0709157180d17de6678da3234218a46bf45dfa3422f421ffc3ff0bbe17dc853921718664a3c0708cf9253e4bb4a2a8c8f0fd6311c0ae8e6b1ce60abc875801f289d17de1ff85df0bee03845db915718c917de07085fb0bee36422fdc4470552182c306867300de0cac070858b0b763f9c6048cf9179517de8ab8c0a8bbf0ffc2ef92171919177e1ff80e10bbe31a45dd802d201a1d3c3ed92a70b4640c468b8c368bbf0384702844705521834305867300de162c2dd8d8d180e469470145bb8932170a195c44705520cac788459f8b0217421ffc0e10b3e16ec22591bb0fd6) (q (ReplayFast.packedGroup 6 0x16e43148d928043112c1fe8d8d0a8211643f687eb200a1f6c3cf857d0042363c89280e123a600049a384028afb36342a0800f089616645f143ed8b9206bc22583fd199200c414386291df6177c67786310a8233ac6788ce907da15f22efc44b0aad17260d7800f07fa02546198c9118ca31c42e48c8d0b7218a464945c9801e112c2a084590fd61fbc3cf87531d162edc8928f45191e05748b645b98bde078c0ce4599805215d65168efa86eb364c8668c0c869b08c487741af869a003c2ba81af06ea35e40188a2d28590dd61fe909706ea03842cc92b30fda1fac8028e6b225a17f46c98d09088610ea2ccc44b1b1e00c414393be86eb16642608559106618c43ad912d06e9166684b80470896363c706912d050e1d8c3ad879d1cd618c47428e0f05b642d42c0915d1bb506be2ba8c870c5206bc6bc457fa45203822bbca5901c115d61a6800f07fa025463886291926142627b800f235e18c46238c95098e052c80844f787ae323a203d0970d510dde1eb8d8e869b0d341848db31b1a0d76018828728590d368688308863f3bdc896410d897a043405b836b25fd087e268821e8613003c2838c8c85f7011c73587db1d0a101c8ce42ed801e0c7a059c0072779003e059800f05af131c12cc445060103368338e8a816702cc81c80cd01120ff412c835d0455096617d814920c202ca066c0b308960ff412c82ed054a423c90b8257019a0b5c0a480e123761fac73582d10cbe011c9c78e8485db033416b8259016602241fe82ed0456078c1fe82ed01c2112c8dd87ed0f8e1fac73583770072075c1a6801719c233bc66a8b39026e0f2c223903d1a7e0eec988830886ef112c023909b0d110bb67b892890a0e33ba16bc08907fa0bb416b434d83ae00e402490611faa0444012425981660ff41a6825906ee03847f386c718190dde059908f02920bea12cc34d016602241fe82590c420dda12cc5ef211e052412c434d87fa022427b8377069a02cc754868889ef13dc1a680b3019a3dc40a4913919dd13de05980cd069a052489c804708963dec1578e850ed639ac3dd87eb144e116494a84810a564844706434d87fa0bb40708fe70c1d0bb605980cd02924182059c34d05da02cc8d08ce8869b0bb41a6835d8c5e36ca1a6c0b3001e02241fe822b1ee233a4176c0b308960ff4176834d09ee16dc1ae80e10a9246ec3f687ef0ea63a248d08bcb242e268c677811d823a33821aec34d05da02cc1ae44f7869a0bb4059808907fa0d7411544dd88ea25221aec00f029244d47b88cef001e3dc40a48ce10526051485d434d85da02cc00783fd069a038466490a70b710d367b88cc885db02cc176834d0c4218bc8638db8869b003c22583fd0d3a3dc407091bb0fde1d4c35142ed8166003c04483fd04563dc4176928919de003c04483fd04563dc41a642ed801e02241fe822b1ee202cc1a68cef05da33b21a6ccd50bde15d2059c3fd01660d3407086511c0e111c023800f087649a4701434d81120ff405982d78c4208aa158c14920fd02ce007814920fe02ca10fc36f016102ce10f80b31b66003c0a48d791b521b1418681450a11087e31480b38166087c344800f088e10ec317802b1b6636d41a69294843f02cc344800f2512074e3178bec816702cc007814903a60d7402e9137002a463c1578e730ed61d4c83c8d9105da36320e9cdb9016636cc02e82b0816702cc28383f68167003c7238c0d05ae301a007c2fb088a003c506821e801f003c31080b3043d003e17d8445043e283400740b385f6111404483fd204e0252007c00f1a5613741fe8089016616dc0e9821e89bb087c81482fa843f003c2bf8d1083a70aa483e82290d21003e2cc84f709ba17240ef8041010e0fd405b8ff9005618843a8874f001e1f6c953821f0aee074a2ccc59909ee137481c85c983260ff40448621016516662bf84f70f02166417d8445092e2fd47ae8cda8b33172427bc2fb088a0ff4070814f204a13dc17d83fd01c215fc2cc8db51eaa33522ccc2fb07fa038480f857f236e2fb227bc599016e0ff407084dd0bde15fc17d844b1b5213dc09583d31b69166617d83fd01c2407c2bf8bec89ef053c2228f89014613dc77e44dd85f611142f4919305f613742cc86390c7e17a422585df00823fe43a787db240e18ac2408e15061e19c231fc121016e17f421783d30ed6309c3dd8a270c5612041878c2a8c7317a415492170b3213740f182fb0c72485c17d832b07ae18fc5e54639824202dc21783d30c560f5c58c8c288bd315fc6dc90c709ba15fc6dc857f05f62fb41eb86648b330bec26e8599088a064c1fe8089141a02522ccc57f1b7213740c983fd011202542bf8d191b6d137617d83fd01c2053c22290250afe13746dc457f8c5217a42cc8ea9008215fc1fe80e11ff21d543c7867c8b3315fc2cc45e985f615fc2cc8445053e3aa49ce8c0c8b330ff4044862f016515fe31482fb029e11147af82fb088a296c26e82fb203e1b2467744dd85f6053c239c445226e0a8c00a944885f702241fe82fb045618840668d2507fa0bec0708089045611cc60383f70d9911ce02090511ff2380c3a787db254e18ac2d190431c110bee06682fb08e6137401a8dd90bde0a6c12c8d8d061a0a4c4b7913b1df20c6403b86410036255226ec0cd05f60f84239c035218a381a17dc0cd180e) (ReplayFast.packedGroup 6 0x31da0f0c1e103de4a7c3f587db244a168c7358e73055e115c00785ef0892027c010823b0c3611dc37b8f2f08763f7a0f7c00f191a078494f87eb1cd639cc1578021001e40f464941e1801e3234007845703de17bc225802107fa038417e80410d56112491087eb03c2323c3ed8c510b4610ec99242fd86ae30ca0f7c00f19260d340f782fd191907be010821103dd0d360078c93004243641a64403976e30cc58b80371e390ebe297936486af2c5458b932d176d0d5686c8020869b30ec3178c30868b43645d640d3897a4cca010c0d3001e0084632423388d2123a010c02104663a243a78e6b068a39cc157844b0fb6443c6284345846600842258e890e9e1f6c903848118a2168c3a987ef01a6003c94292210c560d148188c39186e0c3c61f4345804208cc02e83fd08ae16dc214823d04da2592133c475096908ce133823301a6003c7ae8c3284cf425c133430b9dae08743094267804218ac069800f191e441464a423381a607be0078bb683c3003c61941699e9e0c3c0ae848115b64672069c169004216dc1fe80a301a5077622182bb053a440c13d860d163219cc11481dd03dd034e0698d930c4200820b4c0d31af218bc0104107a00a3c1a069c021089608cc74487530fde48840108233047a112c744874f0fb631442df85a50d061d4c3f78459240e18ac020808300620fd41338e6b0eae46c488f82910c5e4f5486084850942034c3498e73075e394c3d587ad0f520c843c387d102d20c6c08381e106a9034e1fe823300421884225911f047a3a243a7862b0ea61fbc22c845700ba16dc21482910fb6481c62885a30616377c81880d319d10c2e2db826d12b229ac33683f309422782119d0d10465079e14182cb03ce3f72159d097220a380a069c2830522034a119c02107fa08cc31582b3023e04d4094814101c20c2c1a28c071c12429c7958ce9212e380a1a2c4c720223782185c2b30282008415fc62f1b510ace010862b0466112c317803107fa022c80287ed056615fc018808b0eb61f6c2258aa90b6e115c1fe8421057e301c23c90a7134245d40238ce8857f16dc22b83fd0842112c15f830b016e0d145fc919f214e011c67043458062022c3af877308962aa41868304861700c45ea8d1b214e0a44a168cbc857f052c4a342b39b6636ec22185010daa3b9c6da42338042188411981411bbd08ce31780310c42022c3ad8d170cd107be15d91b30b763fa2069cb191bc1025604a90ea81470a7480b809584523a82010c00f08960ff401080d3012a064c0f782331b222c8c15980a3195648841ab91ab1875028e159823303de0ff406980950042003c22584c10ab246ac61d883301461fac6378cb48567034c0078233056632ba0bbc8251cfe05dc166816f0036205a119c23303de010468b91d0846700841fe80d3012a003c1198c32856743040f7423385a24fcc58b90da83df034c0078c9101a6003c5db802101a607bc119423b801e30cc84b8c8e8467003c6498221857642fa0f7c02105a20ff4069809527e6003c0f790a715fa436c5df41ef81a600840078c33001e425c647905f0c4a325206bc4790cae2682069c0d301ae43446c640d78042034c06b81ef1b260ddc0698021212e035a0f7d3b903a300bca1640d785a23324337928b277207446c940d381a6035c8688e0481af034c06b90d1006250b41488dd8835f3e8c86d40d781a600c4010844b01ae153c0d7845905221fb480291d31bb1035e1fe80e101ae07448688ce881af035c2cc857481af00c4168844b0cd2035c14a90a71e2e3bea0e8d3b305723bb206bc2d127e62f2c58190da81a7034c1fe857681a7035c0698031004207441488ddc83a350b422b83fd1a0e109474140d781a6008401884571c220a541238e13285a33b46838e7f1906302c01e834c81a7035c01082bf05a2074406982910886425c24b8dda83a300c4225942d05060a445fc82650b920bc46f082af23da31ba06bc021057e0b4406b83450806034e023803101060fd4046873d21de1d6c11d82331cd61f6c1338e73233a48941d780d30d06408206bc4030042011c018808305a2115c1fa808d0ec61d6c3ce8e6b0fb6099c739919d244a289c15783af0d06088406b937115f60acc3d5882106421ba42d3830b03a207ba1a2c031181a0a54a1642bf80420b449f982bf068a15f22e4c3e70daa15949e891c30b361d0a2bec03119c20a442ef83d719d50afe01082bf0afa166694590c1052a46ac706457da14e0b449f991ab1cfe436c01e86ab16090afe01082bf08064a2a2baccef052a4a2a15fc031057e2f4414a86250bbe2f4c82f8bce857f099416893f30062197c14a86252056177c6788ceb07ce4dc418793191e9e0afc34b92d088070a541488dde87db13042ac88330fd644146378dba87a702dc1e9437590223cca0d7c44b277d05e6365873a8043003c22583fd0b9200840d78d791b6e00c41ba8db30b7236e464381790bbe3bec6da854f224a03821bacd79006215042ba41798062112c1fe82952516177c77d862517ea153c6dd817901c106be01081af19a900862e4844b07fa0fb40108031219a0a1c20183750bbe18a477d854f01c2449470585b91c190dd660585b90c520dd2201c5c900420a1c866803107da112c20185df1df615043408f2c8807112ca158c06804317241f68d910042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496c18084c9095d0c660bd84471a32011c007843b0926079c0a482a30ba216446eb8319028a288a283ce73055e463c25ac015226d121686382ec8197003c6fc800f090a12d4283850904fa33646668bcd01963302284c507096a12140078c7518ce2ee462480cb846e02dc0654507801e13be7ae8ce689db11dc18084c9094112d625a82ec89772f348db8cf6896b111c0bd800f0602496c26784d1095f2dec250cee10ba1124e0078be7236e3672242c17b001e3464645447da69a432a236c0312281112e05b90491e8e1d221d5d275108505ee0bd83fd01450d76223913502920eaa0f3cc051ab647cc6fd417b82f6074e0078db082f7003c6fc800f1bfa05ec00781e705da074c1ae8d8a83a7003c0e941e782f6011c00784471d52362c3168e01220a37ec9218cf91086348c6ad87e31c8e1d6474c8c0483a7375c1458147092505ee0078dfd001e339c2f781d307fa05ec0f3800f089505ee1fe85ef03a6003c86c81e71bf2003c6c58239225a1d8c3b087b10f1e11b46ad854502f6375a236d0331e8a348c0ae8fa888973fdc6024449a15210e632984d30c8a1672203c3bf1a7d0fb639391f886131b9487d42b382b624f432a894083a70c2467781d307da111c90b830907fa4dbc159440382c63faa0e9c30919da0c2466a83ed05460c241f682b32536100c0e9830907da0acc1369433088e1834339859d0af20ff43588cc90472298c2df84070e4a2992203c62d061233c2201c2ab1d590fb6619830986120fb4649844114b50fb60078dfe87c344bc845434d97c236a2135c26b069a3062184c27d06110d5e50f85c514410d564b485c512d50d361358bf104722f9a1a2c4990db90c3e23680be86130bb421f830107fa3d744fc42fd88f2195c4a442ed801e322a135d2411b8e08f46be423ba48231ea115c323065e09c49c041d38506074c11d822b19de0a0c1fe826b088e182c30686730b3a15e415986b12532185c39384ee8567003c673426b8506003c61a843f28664464306422b801e08ac6498e7f0022398c6ff423b8476003c6198cdf19cd08ee007822b0476337c6ff423b858a2ca459592f684570b4400793a127e60cac64541efa36e31e20e9c1d303de3354664828519c107be141823b03de08ac649423b801e322c13e8dfe8457110480041ef850610fca19860d0ce616742bd8fdc83a70a0c0078f4d19ce3ab4619416386663af476b406f852e2112010c297051e36a2007c06f0042058c007862903a63cfc14b90391b51074e0378e8d02c5003e0378163005224bc0f7816300de41140f18d1f02c601bc79f822b0042003c31791fd051637745b590f682c7008481c816303a6183c60641d382c608ac010844316062c0487b8301181613142618de9219e074a115c021207208ec1158db30c620acc704422b80de08ac0b18c070476058c010826b20722fb2135c06f02c6050c1358629181909ae0b1806f004240f41578e730ed24014047828b17f108ae0a1822a847707bc010823b19d20f8486c8e06847701bc0a1822b02c601bc5f68c0717f20a2c21c422ba2b201ba0b1c1ef02c5074677b808a82c707440378d1f0c52058a0e8c1d100de00bc59e808a83a300840b1806f08960ff43148b6519aa2d9c996857e82c707bc0b1416982864da20b1c1d102c608ac6778db9212e38340b4868684572e4401081e300de003c22583fd265a03846dc8ddf23fa295a0e8c1631c0e36e4010844b07fa074467790971c1a441434341d1972236e40f1932d009203848dd85490fe61e4c11d416380420844115802102c636dc86c8ced00de377414581d100dd058e0b181e3004201bc1fe862f04d6101c66a426b96ce110c996830107ae038426284c3098e36d46f48d110a7a49fc85a812302c21fcc218931c82c708ac0b1826b1c0a01bc010847d241109ae31785071b65097e59e9208845736e40f0c62f1c21058e0b18e1100424364676417b9dd60f2c0ae8f5105c9058e34483550d3901be010903905da01bc0078c9280df058c22181e10042003c0bd8a6f0c0e110c53790cf032642d41f7843100de0c041eb84f1098e13b4115825f0a7a28e212fc25f0326049456c8b1321ed097e2218301098e313c58690f684572c8487b8cae82f7058c22181e1032601bc010817b219e1a542cb858f0d9e3ffa0bdc00f03c2058c1eb84430c5e31e41808781098e310a0b1c309001e05ec61b822b187a078422591bb0fe61e4c3f787bf0fda3d6c2a7800f027203c423a929d1f924634257816302ba12dc61f848122f508ae0f083fd032608ac007817b186e17bc22591bb0fe61e4c3f787bf0fda3d6c2a7802103be04e407884750c663f240d68fdb274e12ea11dcf1b1f36377a0bdc00f03c20ff40c9822b06aa1884649417582f60f9c790830f1e9e4c640ba869726fe4b442d791e881ab496c06a41e183c207be81c802083c3003c11d81ef03c20ff4070844b212e0fb463c423b8c5207bc0f0800f0476425c65881690c6232da11dc1ef03c20ff4070800f0a1107be0078c710c5207840078c9303de010412f823b07ae1aac3178cae84bf003c638423b8886078c0108ef10b26181c36786d71ffd07be01081ef001e078c0f08c9304763bc42c9825f239a09aa11dc00f00420ff407081e308ae108420141ef801e00841a28c9283c3003c0f781e10c52) (ReplayFast.packedGroup 6 0x153c97a41919b7e4bb46894171a53e18bc6df4057a2c24ac200fd0c70442007c0e8914302e2067c02b41718442064400fc1d119ce0744110914303b6007c02bcdfd1b6218b4700401f85a24fcc92d82bb053a46cc82e8ea10a1243ac17883af1fe216cc0b8801f049e39a402b41db8442450c0e88dd7063e322c92d8d8b1bfa36c46fc8b7b145a44b411c81470ec61d6c3b087b11d36076c691883d1bf6157c13986ed055e184ca3782e50b620f1c1648fd123fe39a435e86d10b763fbc30289de83b73cac24941d183a208848a181db0ae5074611081d103b64afc8a1857c833f016c0cf457d8a7e0f5c2be8d911b6e34a45408e0b156e44b22beca2d0afa4ed49e3808c8afb18bc6da419187ae4afc8a18509216a159436a83e703221d0c19485778cda1a7a0c8d0b50aca1b541f383db0e86064433683f320b50e4e317820483a315dc110914303a228b41c98573968e33521c9d1430ae60e4c6d945739dee02340478031028e360a0e8d143063e07446748cc919c233c40a3857313cd074601781d11c0a05a46ee8e13011615ce23a85730ec107460e8862b1c1107460a181d08aef076c11091430a7d15d66388c910c5a325229fcc710c5e32420edc221038a496c2f781e305760a7480b91b320ba0bc41d7831f003e076c1df824f1cd205c402b4509853a46cc1df905c863f0f9c15d829d05e508860418ded0a120c7c04182210a7d151e1fe8d7b0516361229fcc8919ca36246d7912d0eb60f5c6f88b770bde078c3188df728da047c0a5883d1a4114260418ded01060884283cdf30c5e36ba18fc0831bda020c1108c8919ca36246f7831f1b5d088611080a287fb0a441438da887c70a44a1543dd889a113c67a404b84ae00dc025937287b70b0c37783dd27190ebe16183db05e50d763f68f5b075d0bb61868aac855713fc1804263a152058c37c86b08177408c05d8024845f05141d54197861a279c27581970ebd074e099880681f3111c15180f90292026a07cc4470a8d02061328e7d010240ac9c180f701f239a49bf822e82f705141e686c31ee61f342c24083810640e404182d127e60ff40e981dd02f5074e0e9844701060aa4306860b0ce60b449f9858b0b76485c007826303a60d7404141d3810640e40e942639ab6362c60291a51bf5074e17682ab001e141c0bd81d301060b449f98ce704c6060c14e8f9c84c70aec14e90eb1a6e46cc00d81db1e663c6c1df900904c60f8a283c2ab001e375c28381471bf1141e0078d8b001e375c59e93c0897714fc97d42ab8332074e0e2808281631d6c05841c5853a04868d98ff120b902c604880311b15020e04180b11a3205ec01c82ab2606111c35d40cb83ae0a849cc8608816315d40e2800f0196110c0588675189102c600781c5019602c462b8ca3163631d40418161230a048473387890aee074a058c1c5001e02c465142698dd61ce2058c1c5001e09a40e2800f01062c6c58e932d0a1230d2041c0b10105093692d844727ea0a8c08bc4771dc2182a058c0b1038a003c08b8c7504fa336208bc443038a02c408b824d092e003c13e84ba849b110c0078c3518ce2ee458d802d033a125c6528ca31f9e11443a787db268e314208bc0b1038a431c00783fd186a2c6c0ce8443022d087e75e861c8163110c0e2800f016231d424b8dc5043e15f48db8bf0843f003c05881c518ea02f622185468163114c22181c5001e093421d80b1017a305c6ce8ca3005a08dc0a6869302ba311437140bd801e02f40a682a31e261b8c0ae934d233902f66338bb9005a08dc942909120ed02c6221843b001e15fc058857d001e33e462b40b18886391c007814b098e404465380b10c5a3292058c00f0886391c58e814b098e40444a188430fc61dbc8ce8e73043e02c40ae82af046a407430a80bd0b52196477086d70c0d093622181c5001e16642d284970a0e093460b8d33085e35a2126c00f1bae110c24b809f031204248ce82a30eda2c644a9878f0499141e22181c50b32169424b800f029e169c60b8d9d005a08dc83b874f1cd6141a2d3c1c5088616940a7804708a644dc00a918f055e4d3474245a5801e312423e8497194516660e290c7001e312423e83d7194515fe651857d806a4faa159c2a3084a2982126c2851a1a35146d081250499074e1268ca68213059408441c58566003c67381d30aea003c0e2828b1bad07160078dd70afa07142418dfa8afb1d6c017919888fb011c23e457b8b0242d2159cf5d056515de2218301098a42d42c785971ffd15d61eb80828567003c1598db0874304c47f742b3801e0acc60243198f920e82159c04121e6003c18c82b3001e0c640418be708862f3424b8c170a1340f442182af21f112be743832523f112163c18f048633020c221800f236e125c6fd42b3a1b22f9a086c5d30fed020e0078df9001e36c40078319019648243ad8e6b1ce6050c15787630f9600bc023808901060fd481e8d8b050e04346918dd70566124c00784cd1e5602c4700836b1f890ace6eb815b061a24fc16d82b286330c6424280ca892748bc6fd4485a4121d7c3a9800f1aee301218cc0cb24121d6c733800f19ce0c647cf8d228633003c8198d5b009248243ad879f230637ec22884b90a664b6a065c00f1bf2032c007848505da36c40078319092637ec9218d228927111c0bd800f08ee)) (q (ReplayFast.packedGroup 6 0xb74058431f9fda459a177cc3323ca311a172c127207614fa16ec503003d08d609384f70161049e05885b9024d0776079873c824f049c05880830a0e06462f781e303b9049e05885ef03c6081c11a82dd05e20b94093828303210b9695f82ef089a00b479f82e51df61d6c85a853b1cd633fc4fd8d4085bb02c42f781e305ba0bc62d686131dae496c22183011736127a16ec0b1040e0bc41eb82dd024d0bc61eb8e0a824f08f4093857b07250bbe1438db685cb160409382371b6d0b761438db4846b02c42218a5a840f0f5c00f41279cc243ba058c0150162049c1038be8824f02c46c680b118ca049c05880831b11049e0588235140a049c14ecd9104df18bc6bc4235816240ec01485411992113c94f8efb0fd61fbc1418e6b0ea626648d19076824f39e41578cc9072e2662058c015046a301c11a80b10062049c14e85b7047a18bc16e803f20ee43bc3a782831cd6266415786170b6636cc00a826e85bb0a7431782351b6608d416e8126853b0b940588235024e0a7429a82ee853b0b940588235024e33a414e8b41089a00c46e682870aad0b960588235024e0b9401f82f1047a3a64877862b0e9e0a447358999055e380c1398de085e3380c01f90f31b660bbc17885ad0c261bb478a42f18a9a417c72042ef889e00c45008efb0fd60a447358999055e39e46f342e5824e08d45028ce885bb40ec674429d99d24b3c7024235a1a202c2098c131097a3ce2058cc8d0162281409340b1824e08d4619844f007e02c4647829d192239e415787ae853b00fc74c862b0e9e3254735940f04e502c601f844f0162324473c82af07463a1211ac015176d04ce099883c833f113c91091b920f1066e16e9078824f020c6f7808321a23222058c2dd1d310286a1a80aa802b3d748638014803f066c2844015814200541eb80b0802b007c00a80a1257e067c6918123191502c60cf8d8b033e339c00a80a1257e067c6eb8d23191637ec148883d0161028600f819f002a450c14e8447242e45546d88dfd1b16339c6fc84b704720b946918dd7024e450c6fe83cb046a37ec2a2862d01423e147004235824e057c22a8533046a4c32172d2171b62111c21d8dd71bf604fc14283cb02ca115429981ab0f221e243d8879f289a0b9214ec19f1b16067c6fc801f1916375c186847501e22a7a0cbc03108ea065a02bc7611d361e3c3ad879f027a059422a805725c5007e0cf801f1ab508d63c587890efa39ac918422182be0594687419fa18e067c1eb82350442007c6618cc919d63384018844d0a7a028a11acc330443067c1eb8015033e08d411092bf053a113c6c78d0902ca49fc091920c853b4afc95a803113ce4f840454235833e0f5c00a819f04424afca3992bf188e323c63f815f0a7a20f43c49307097631c40cd8c948443067c1eb8221002a067c95f801f1a06450c11a829d1ae108d600f8015033e4afc11082351a06351c14ec1091dd108d61108015033e4afc00f8d03025218bc018808b0eb620f46a7862b033635ca110c01f18a9067e0cf8015228633b400a8221033e450c2b9862b20be33c2110c19f003e30cc6618cc919d233ac018844d2369067e11a844f044237646468d8d0522067a110c015044208d48a1829d05de113c17842ef889e0bbc8da82af006209cc3158d9485e34f6c6c842ef889e4a7c8da87eb0002504214ec015046a08842a4844f228631fc94f813f0fd61fcc41a8e6b0f26311c266829d05de123424382f128062692178c43b05e234743768ea10ae90bc60ae851f26464992177ce3d0a462e9464a429d846a4a7c3f58e6b0fda1dc400f9421055e413c1444221853a08d42279123191a37641108d8c853b0bbc11a844f053a04f46c7929f02ca4832177c235089e4f6c14ec235089e4a7c3f687eb0fe63d6c3cf879318fe323c09f816500ae428211ac44f003e357400f8d4318aa00c41f18d52844300c4051c2911df5005600a807d810637b200ac08319ca007c00a84470bde078c05180830546174430685910b16170c6c486bd006a038490b80831b5e44dc08f82a31be2153c0b28dd5050a0f2c7d0878b0f121f1c735839d075a499200ac08319ca020c00f80a31b12076c00a803101c2020c1fe8dd5011a1d84802878f0fda01f41eb927d1bdd01f609d854f1b5e37c40b28fa0802b0a7415d80e101060054a10854f0441005614e91b304ca0aec17783b321d6005400d8443222645ac11a8a9d0c2a173c03e42218b2a056c51582911ba9076e0418c8882e3154c29e8e288147007c04181711b2e020c70d80a3088e485c15180831b7a359c6eb82850796076c1eb8b191c3215bc1f78fb483b7020c6b38dbd1bae0f2c5cc8b9719e6385c2a2862d1c3a0aac70c856b03b5028e0418d671c3633cc64b8031014636f411c82871bae020c1e5813b01221d8c3b087b10f1e18b41728e1d055e09cc70c81651f9505c6051808302e236440e8c62f1af505c60418ce50146007c070808302e2370c0e88c9b088e0a8c07080830a9e370c5ce85ef03c6379414283cb0c62183471686d5055615ac71281db952205946258a4883a3153c2278031050e3bea0b8c01f01c2028c04181d1006a44dc317811f054605c40c8cb19072505c6223819102e210ec3f98dc10f262a2a0e8c01f01c2028c04181d10a8e31cc1428c8083a318bc2278c73033f) (ReplayFast.packedGroup 6 0xcec03b418d85ba007c00a818d06ae0e0c1bd815904de0de20edc28703b509be398847904dd0e0e39483e528de09c21bdc01f06ae51643c1818d05ba496c0e687270e6251bc1ea8479085628940b4837795e2269a1abc2dd003e0d5c1bb815886f308ec0e543778da2496c00a81d9069e437c8aa860508f210ac4d08965075225d21abc18d05ba00541ab81cd06e33b4c1aec2a1041d0d5e16e873106aa09340b4418d8df6007c00a81df0b2a056c1a7894d12460d5ca2c801d06ce0d641af894f128225142e2818d070e0d721abc94d127a171c1ab82df06bb0a8449f435797ee03bc6a843558856251a0b4c16919090d4e39f87430dde3e921a7c5ef0d3505a60b4814519550cee12d832ba872081217fc0c71a7d0bbe01b90f485cb005401b820485bb005415fc2a10c110ace2958dd71bb6113422c87ed200a023c63f42ab878a087214ec9ab0dfa26ba144c68b25cd05e60bc90b70e750a1e143837b146d0a1e4c18387131509ee4cd8705133d09be215839a84270c9c0ea801d042509361aa85cb0b8e270a11dc10f1a7d08e69fe898f06f20e2c4c142078e861bac85b420583ae0a8410a401d8f06007413841d1878a0f0430c401d9cba00720e2c2a10029066e86f811882e31bb42af874082670d5c2e585c7148d049e4e58a170952287206ec141028a32b2046c08d01ba0e0c555837b1571045e6058a6f208a33b4a09875a813b338450087ed0fd640147358289000200fc0458bb4811b0f1c55280dc803f40e400ac083003e00546f6401f803e023422391550546146413f408d803e111c0469154813700fc22a90770ece3a12046c01f088e0a8c28c8e710135005600a8083022e362200ac015022e020c601808d003e02f40418117011a007c099814d013a00b41eb85ef03c60bfc1ee8df11b5e08dc672897b0d260a8c070815d1e26407204ec5ef03c60bfc1eb91cf013a0aa40708b1902e20b940938109237906468288d208267045c041801f011a04cc00a8be51b2207442f781e3239e0cac04e80e1199610bc6854133822e007c046801501060644136813317f6304c5f7828504720aca099c0150106007c0468117032209b41eb802d0476066c099823d0c5e0f746e08d1323ca335a0cdc083022e007c04683d7047600b400a8191098e05340cd823d0c5e370466b897b01c24044102419b84da04ce6f28dc3050a08dc1594127a0a232fa08bc01f011a111c8aa9189098a111c155408d811a17bc0f1801f002a020c0938d9917ca36140cd827d199604cc6cd82a3022d04ce01f844f252a1fac73581331d0a4a4c68582af01c20a8c13d81490969066e041808d024e007c6c881d11b3217bc0f184470552066c3068d9b0d7a12e429792950fda3d6c8ec9134824f007c223812708760b740468d91003e049c2f781e3033609ba093c01f0bde078c09382ef05b9049e00f808d053a111c8aa84b70bde078c19582a9226a182c306811f08921af40a48d8d1a863efc6644117888e0c04264925b022d02360468207003e049c22383010992093400f85ef03c6049c0cd808d002a020c0e282bf1bc9066e223830108ee0aa492d8286824f08ec0468083024e066c6f742f186ba4a520cdc08319ca37c40cd8dae838b09b42128daf046e0a14a184127810602346f7812703890b9667a91c11a61049e00f84470552183435e8083011a08ec6ea8127130a0382093c3dd027e15246f88a092521023600a808d003e111c172843b05ba09b40938bf908560a8c5f68c0b050a08e453042e5803e0bc417282dd888e45542d682dd0c26006c7f8920e85cb0b94178c01f0bde078c1778127011a00545fc8015085609b400f82f102922fb414282a314c228a40a28bf285e315ac78f89a485df111c8aa84cf09a2496c2504127803e111c09382ef08ee0aae1518b72850f0aac14342ef824e007c223915505de0b7400d86b885df049c172c01f088e455422485d085bb16b430984170d6a512a143c60b1d9e4bc211dc27d003d049e00f84470476049c08f826b0c02026a135c4471d2108ee2e8801e824f496c00f844722aa133c26884cd0bde078c00a823b0c164bc477086730d7a437c6d6812684770a8c00f408d811a007a093d25b0bde078c26790df1dc215e430b82af024e113c01f8e850ed21dac7ad87531d32382c1b88e04824f33a4675833b06e102362f781e324b6111c154915525e2126430586730dba0aac046934b0871023622382a90c1617bc0f1925b22aa4bc4339834f21bd01f61e291f8803f01f400f8d8a80fb007c03e801f1916049c00f8015269602341438db0811b30146d88237006202346024235a1be45520edc96f12e20dcc4b9408da1ca0232093c127003e0054135826d08562592093c01f1916007c00a8c05003e049c1488dd6824f007c6fe903b006202343af8753047a00c483b8ce681631d7c3a99076803f020c0938d89024e319405885ef03c60bc4093801517c6049c058829d03b60a0c22191b306a6007a0edcf3f0eb639ac81d92bf199234244fd8376824f0054041812703b6300a103c083002a300a0edc127002a2edc05885ef03c60bc40588127002a081c11a83d703b508d6226803107fa155a103c2070161076e5fa862f1849049e09381db016217bc0f182f1046a113405892bf024e00b400a82e505ba08ec17742dd846a))) (q (q (ReplayFast.packedGroup 6 0x4c0418edf2072038a046c013002a020c81c808c81d30ccc1dc83b5043d007600a82a10039023621280a512c901ee4d3899112ca171c1718dc2803b0054046860924b6004c0b186b10dd637a400e80bb084201ea05dc03704b607dc05d931081bf058c03dc03700f62a4c811401d8106004c00f808d0c1237cc21286b101be1cb400e92ea81bf004c212801f010626444ba82e11b5d02fe21292eb1be5023606f808d003e00542038015006e02fc17f8204817f020c0098015006e37dc15b80bf0029037e00a84070106004c7518df7084203a2046c013084a02341df81f2811b0234009801f010603a406f40a5980637cc11f8dae811b004c2148ebf0026007c041808d077e3b4411c8dd4811b00540468013003e077c2f780a506c64a8432d86431d4e22cc99485b5134e1adc4c0821b0b7a26a2052c0151d7e077c2f789ad130e26bc4c886a50e060292074c29d135902360098083003e109404680e3935a26ac38880df9c3a38b43178dba811b004c760808d0c060c2a046c0150b2e004c04186b1077e02346ea404b802a0a9c009804a811b3afc950808c8027005400980df06fa16b430986af1dae496c2c981d901c612ac37682170bc6440433587a128821962071c5ad1dae184c92d85931cf207648fc83ed261e1ca499c820704ba085c245947881bf004c00a80dd85422faa06dc5351b69030e26284c31bd2030a009c01501b60a848b5801281b7005415080150b2e004c0ec80db066e0cb418f40db802a165c00992bf03b2036ca4691670025036e3248fdf1a7d02fe75f8204813b02746758d5f02be349a04ec1091986058465e40779c0a48bc705407580ea1c6438f89c480eb266c388899c80d7132426540699cba089430e405992c20b7c4b6401380263aa400a401380b200542cb8013006e01d40278289003e01a43d9881301ba4cac1f5807701ee0704035820127ca4c42035c0370b2e01d4027807b009e0a2403581171c9501de00a804f006e0a2403b820103ee4f94988801702b21edc23c80e9129501a602c80150b2e004c01b807500d2036a03ac3f3009e166c03b4069813a03dc00a8037009e037c0fb8075082601a423580eb017d037e00a8597009e4cac18a803701bd027600a804f265600dc144859703b201dc125820103ee4f940718159013a005c86f83fb0bfe0cfc116811103e1038e01b81c303a213d498840db802a004c01b8059003e16540ad80e301b6096c0fb84d681b711e4a0f80da81c7056c2ca804f002a00dc03b847907f603ac071894a81d7013c14480ea822f07e4301860104d2013c144803720e200941a3915481d729a411640df85423dda06ec03707d23dd496c409d809e0a2483882348027005402c8597003e076492d80dd038a0274409947d069e056c0ac87b3003a06c40df90df00264d4c27c903d06de3ddc1638de90022037c0758f252542045c2438522822f056c0df9131036e25f44bc8713031903ae24580ea81bf375c6d4862f1bb9027606e801502b2037c00a8059013a07ec2cb820314ee076492d834f01ba056486f811f03e640f41b782af1bd211bc02a840b081e256408b8dfc813b027402c801503b2496c1a7859701ba056486f84f9038a0a1c0dbc42b130e0e544d6409d802a076402c859724b6007c1a780dd02b2437c27c815b036e3f446ed81cd1b52375c0ad811f0a56378c159809d08560b544c841cd9bae10ac29a89a481bb496c00a8059069e0b3c00a81c500b2165c06e87b3003e0d3c00e81cd047609044c4839912dd08ee4a0893f072a25420e6cdd71b520b940e6401380264c220e6c93f05be24f206ec015069e496c02c82cf00b208ec2d58015040629dc00f81c503e60cec137859502d207340e180dd05ba40f206ec0dd07b209ea16ec2dd0e750cee00a8da9036e507c39d903d02d20b76308842b12b108ee00f8015069e071492d8059059e08ec6eb8da905ba0b96317816885bb50f449f401da8b20d7c00e42cf8bfe4f0a11dc38d050e25141c3894081bf044469f405980b2013c00a80df047650e415f423b806e096c1ad807681bf0b9402cc0df003e00541a79459003a0d6416e805914f63a9c19d815b02b208ec23f82a1207a0b3c1a9835504f709ec38f870d138d0d5600f80df28b20b7400a834f003a0cec0ad805902b20a8469f836f2126064c08f836514f624a4a448d6b17822eac656435387da18449cd433b81be007c1a79459003a0d641b282dd00b207cc3599093144a05a41c9832b9942375a143c97326aa25f2137c94512a20e3c49f41f39a7e00520dbcdd71b5218c46f0418d92f2257c6dd8e13047e3074700411981ba378206fc2dd00b20054150940d041d016600a925b031a016401b804f02320d9412580750826037c62981b720e23c920dbc059031a005401b811906ca01d4027841318a60cac3048fd10f7207ca08cc01505de016206dcacd129101660c6801f00b23abc1b29459065e007202cc01500b20dc416e4059802a063492d81d900b205641a782bf0da24b0c86f820f0c0a455202cc015031a01643688f0106b901662f7801503be007c37d818d04de496c9318fd10d36016408c842b00321ee420940598e86036c1a9836900b104660db81190f6e0d52137c59502b625347de8485127a507c2e3863510561f3c2c3418d802a0b740c68037009e) (ReplayFast.packedGroup 6 0x339c0e2845513f61594691814b2059039631484ef019e03940ec8d5b02ca37b48ce876d0f1e375c6ad85390bb503960678019203e322c14781d12286407c6458ded008e039442041db978a05845e141d58b5a0c2a00cc0cf0032381c6ff844d03aa30340ed8cef03ce358c91080f50fde1fcc3a9879300ce0b8c09c900e83cf37fc606844d24421fb480281e71ee217b469541e79926078e8fe8f3e83b737fc70381d5151230320eacdff039b003c6fa862f228638420cdd22f1c0d00663148018831b207c2d58f528033073400c8ec50032075460281cd019e362c0e880cd1ab646945a08dec819b3dc413c401983aa30146fc8ce7007e079c06781cd03aa03346738c051bf200fc25c818d03b614b42c6829f19ce11545bd8b7f1ef616b415782c90c263a14372876d1016143c285815d1b561204691841728f2052400c83110335076e673803f08aa37b47bd82af25463a120c6c0cd19ce30146fe823f1ef60abc0c640cd83a2339c6028d8b046e00b40668e79055e026a066cc051b16339c01f80cd1bd9075606781d503b3450c0e841d59bda3d746738dd7045e37e20e6c629039907463118dfc839b033c645922f1bf107166028ce72526356a0e0d3c71e7d06f607980f117bd06de8b48c1e836303bc128418f847e4394575418d8056026a0bfc3e1282d051e0a38e350559041e08387dc82f3505c8b1907282ef4a0c79a416d826e449a08bc18f24f1044670585831b1d03ae2fd93bc819f36d470686291bf502ce05981ea8197010495640c7819e458c26f405b80b60c02061cfad1e69020e186831880f71dec8c2406b801e36ba034cea3056d007e0148c04803b2584a228068802f110c061401585421832009c017002a020c009801f003a17bc0358ef10b2601ec0eb8d3f01960a8481e8f8b0d66496c6e980c70e521b4439986130cb203ac12e8e5d0bae0fa40b68eff0f6606ec10a923b08ce0e6a075c2a10f66083a063c0c725ae083a074c54504cd03767d1834081ab40ec0bb40bfa8ae005a025c32f009502ee22283f6814b0b643a6408d806e0952025c3390579007600a80170422005c00e925b002a3bc42c985ef0106004c035808d04e61bb4211804b0bce1cec0bc825d0992075c1509399041205fc2448528811b005c00a80830026164c0468df7014a012c05d903c814b184c2ea827a811b005400b8593011a012c99c903c811b020c009804b0221007600a80170b26007422190c8803b01ec00e804b011a17bc041801300d6005c00a825d207a164c150925b0412075c9cc80a50177184421185e0814b005c00a85931ba6184c3a085d70ad611e477f81bd073502360258015002e164c00984230bcd00760418013002a012c00e407b802a037400b404b802a0a84025406985b625fa025c015002e164c5f5860b0886036430985d516b6083a00ecdf7080e09ea00bc0830026012c2f7806b003a1b5400b85210e6a10840348377134a386c2a08e1e80d3020c0098421009617bc035801d002e148436580150c02009c074808d014a17bc0358b770175005e00a85ef0106004c035801d017e01a401b81d7054240f49cc82c9002e496c98840698bde020c009806b003a012c00f80bf00d201ec21283771be501a6a2c87830e4a0d9c0348f02817f00540c6807b802601ec11380150406012c2f7808300d6007430086cb16ee37542cd808d01761bbc30a83bb03b501ee00984210106004c2f7806b003a00546f980270c0201ec04180130bde01ac00e8015004e180453b8f768097012c1eb804b0886005407590c8814b37cc03dc219064e045a025c07b0bde020c009806b003a0054052804b036206dc05f82ee809701ec0098015054e204c92d81b1006e095c06a804b1d3e185c114820c836302942f78083002601ac00e807b0a4200542128df306ee02fe2c785970bfe170a052c5ef0106004c035801d002a01ec05f80a5006e03ac0d841b786be204c1f540a5814a3a9c35b408d884a37cc046822725d502fe03d8015054e02fc12b80d5036e083c4098e9e836f005412b8037054e01ec2f78083002601ac00e80e923f23a7c10682290c2a2ddc02540bf802a0a9c03d85ef0106004c035801d084a37cc05f81b710260bac9ad40bf80f617bc041801300d6007407491f9017e089c1758614817f004c2f7808300d6007403d8521017d045e0ea911481c7190c32686dc80f7004c2108117002a004c03d85ef010601ac00e80e31d7e3aec8f3407b8382045c2f78083002601ac03d801c81c7038c4c8407b884a264403d8ebb01c726ac1bb80e28383045c0418013002a0a9c0e0825724da083c1148ebf14da37ca0e0c013002a045c1538425010637cc0db85ef00d6007475d8376836f083c75f923c836334fc83a8204831b0634041801305de01ee212807a831b005415382f6822f17bc041801300d6007400a858f0b2e17fc2e180ea817702ec6f4411184f637da075c0130bde020c035801d0bfe0c0420186b081c71c7c716408d935616fc4d4406b83c62e5a00ec01d0026005403586ed0d620afa035c015057e004c2108015011a0074009925b0d62058c3798de9017601aa06fc4470b8501ae009808d002a007492d806b01be180c18040dfa4b6037a046c013084a023400a8013010603ac30482a703fe07f4a2c80e304263c0a075c08d002a)) (q (ReplayFast.packedGroup 6 0x83c1038019009e08240058019208e095c0c6400b88ae15ac00c8f1f214e040c4dd863b2616268c08886210c4a2e1c5c5800b1bb9082631086251c260f9c14d90a2840f081c107408d854a0232103d3f1003104be8a1801880b704bc103862900b507060e0801880b7016c00c4207825e18843148db681d703c4075412f825e07ec0fed453003107ee31085c0818f0c3425e80b7018d04be00780191912450c09790391586040c23c86571365077600c804f03b904be26082590032003c09741f7801e37520f1ccc9061a33820f0c2bb05e907768238257006e40d414c85ab1eed076e2ac91c883ab057c9a041d188ea0c3407881f6825702dc095830483631a34258419fa66a25a208ec02b1f76019a00cc11d0c52006400782091be9006600c8209181902662048e3c8033006410481da803308240e880191b2600e414f819f088a02620cfc2091c0e00646c981b119de00fc0e88f7b055e4a940fd4019836208240e8811d05a2115c0cf844503ba006437d81d483bb074408e820903620d440cfccef033e381a0d8c11d036208240f041b1813e06c20e8c20903a2076e0f0811c83a304740d882091926087c3b4900503c506c622b8013168233ba0d7c9fd102d06ae0a690248323076c5ee8bd902be2f3a0bac4430602130c23d86430cf2435a0a5c5d705ed048622384ec823b04740358457002636e410786251b763ca40d5411d823a04840078c02824304749a58c0b08ae004c3108c0c823b04740a5812103a211148128497029a053c070800f032237c2090c4570026052c08e903b024233bc703844f2696384401590291ac603bc842939102ba38347a7862b1c29048608e814b0432111414d81f90241052e0a581fd001e00a422b8013035e37d40ba8df1089a14d477d8295207236220bac2c5235605d20d7d03b029505d607081350a9e00a40d79044829707f4007802908ae004c0a581b102ea084467241b199de36946b14175829604740fe821b26962c7c3108206829704740fe821b001e115c00993f3029633946fa81c5089e115c009800f1bea2dd45b880290b6e05d46f885010a6a1fac3f781b11df505d622b80131bea15640ba86251bed052e22b8013029633bc9a58b1e829707f422b801303ba4d2c113814b1c19089e22b801320be091c70a41dd83ba40e49dc421fa1c6266210dc00f08ae004c7038def04334d2c3108e04840f081c227802923e20a543ad93591df639ac31285351fc635d48e38d70842f188464841fd801e322422b801303fa324a10ac4831475084e861875e84233694070414b8a6a03cc56b4065816e04ac1868064823b04740a58bec83630a549b1414b823a052c10881b1152a352a108c11d21a231c20a5c11d0295083e22b862500f50836802877d2626474a104c4570025076e08481da840f40e46c842058dca41720d7c75f0ea61d843c780f51fae3c9c0d340d5835e03520a3c297028d080e26d9163228d07e614d91b3204a045418041f782720c5c9e5411d823a115c0098c0d001e300c310934b181504760fb811d03bf0a6c090411d83ee0ac40fb91a1040a188408e80e12696358208ec1f72342080c7228cc3001e33949a585490bde077c67689a303f204743f6420588ae004c5448cee840707dc8d08a89040340e466441ff825a41b20fec621269632420fdd29f19dd07e6310927d19dd07de00790d1176e322481d8a89186507ce37d807a83e31b043618dce83cf0c340a080c883b32b4c92a41d1801e37ba026c0130099033e0078df4809b033c0268db880b7003c8a18dae809b016c312804c838b003c3108df28383003c8a18c88819f016c318804c80b736c46ff8627009b004c0678db9019e016c02641ab8c4236da097cc890c42450c64840cf809a0734314804d9b6204bc07c8e01019e04bc80f8df90abe00d40d593ef009e0a240e0841d2222013420a86f107be17543a041c19b0e37f20d5c475203e11e401a81c116fe2dec37682730c2651bc1648e690355070621089a0825f004c6d8812f191506ae02685d30bae2a1c0b8412f9c0237fc06781d9224a339c6eb828f1e5637b4691812f0dda157c072c45301ca023a092c45305f5039617d875a81b720a479840cf802601ea066d1a9011d01ee03d80191b7101ee067801900f603340728db11a9614d422680db1b66007c5f684590fe61e4c8c48d111f8204946d440e5819a00640678db1089a352c91087ed1eb6334c6d440db80d636c2005c4550a66059425c8cd3027e1ff44028e6b0f3e002c3c991450086029c28785eb0356011490183b107910336067801900f636c407280db019a2fb42268cd5224211620d8cf710cc634420a5ca8919a90396067801900f636c480f8db31b52407c3628acd05e101ee00c80cf00f636c46388bed0042070203dcdb100b7003c6d7801f8c42450c6db4019819e006400f80e51bfe377c02d8d630a7a052c03d8d2a829737fc0078df509aa039405d919080b7385426a80bb00b503968fe8dff192607340e08c0c803f18a4067801901ca007c0a58d5b180a375c1e582d70362348a0a5c6290032007c700844500b504ee070813b1ba9007e31480e5019e0064700801f1ab63014645828f1e7e1d843c78dd7079604ec7bc401f803e052c7f2801e82970b2c9988f32803f3014645828f1e7e1d6c7359005003e) (q (ReplayFast.packedGroup 6 0x9847038c0d090200f42a291d501ea00a43af87530f7e017c118847503621792010c01f034e07f405281bb01a2008421e8123011e1d6c41e84971b69034600f81a703fa02940dd815f01a236ca0ddc15f0246027c0dd843d202a3ebc6368463256e062449d84f312ba17e40e380a8837740e40af81bb01a236342368dee8377106c232852b01e2057c09181e703f60a546c64079883e099403f815300f224ea052c1fd003e069c68890391a1200c40dd843d202a31b495b8d2d0c3e02920ddc089037634940a9820d88f213720fec1a7041a096c0fe8bec84b740e400f81a7041a048c12d843d03fa2f8c8f8875b107a125c604425b82be07f40688c06841b34445ea825b28cd075609180f500524dd40ea4207a3de2f620fec12300523f6404541a7803e08340d380eb040d069e00f80eb003e07f4017820d020a02246d98fcd01160b943ad8e031cd613340d381030c76056c4a641a7883e450c1328ac100fe37bc22981a6841b135423c813d011211d41898948840f40e46d941fd803e07f484482eb180e13340f241fd81f6135423c80f1027a022423a831313a107ee764808e81d710f433a401f803e04ea021c4010fc21f7c259401f80d63c343af87730ec61e740228295003e010c070858301d6083a021c05d0b6e450c09784530085079e0af820d0f160752035d03903ed007e00f90392112013a00fc02f060a007c0fe81fb040e0b7ca12401f81e24224035801f1e1a160c14a87630ebe1e743b981e7041d0c160fb81c5008a0c1409d42df8ea2401416f431389aa056a188d427200e5092182d04b269604ba12dc0f504b50bfe6038c0905f711d409c80f122a20004078915285e303c47638b0685df03ec566847912610bb61e8821085d73024172c1351e1a05943b0878f224d084607a85451f6506ee044813d266d069e0448d25275e05740da924b014d029669491411be5010e8f8875b1cd6010c3b0878f0ebe1dcc3ed87630f3a0a5401881a70376011c739820f04220c3407880c9000600348ba81e9014a4c0216fc20f0422278a16ecdf519f2383216dc4cf09a237a46e942d982b6165449142d588ea2952167c04d03890b265f691b71b5d0a4680a8c0705223762163c01303e5065e0a1819685370f3414d40dda7f60372025c3270095095e12b860c857f50cc00942bd84ae0c02159d1f500250ab612b843a854b4a64009429d9cde004a14dc1450b090a660108f3e852f4f14714429181e60a5c39e42899b660a1e8708bec84e736346038def1c0e0e04a13426f828641ca134d0e117c50446036811084cf050c1d5425d8ed21f7419e4215a50a11d4079852d0429018636283a100c1096e14a873c83cf17ec01881e684b30a5c0484257887e004a110c0f10442249208ec0b702390956046842f0389094e29c93de849703c418689d4848f2ac465442418eb2461a11dc55125a908e60b2815f189908d62aa947a845b030472b42279ab20f4c6af421f9ebe01120f7c1ef1765086e6da8d110b420f4c6d741ef83de31ca10ccc89236e323a005c00b0655085e0058d568423002c9b3420f8016375a104c00b0c6d081e0058e3883fb002c60d41fb8016367a0fbc00b1b6107c60058e3083bb002c65141db801635a20e6c00b182d07160058c048377002c5bc41a780162df209dc00b1bfd04be0058dec8257002c6fc411b801637ea085c00b1c0103860058dfc819f002c6ad40bb8016339a051c00b16f502360058d2280d7002c60c405b801638ca027c00b17e101160058d8a803f002c5f340198016319a007cc8b0017115c009800b008a0064005800f1ac6017433492b30016003c6b1801f2132324a007c00b1b72003c6fa81dd0016007c649804f1c0e016c9178e0c80b7002c0278e070a82003c6fa847908ea26c4035810a809f002c6c9804f1c1a016c6ef406b8032115c8a1824680b714d4005801f192600c400c805d0cd2113c051404f801600646dc801f1926364c018805d0cd2113c6ef829113ce0c343af87731df6002c2a6812b1c2a34ac1f381da803f002c00f8045839a006200fc019001601743348db9089e007c6b1800f1bea013c2a7804500b646ec84782a504ae411c3f9811f05ee03b43c9934480b7002c6c9801900ba19a400f8d63089e01148dd87ed0ee2377c09f85dc808b002c00c8db90176464a00fc00b003200d46dc801f04a6033a00fc019001636e400f804f008a423c1529047037637aa022c00b0032407c703801f0a8236e401a804f217238446ef805d0cd2364c23c847506260514186862b14622acc70a81490366157c6958a4b02ce383200fc00b1b72002c00c8ddf203e381c22b8421011a364c1fc847908ea0bb2005c62900160064007804500b6429c00f405b8032450c58f40458032046c672400b8c520064005804508ae01349ff8d4a808b40e400c805b003e011202dc045025e002c035805b089e038401886210aae382a070c6211b2101ae0228019228607ea02dd3b9001501160359039001e36bc02d81c500160064007844f1b1237c45b88b7523e218943ad87611bee39ac3c782bb26e203840b2853d00864514053804503ee04ec97e81a7074a0d2c810405b801e189482f8df68017016c005820e838336a40f88dba801707040fe800a83830704005418d88f22ba2088c24f05e9002e02d81c5042e) (ReplayFast.packedGroup 6 0x40549f991c502a202fc0c4805701e2496c09b8923277605d44a540579bb637746f081650d1e256a010c54508ea04e43a887551eb61dc43c784e100060e2c8074001800201e400c8013087e0c0426384b7055a11e402b810500ae006400992171742029c0108db4814f04fc2a28165233636bc7d080a70f11015e701853902ca029c3c4816c800300641568013087e0c0425b807901a2151491a8019191e04fc8b9800103422eda000c1650a8a45e402b80a723a61e240009161101d0686009843f256e0682068c019055a004c21f8301096e131c06840a788aa39ac3cf944d014d03462ca81bb1c0645cc603407980f207e407d8019002610fc18084c701a101e600c8013087e17dc0fc8019002610fc18084c700f106ee70184790032004c0dd81350cae091c20d89a0837703c422a81650a722a2c0dd87890f3e14341218dee80f301e45fe41f980320ab400c80132746376c67c8dd483cf15b415241a381da068c08b401f827e15140788475003d07561f780c1076e1bb42ad8af70a4e149423494030c25071e21e84370dda156c71e8d1d1f06039c82c40998ab61194376855b1ec6184c21b8098819b04f406682451be1069664781a1a7ee3222092c4190b5a41ec8958464819b027c04e80cd1a41048e4968995093a264a08bc9db149e068450d410f80ae482a00cc10f0a8a03c459f81a5003211040928117087634aa087c1250246381a00cc1a5024a045c09180191c0e15140788b3f08ea04e423c8c931a5648243b0878f160e176c0878e14834b04ec092c1a5022e048c0788479024a11040e380fb2792301c217843b1a49071e220811700320b448298f6303e90496091847901e2006409280fb1262195c23a828f0e7a301a092c1230b2a11e40d2811701e20064092854508ea2cfc0e381531482189c2ad8d2c838f03c42a28475003e189c6f0810f899a156c3768a410a4a2bbc087836d157504960788c8d1e0e1d6c3b0878f154e38242ad86ed038e04946f741c7a28606ae3118e04834b048c07880190256151409c8475003e083a08bc123022e381c17d8e0c822f048c00c811705fe03c40d28e030a8a04e40d541a585f645cc09b8dd8822f048c00c81a5004303c423c81c715ba2e84010893108ea37bc67c8e02804311e49dd81171c0611d4010411781e20bec08b8dee838f027c08d81c702550696091801901e216540d28e030a8a06ae23a801f1bb5069617d82e51919048e091843d092e069404f80fb01e206ac0c4809d124906ae0758123824604ea0d2c0f103aa10f40d581d5087a125c0d28e0d05ca324a0eac1a50275045e04f81650906255c08b8932834b03c4091843d034a06ae56e8ba11e76047c24b809f013a06ac7b481ba835737c41298d20834b048c7d78123087a03c404f81a5035633e4647802f228219d469341ab99120b946f841a588364e7c21e80eb031202744ec8e4f09864552091c0190246111424b80f1023614e416b94010119048e09180f1001e04d478387610f1e2a9c0858f4f02ba06941e5820e8247046c172800e80430b446ed83cb045a264a00fc3cb0ffd006600c8123003d006601081ab00322fb46da83f122e5006600f82d7003106ae00c801f088a125c0108019003e06ac6d48ba11e76086a0d5c1f70043006400f93f10042006400f844503560952091c3510031008600c801f27e2006400f8faf202a337c04f80fb250202740c4822127ce2fe46078c0d0d820f3c078824b13ba49cc4eb401f8042006400f800f013e029421e8c91202a3ebc23192b7192a323c295928f191203c434784550087120c0214021803e003c00f801901d62edc2178c46803300640108db280f34a4c631876a804300640fb80190042110403c81231b6a4fdc95b8dae8247414c6db8db908823d8c0478dba80f300645f680f505dd008600c801f18e1006600f8021003204ac7408c8c8033008400f801902763a0464940198042007c04f8123003201e408d81c782ca15ac2a2847901e211d4503811714b901e623c94532072038423a8545008a040c2c1807915d1006600f8021024600620dec9bd1d4626ea00cd039003106ee8a7919c8033007c00c408f88ea04e4078808e8033151400c81d1041d048e740812283631bb42ad8f631a3a119421b946f1c7a106c30980e70569048e2a2859508f2195c09181b1191e0eac6448e770836040c56441b18cae11e42ca81a70ab6056c52041a78c963242091c65708f2165420f815b1479008600f80210246301c6468441085e07e4692412388f2041607d82d481a311e416a408f99ba41948c64021838a04ac07a8545004203ec23c8475140e01e682f8570806340e4022402182560bec08d401f804236e4010801f006201e40478faf05b9029621e8c6c811f10f495b40798042422460640318042007c0188079014a4fcc70381a7048a37d203cc03102be048c082801f0112027c03c803102be008404781b10a8a03420d8cc211c42114c32340d1848a075460a40318042007c06880a527e6381c0d38df52072364c0188b3d23a5069e7088b911cee106c9cf810308ca12046358e0d091a14542ad861924660b0c127824c81a3008400f80a51c0e34ac09e9039228637d40238453083e099456093610112364c0188e6d275d029601081bd01f6022416c408f803e008420c85ad20f6))))) (q (q (q (ReplayFast.packedGroup 6 0x357c27f851b097e02fc53840a7813e000404a8bdb007e31540538d4b02ca50ec8788d42814f005c04f843f060200045a68b5120724e549cb8ea10af219cc09385ad21be170c053409f800202545ed80191aba005c04f8d61019a110458883011a96043c6a18237005a0454a118d58822b16b420c84110c26495c857410f86023f547af836b022a340c824912f282d033600b8001013e35846b1809517b6006462a80cd1a963cd43ad875f0ea600fc5a68b511a2e3cdc6ac82310b5a494420c81251dae179456884650d2e15b2066c001012a2f6c04f8d611ac640e49a58d431ab22cf4a13409f803200046b1809517b6005c2db809f18aa11045888d4b047e0334081826d033d03361808d5d1faa3d7c08f811508ea340c079811c813f000404a8bdb007e0c446a19039013e352a04ac001002e033494d8c550002005c0668b4d087e04fc6a180951a960c0400c8d5d225a1d6c0878d171ab1043e25b8bd70a5648d2066c001019a35848a18d5900ba043c62a801904be3572066c001019a352c3118d62819b005c00082bb20ba03346b092c7269e099420f850500fe0bd43978a9c819b000400b8e8118aa358c81c8d43052a00646ae85b7019a417c9e28d5e82cb005c0b1c43f0602496c15081d727ca0b6ca244095a5960aec9d18094827f496c9e1411788820c0466f921d25320aa48bf8427057e095c0088127082e184c76b8727281503366b0861f1ac9027e79a823f21d9006600c8445092e045c0008017013e35846af8019088a46dc0668d58821f033c5ed90531ac1027e0878017022e0004075809f1abe02746a58455005651da08bc00117b6006400b8add023e3cec0008d03044e2e845ed410f802e2c4400cc019098200040f280ce814f340c0008d5f08fa356200cc0a70032000406780eb0002340c5ed8e651abd037e0798e48819b28bc2b080d0814f029c00b843d0002340c7d792b728ea089a053c0eb002d00660008c54802f033c000c019002610fc1808001014e13040aa8019002610fc00b8301014e130423c8001013e054406680df021e004c21f84770602130476785d0821f004c0a880df15ba043a06fc013087e2c2c2ad86ed208607542e98740819b004c56e80fb227210fc18084c108f2037c05f8117019a184c2e881278ce615e42ce40cd8a26033208bc01315ba0544087d13901f610fc7fa911d03aa10c44f640df8026054456e843f1616156c37681d5084e184c09387410b621b4434f832301bd029e00c8001014e04360aa8013087e058c18040a7802e0064009810f259603ec21f8301014e11e4086856d173e034415985d304661fda086c09f0032005c0878013259603ec05384790002062421f8301022e04342c484d308d204fc4e58a19093a285a09fc001013e0272086c019002e043c00992cb01f6029c08b813f021a0acc395945a822f000476c410d813e006400b810f00264b2c07d80a708f200040c48116814f004c21f83010986029c5cf80d1091e059427884e9021a0aca0b2cff502bf173c14e410f8002057c0aa815f08f2027c00081890032004c21f8017060244e456e8151089203ec1368ff50932134c0e48ed9021e1cc4937817482bf0064009843f0602057c0b1c4e70549057e00c8017000211ca0a8c2a92589033628d87f6802f000400b8c4102a60064009843f013e0334099816302a203ec0af81651d0e49bc3358323030e05b40bac1951396068c50a416d897e4c9c2e14165802610fc30385d90539057e00c80170002054c620815f0199058e00c8001019a04cc05f80171882054c0afc2a5002610fc18084790a22252a099c013087e3d8a093c0130c2610fc303873f0e72173c1b18576819b005c00c80cd03cd043e09381331a79033608780fb019a027c0008189002e11e4620815300320a943988116821f00640878151a596004a066c10f0032004c21f8607019a0a7407d8001002e31040a9813f813e00040c484790bb2045e04e8126819b0064009843f021e095c14180172286033418084b70375043e000801708f20064009843f021e045c18086cb0026194c2698469273e4b0439382a4822f027c00081891882054c07d813f024e272c50b873124de129c08b413f82be059411c82071a71043e00c8013087e181c00a813e819b00040d2810f019904fe00080170032004c21f84490601048e358816323f1005e00c83d70032004c21f800102a2029c00b80d1053a0a9418084f1173e181c2d7923e820b44c4174861881a310649b640178032000400b8151014e03ec009843f01a20fbc218829d054a4dec1808b9f09c6102409140d18032000400b8151014e034421382b309e203f6009843f13ca098c30340d18032000400b8151014e02fc07d80d1002610fc18084f1173e13a49ab82b281a3006402bc013087e4e5a00bc01907ae015c26a80190026496c21f8001013e06240a88017014e0fbc2188301098a2e7c068845d09e2138c30384a50b9a0c0c1988323065a19ec07e86f9149a049c5298a51056e0e141b640d1898a004c21f80790c0e1394152407980f21ac2053c013087e42d436a8561014d005e0a8801324b610fc9cf841b20d22f5c24892ab0b620fbc218830109e205d486b84c3002e447472789ec814f13f40ec84fa80f31be45cf83331d79015e00c80130002027c16892cb2746) (ReplayFast.packedGroup 6 0x4132037d4191e69018625c8146809f0134027402d809a073200cceb32055005e04d8073002e30340538124802f026c0398077003200b400b806f00c2020414c875f0ea627dc040cbed0c4e303a030c0010aba3cac3768f29010200fc01482990ebe1d843a98e9b220a34840308dd481032fb40948c03051e0392037c017013601cc03b8081012201bc1434081802e026c0398077005a02040008f2b007e452c0148b0f1e6a3442040cc0b0c462fb200bc02d00ee005c0538db301021d92041cd171bdd020679491051bdd005e03b80730136029c6038db3002e381203bc0730032000404d8f6d027e000400c802d0aba3e447b68073013601dc0408083010a413414a8170810b02143ad87db200a10d412e40839f2210dc2ae8f6d207209ca03bc001003200b403b8f6d00e6026c04190e10123302c30f8c0e8107048470240779f220f9c04c81c680e70064000802d010650540fa8001003200b4a0a855d01363db4232841b012a168c11480731c0e37d491287dd200a4abc826407380320004016855d08ca106ca0a80950b463db4041809b015248943ee900500e640e40a193b9276a0242039ce050c3e3822016c09b003201dc039802d01ee035c7068c091b6a37c459e8f3481af115408381091bea381c6068483097214b406b9284821316dc0844107820e37d423e8114820f041c421847d0fba40141648f3501d62f52083cc031b5e3cd43ad8e6b01d627ec69040f780e6006400084d9005a03dc7068db50c4e383a07bc07300320004636806d0c321b9420f84650a563db403b845501ee37d47038843090612e49e740f7800200647b6802d00ee026c9178106805b000400c8f6d00ee03dc000801900e60b449f9802d1eda16dc03b809b02123024701875d1be1042622a81091086120c3ee87e10fc6401440587590ede043c6038b8117060b4c79f41099bde12e429681471ba9021660190e11bdd01ce03b809b003201cc7068df508fa34ac075819a80e701cc03b809b00320214083922f1b6a188c70541079b6637bc0838e02810b000421e8f6f010a37cc70580eb02c9021621e80010ac602140888db51be2383c1fa8453008e1a3c783875b01d60c0469384b723961d1c0de85f30211044621e80010ac60444347811d10861f843ef84ad08e247840b2c8430fba40140178abf28d504766d7828f225203ac69041119b7637dc083c107108501ce03b801900023db403980f79c1a381c6fa8455097214b424180470802035e3f0880b01ad01ce03b809b003200047b6807302ca109c23240738002047403980f71be6099c70540f781ee187c70740f78c3e099c6fb407385a24fcc2b38f6f26a20f9c1ed806d1e42044482a80f700e6059a08ec0011eda04720b3c2d127e6159c7b783e720b60f6c03681110c2e08a427a411d9bde380c42187dd200a2cc203bc09b00320004053808100ee047409f8167023a05b40bacc09245e301a0b6c0170511059e08e816d0242059a0b6c11d02ca000416881930df60f9c0b68e111c16381425c852d028e265c18d8831041105b608e8165027e05b40ba8c090a5a301a0b6c16d02eb0c441488171a07209a20b6c479010a3024603845508ea050c9e288ff0be210ca0b2c0010ace05940b3cc0b1c22382c7028e13016300fc05841658002159c090c121027f3034092d0e11c0d048630f8e0921c2303a08ec41b00ee11940008567246e1a3c105411581d634aa053c019013f3db4000409b8032324c04d809f014e3224638910515c1029e6448c8f0906114c42187e11016029c646810f8a5a12e406bc3090a15029e64780010ac610f4053845d019b08645db40a7887a00042b18c891922029c7b78c94814f210c3f087df000214dca34847123c20ef4623409f8002006404f80cd014e2edc01f855d191a035c80c85430ea232543b88f2b282e311a066c09f191a324c00c8c8f0a5a029c5db803f0002033406b4109937e49ac4de40d7991a11d423c89b0819b2edc6478567192a02c623a9019100614c2053c41b01ad027e00c843d092e00640008f95176e323c22a80f3005642140b380eb188d026e00c80011eda323404f80b11912029c647855d26be109c04d8c8d1926325435f854308ea11e436f8aec8163000400c8c930102324405880990c9502c6000801901023db46468c93191e14b481c81a71586040c2b384750319027e649800100323db46468b15005a027c64480a7191e020c0d340a788aa14b425c884309061f8440582050a15027e649841b26a2069a04dc3e72086174c0b840959f2201b430b408389b206c2040c419024a4d449b6402d883e020200cc019001e00b40fb813b00df00a41098c10805b0064007813b20720114188942701c21d6c9a58d17025d006600c82cf0001006600781c500020064070813b2072011414a82bb26e2415c08583c7041e1b04037814101050066000813b207201142c1820f05760a54275806f02820c340e7876305021e743e5836b000a0e7c11886c120aa042a00bc0291e6a08fc0584001802e00640008b51169a357404f843f060212dc05382a30ba2095c24c802d1ac2048408a8ee11abe3564267852d02122d8a016c001012a2f6c00b80191aba027c21f80a7021e350c0168b111a9608dc2e882a304ae19cc1808b4d16a216dc136812703724ea430982af0136)) (q (ReplayFast.packedGroup 6 0x1f6c9428a05025d00c600b8081038a00c479f875f0ea61d8c3ce80630052028c81c80d5019e042403b934b020d01de02280e100ee08f40f6410980c602040e280a301aa03d40674031802e0a540184107a01a04ba000c00103c50416000820081ff000433040fd8002197a07bc00113450396000816a81c7000467740df800232ea06cc0011979035e0008cb881a7000466240d180022f22066c0011991031e0008cc6817f00045e340bb8002330a058c001186502a60008ce2814f0004670409f800233c204dc001179502660008cd4812b0004675409180023392046c00119d902160008ce88107000466840819eba018a03ec9931336126c4ca407580ea26d4251893080eb127424d893480d74fe48c2406588ea080a031c001017500ce8ea87610f1e00ca030c01b220d0166299806080af0a4c8ae404f82aa2b72026c149242a1a1201fc00119f900ee12c8e9d01a500ce2a28e74804f0a2c63e401d8546055425a827e803308dc0324017802604ea00ac2bf1d9e095a000c017000203e400b8013087e00047c88017002610fc01984d50102005400c801d004e12bc30340278026034421f8ec106150076009843f0c261734303866b0689006600b829d010200640008017002a00ec15281bf0002005c0198081002a006401d811f002610fc63680d109aa14ac013808d057e181c14191f91dae0f0c2eb8301096e00745668ae303dd009e009843f004e2c9c303403b802610fc01d8013087e31b401f808d0c0d00fe8fc807d066a0c9407f81c2804f004c21f808c8033005c009843f002a31b404080d10066135423c86190c26168c00c82bf0c0e1af40e4802705d2204c1f582a106020ca41b084b7131a14ac01f94050199009e00b8013002a006401982bf05060204068827b21f6009a01fd3b5168a135432b8c8909c244249124027852e327a00cc015002e057c30940158102005c009843f003200543038027077e47e476b83c30105009e00b8013087e00cc26a80810032005430380e325810056009843f04c6048c00a4019802e020405f8013087e006495b8027007e181c8fc834928b20f0c126801d1b6d00fe0138017002610fc95b8019010200cc01f825723f20d24a2c83c300b20a1c638403f804e005c009843f256e006404080bf0c02400c01f821d0786007403a8dba807f004c21f803b90260872013c03309aa005c30c8613004e0afc01f82a1002610fc95b803b04ea013a01fc017004e0afc00986130c3210fc95b8019054200ec1368275092a005c04080bf009a00ca013c03f002e004c309843f256e006492d8601024e009c11593c2807f005c00986130c3210fc95b8019010202fc01984d508f2095c303803f200600ec88e827704ea1254027805702d204643478063280a195a031ca75156a2af457a837f0699015e26a84791295013e009843f010a103414e4019802e020400980012746015c82e86af0df20ebc1538018809b135423c824d02d2252a023c307002500ce0198081002e004c02780d100c610fc6368db3009a37bc0238d170e9e32346c6906f02e9018e0278081002e004c21f800108c202443038b270102005c009804f01a210fc01980910c0e0afc23080630c320ba40354091802e004c21f8461011b173c185404f810200cc0278e051b6618b4704408384520a02027c017010202fc02680330026000402793a31c0a006404191f90c32184c09382bf05ce0932042c1590602044c0124083802610fc12b86072152041437c82b71c11013e02780fc8103005c009843f1ede0002035d0fb04f6388a031c0d924b101360268016809f038c960948323f101360b18012807f004c21f80148067005c04f8012802f00fc00b80011f26013401f8017088200047b7803300c6013c0358ddf1c1a38546dc8d2b1b2602dc14d87c503a501ae00b8001007e018c26a8479006611047b781491bbe1b7c70a86c30105018e0198e0700023db401f404f807e2c4400b404d809e00fe09d803380d6013400b844100023dbc01f84d508f21b7c040905308c210647c9806308ea00cc4db8ddb17f2037c6ea408181020b44000804d002e11047b781f4810300fc026801708820004040846108323e4c5888da91b5e08bc6da408388ea501a040c03f09aa013400b844100023dbc0358b1102061b7c23c8acd038235e46db858315e5018e6ca8be30162363a01fc06b009a005c2208081010a06ac82984610832301c6c6803f005608dc03180830e9d021604f804c8103013400b8b11013e36ca035c04d009f3d9400b404d80d6013c01f804d002e00041078081008a0d4411b80f3061a04ac0f5814508ea0ffa040c20f01021b1402281f701e60514186847500060ac43b9808d10024e92040c351025501ae035804d002e0d440958479041e0a3423a829f12ed013e000804f05a20b3a027c001002e013c0269039009e083c1a882b102561b1410b8045011a00cc23a80c6809b01340428081023602340ff812a8103021400b804d010200fc000814f088a046c0fb808d13f61dac3a9906f043d021600b8081058e00040a4820f010a15a471786df012229140a2812a81231b0436281f0810b005c026811b231246dc097408183be0ac4000407781c2160c022404d80ee0714000804d03be005a03bc017000207140a4907f009901ce0a1847527ba) (ReplayFast.packedGroup 6 0x40108517005e468401d85170ab611e407d8acd007e3b6c1b18075126500fe49682e3124d00be2ad8021007603ec017893514f24872017c03b01f6126c49940239612008601d800d02a6310417e800d0002008401d8d03004601648538f4502ba35746a584bd28762032011c03b00423574010803b1a0a340c0149133282d008601d8089001a054c010813d041900860068001011200ec682815301e200840118f45030a248c93c923906ca507c6d9402380763414044815301e24522010c001214e452200fc4751ab900367ac8000800f00040c18824800b106c02c4001800201ac0424001800200ec05d800700b20004035800d003e00bc040802101e2151404f823b011e1fd407190051eb6001427080b10d7a41341418256804306c4031400d805e018c000800d0162001401f8f6700c90036017800700b2007c078854508ea482454f87610f1e3a6c0d684e1071602a2003c02f011a03bc03780010a06001c3ba87710eaa1fd403385cb01d1001e2a280ef027211d4542878d227a403c1d3802b05f2505c7d891870006003400380b50eae1d54010834301ca1f7c3c2878701d21f5433f8dc90b7e008c111832080df03bc09c847504761fd43fd87710481019601780010a0601bc04f808f0119007e031811f027a007a017c001012a018c20f8065005e025403980fd012a4b2c0314073800200ec05d808b0162025404880be805f02540008063083e00bc032c063270a027a017c09d011602c40178063012a107c000803b00d6152c35f8627013209949b0807f158203c4032807301b20a0c9d781b505ed0276000803b0175022e0458095800200ec07d80010a0601ac23c82d500dd0006035800101090246031811f0286007e56e80b0800300040a280a680030254048809d016201ac23c80810002018c22085ef1ede027c35f80a70dbe3e5c5218149037e06cc5628a5f079a2c4454d400180d6020403180bb01e204e485088010ee6000c04e80b1014e000466f801f013102769e2828f052a041404c4091812a14b425c806b0102038c002922d016101b615d839120b901ae03580631eda02ea035c06d018e038c002806b016101b603180cd011a0294036408ba0a6018a036c0f1018e025429c80cd011a064c02c80fb0056022c05880d300c602740a6928113a602642b0806c811700ac04a8063026a457c04580910ec210643c792ab1ef2027c1e780a6819b033405880c7012a064c29c80f1019e016407d80d101a704dc05340d18056018c04e92810c46026204ec095032603640c4809d016e46144e589db0efe399c27987730f12029c4ee80c9071606a2067c19300c63cec56e8ba101b2047c4048090819b031c035c09500c604d403580eb01b1031e7d78062818b00ec00b40658a8a019205fc2f1241102f657284a9093a2be204dc21d056d01be05d803b012900ce09e8032809b0b2c057816f01b500ee05f92b900763dac04c804d00de3dac311808c80df3dac071404d9ed601bc02680b10136038a026c0bf0882013204dc5b7017e3dac1478627013e136404d80c500b101be7b5806f01b1026e9c280be80df3dac07180bd1ed6026c063806f0161031e7c980be813702fc7b586230136023426c806d8c4e027a01dc0bf1f223dac05e80bf2572031c01d84410162016403682d1206e03fc07b8197014d031e01d80bf0aba3dac9a7809a807702fc95c855d017a3dac0638f9121661104058802901c6024405381430d8a09643ad87610fb63a6c066803b01b1033605f855d017a48442408475240e10b426f40c7817e15747b580c7161202c2063cf6b017e4ae401480bd011a029c0a180e300760364795861f013d00ee05f92b91ed6038c05e803b0a86417c04f40c5811a10640658090817f3dac03140bd9ed602f424b8084817b3dac0318f6b087a0212059c055105e2a8c59a80e7018901ae0b0806a80b32fe40e2809b017a110421f843d176e3034603805917b602fc13c40598166016460440bf9aaa026a05eca5b013502ce04d80b31eae303a059c09b017a02cc606862717d902f616593d700bd02ce04d82ad057a0dd428e8f3281070b2c78c80af003601444fe921f031500b601680b3039901c61e1821c803b0af41668b9f09e248fc303401584fa00162238301003a134433a8013000a0aa490e929904ae00543938735019a052c30940059d52026403890c70136167c002407181f202ea00ec4470602004c03884971f260072038d0c7002602f40c9810d0ba244e40a88581223a01c405f80d70106034c06380ef0c7901c60c9818900e204dc1868a13019e27340c840cf832603ea038cda901a2037c6ed823701de01c41708250817b174405e8447019e126413540cf84d6004c76792770175033690b81168167429c0314005819a08dc0538001050a02cc00240a388a2010a040c4750109017e15c804b207639fc06e80af003606ba018c2c51cfe02bc71380510302092200bc0cf0013020400b81c5001e00ac077820f014607dc06a8031008a08dc18680b303d20024006805f1f724ef2059c0ef0f361e743ba8757016500c600b8031001d03560fb828d050a04ec75480448147018c00b91a1001d01de00b800e80633b14031401780ee046c03180171eae042a00bc03103ee189c00b40778102018c018801303ee071409d8f350eb6))) (q (q (ReplayFast.packedGroup 6 0xae381870f137d007637d807e803706cc033400b8016003e01b801b018d002e001802d00160a7c00b8045041e00ec0bd811a80170a0c058800b001e2bac3ad8e670ebe007442c8029005a000c37d80c7010200ac017803d00d60efc17680830065002e000800a805b0004095401d800200740ac815b00aa0204035402b809a031a00ec09301a50026000803b02b5000600080b101ea018400080090162017402d40018012000401880b118aa00740658d58803b002400e8043001202c40008c550062001679f875f0ea6017a000c005001200746b180b1000600b408f843d1eca0534079802b1a86354c68180b7046e0c3406487770eea1e743aa80571ffa4c2c6ac84190002117a034c03f005d010e0558d60805b0024058805d005a007421e800500861264034892b0cee405436d4069924600740048069071224b480a807e80d301a40048d52808701a400e89370086405400e843d001200fc49c807300fe24b2039c0090e063592034c00900b6018680a801c80b701fc06e892c805b03cc058401d802e00260048f871eda01da004c009088a034a004c0b100063db402290e7001d0016016800907ae016c016901501ba064c03f80610116110c2f784d50d4201d4230803f00d2001400e406980de266c4cf899d12c61974043909e80b700b40c9806108860ca423080bb03320282016c08b0886016c0308073005a3db47d79015007e01fc0348e0e805b018402d8003002a083c03c803b005901e6046805b80c2023c009805b0a06024203ac075056e0f141e186f5016a0af403c860681233db42b0807f0116110c34c867500ea0adc1e280de811f016c00985611eda3592039c08b25c1016e2218463002500b60ee802d00b60a2c039408b8116004a046c3d703b5022e221846309ca0af2039c14100e5021e35287e680c3033c0ce405380c20c02012c0af08820124031803500ce398c0298275004a0c3c180408590260f9405e406f809601ba038c0c106c20402031c04900c5017602e80fa80df0174038405980ba01ba01ac03500b101260248058803b00741524083810e112a03ac6fb013501ce0c7800280db00847e1405f80423eaa028c01301c9010e21e82348073020473c402d807600b2019c03b00be340a010c23f0007038c03980950006022c21e8021011e405406a803318da3ebc02c808d01ce00fc07a855101f6010a019c075012a000c045901501aa0084047868f0106016407a8021011e0254001808b202a03542a880e300e601447d7808c804302540018f6d0115000e04a84d5001a00cc048808d097203bc733814300060214835815d013a05e402c40038006023c04680ef0fb6029c06c8059009e0082019c003011e023407787db1cce02bc042908b02ba0274052805900434a140394003811a03bc3ed8533004202440598059250a01cc0198099000600e403681d101ad000e04680ef0fb602cc02c928500e602b404a80210122398c052922304ee047c0ae80f50a66064c26a80d108f203ec83989f3100220143b98793000606a41b980d68167008404880ef0f3e025404e803502ba02e498d80b2804303ac077879f012a02740ae931b00e6106c14e802101324ee49e240f182ba0292075c05923aa1d8474d84d501d6023406892e28157106405540ef89aa0254077800d011903be07780910ffa09ba077c7fd01d60234839812d02720214057808e81d7025426a800c81d3110406940338066005404840339cce02940ae804f0066023c06c908b010902ce20d807281630164041c08101610006059800080c3020c000404d80c20002003c001000e013200ec01d0001039e0db800081cb001c0f940e3940a000203dc00700f5038683180008143028400040df86ea000206ec0070861030600380c081b7001ca0d40d99032000206bc0071b5103560038dba81a7296c00040d1800e2b32067d3fb000102e605c8000819b4bbc00040c79e32000205fcec5000102f6784800081774be400040b5909e0002058cf61000102be7b88000815b47ec00040ab9cb60002054cde30001029e8198000814b20bc00040a3859a000204fcd01000102767a280008133001c6dc4095800e07da048c00718e1023e0038d4a811b001c6da408b800e36ca042c0071a210206165800080ff001c1f74075800e36da039c0071b5d01c6003827080930124000406f800e09b2036c0071af101ae057800080cf02ac0004063815a000202fc183000101560b7800080a705cc000404f80aa0002025c00100a60894056403f80020aac03880ae806f3f740004031800e352ca1d8c54800f0004003805e805f3ccc0004007805e001c00b402fa83a0002003c00100ce4054003804f005e00dc02590a700b239fc81d82c5007a06dc0578d3726ee3aac018833f208207841798103007e109c118921306ce0a0c90e84791d4218642d18e5f00c601ac03685f508b63272036c0bd13fd01ae23c8ffd0e9e1f6c03a840480cf00040038e7f003601b2032c5510a6e35b2031ca0315be128c56a40518082028a021c04108a2120c0218705141d013e000805102fa02aa01fc00125f2119201bc00105820604057402fa7420002011cf5700010086000803701710036011802100760034027402380020084006803b004602ac00881552445008e02c80f3007603ec23c80231262) (ReplayFast.packedGroup 5 0x3a009c04301a5001600d8005002a009400980030052324403687550f1e193c63f40298056004c07a8193026600a464780e71912120c01f80711265004e00a8c55008e00aa006c0cf01090006000800d0025001e003807c809b3d9c009404ba4ee004a024c007201d01160008478808711040094041800e265a01fc007132900f60038ac6806f00047014009801237da01ac00100123822019c0091c2500c60008dee805f00046c6402d80123652015c0091929009e2b38012804b000400a8c8c800b002400980010036009400280031c1237bc1838d5d005238140368751200a009c6ec4029a576004a002c01b004a001c01482111ab2001c00982110086001c001821128760012014c01300120c1c6fb80a52576057402a8e131a5a0084098402580020024009801b004a00ec183820a804b00945ff8003008200a4a1d901a804b00043e18d5c803700040048007019e004c0158e110042009470a8b911c0e08446b1803b0ace006c4cb896700960212015c009002638540158d630076159c9a88e0d003610646fa80e7137100ae0008007004a08447034025802603a4649401da43a004e06280130039007e00380592482258a00ec00900f5005e0008c8c80230004646819308f2017416a40078162001c00183cb03260174000847905aa3762003c0010012005c01d8011000e082a00dc0011c1a14b4703401980060a3c705903f1a51001e00b801d0022022418380068023005c00e83c7003e02bc015801b004a00b40e5806b00ce03b4008803d1cc609dc7ea92770012000c6968de100323652016c15d00020024057802524ee38240bf8d2c80370024000803b0ace383c7048d2d1bee039c23c812d042a120c23a8049003628fa015c0010012005c057801d088202940ae802b0ace02a47048d2d012e05fc01a402b9612007200fc0e30012000400e8017191232542b3803b191e323407384790cae486200ec017001200ec028810a802f005c000801d18aa11040068052803b002405880032876359479f875b0fb6007400f80ab1ab24a149c28d5e803f007c6b0401d800202c46ae801f1ac2106400e401f800650ec00280b0803b434c6ac400f80023572004c0090506003a005c0cf01c10026005801d0012110421f80030076189c0008c931c1a4f14703401d801200ec37d806880130074004800100160034000800b08821bec2b6803f005a00aa004c001003a1bec004856d003e036c4cb402d80024a6436f401f8a8600040324009800200240ab801e8013002404f401f8002027c620800108f225144a480d107a2007a015c02b133e26743808996805700ac4e4871b1381)) (q (ReplayFast.packedGroup 3 0x340228697000d006600a831d1ab1004600792710026004200ac0030072005406680050bde006c00c80bf0146040c9208059003e25a4006930a8033008400a8d6101e2008402780050076036400c8c908043005400d80cd001e001401080c3004a315401d8027191e14b44b3804106be01ba012c021003600142f780bf0146040c02c801f12d2003499a401b800a00cc0618017802600aa00ac005002a1e2c8028f350f1a1d4c01c8017017e49047e1401780da324200ac00f02720124007c00f01c600c2007c0050006005401a8037007601340078b6d002d00560018005002a05dc00b4015806a02fc025802f234a) (q (ReplayFast.packedGroup 2 0x1e00a80070002003c8698008800f000405f802a8003000400380150006001400580c31e6a37cc9418e0a8017002c00a82188017005400387150039001e051801100260054007802301ce001c62a8b171912323c013800d0a5a120c01e4007802a004401180e7000a000c79a875b0fb60064051925b0016) (ReplayFast.packedGroup 1 0x102018c002801500060004003800b1e6a1d7c3a98009215a00b2005c001002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30764 : (runProg 6 (evenMask 217) (s30764,get4 s30764 0) p30764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h94 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z5018 u36 36),Z922,Z922⟩,⟨(R Z1787 u36 36),(R Z6835 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2797,(R (R Z7747 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R Z193 u72 72),Z4068,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5409,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z2170,(R Z6983 u94 94),Z2170,Z2170⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z616 u108 108),Z4596,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5990 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2381,(R Z7296 u94 94),Z2381,Z2381⟩,Z3267⟩,⟨⟨Z764,(R (R (R Z4816 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1508,(R (R Z6545 u34 34) u98 98),Z1508,Z1508⟩,⟨Z2541,Z7509,Z2541,Z2541⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z5085,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6871,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u56 Z2871 56),Z7784,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4188,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1128 85),Z5587,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2230 44),Z7010,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u10 Z672 10),Z4728,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1377 27),Z6084,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2429 u103 103),(R (R Z7353 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3283⟩,⟨⟨Z789,(R (R (R Z4859 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨Z1526,Z6610,Z1526,Z1526⟩,⟨(R Z2593 u98 98),Z7545,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1011,Z5158,Z1011,Z1011⟩,⟨(R u101 Z1935 101),Z6917,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2931 121),Z7839,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4360,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1182,(R Z5714 u36 36),Z1182,Z1182⟩,⟨(R u101 Z2304 101),Z7060,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3173⟩,⟨⟨(R u10 Z688 10),(R (R Z4755 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1394,Z6158,Z1394,Z1394⟩,⟨(R u44 Z2446 44),Z7394,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z822,(R (R Z4888 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1596 91),Z6730,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2654 56),Z7655,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3992 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1032,(R Z5317 u36 36),Z1032,Z1032⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z6947,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z550 91),Z4480,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1216 56),(R Z5787 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2355 u38 38),(R (R (R Z7118 u34 34) u94 94) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3209 u94 94)⟩,⟨⟨Z728,(R (R Z4785 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1426 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2475,(R (R Z7449 u34 34) u98 98),Z2475,Z2475⟩,Z3376⟩,⟨⟨Z888,(R Z4942 u36 36),Z888,Z888⟩,⟨Z1649,(R Z6795 u94 94),Z1649,Z1649⟩,⟨(R Z2694 u120 120),(R (R (R Z7696 u34 34) u94 94) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,Z5026,Z928,Z928⟩,⟨Z1799,(R (R Z6843 u34 34) u98 98),Z1799,Z1799⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R Z7758 u34 34) u98 98),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨Z1108,Z5436,Z1108,Z1108⟩,⟨Z2209,(R (R Z6992 u34 34) u98 98),Z2209,Z2209⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z621,Z4632,Z621,Z621⟩,⟨Z1307,Z6030,Z1307,Z1307⟩,⟨Z2392,(R (R Z7310 u34 34) u98 98),Z2392,Z2392⟩,Z3271⟩,⟨⟨Z772,(R (R Z4836 u8 8) u72 72),Z772,Z772⟩,⟨Z1512,(R (R Z6554 u34 34) u98 98),Z1512,Z1512⟩,⟨(R Z2567 u34 34),(R (R Z7522 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),(R Z5092 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1869 u108 108),Z6877,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2875 56),Z7790,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z326,Z4264,Z326,Z326⟩,⟨Z1137,Z5602,Z1137,Z1137⟩,⟨(R u44 Z2239 44),Z7022,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z676 10),(R (R Z4736 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1381 91),Z6090,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2434 u103 103),(R (R Z7358 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3294⟩,⟨⟨Z800,(R (R (R Z4863 u8 8) u36 36) u72 72),Z800,Z800⟩,⟨(R u27 Z1560 27),Z6663,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u119 Z2621 119),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u119 Z2621 119),(R u119 Z2621 119)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z5215,Z1016,Z1016⟩,⟨(R Z1957 u98 98),Z6924,(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z480 10),Z4388,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5750,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u101 Z2313 101),(R (R Z7085 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨Z699,(R (R Z4759 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1399 27),Z6274,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,Z7410,Z2450,Z2450⟩,Z3321⟩,⟨⟨(R Z827 u72 72),(R (R Z4903 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1618,(R Z6737 u94 94),Z1618,Z1618⟩,⟨Z2662,Z7664,Z2662,Z2662⟩,Z3602⟩⟩,⟨⟨⟨Z175,(R (R Z4008 u8 8) u72 72),Z175,Z175⟩,⟨Z1036,(R Z5375 u36 36),Z1036,Z1036⟩,⟨(R u121 Z2102 121),Z6953,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z558 91),Z4520,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,Z5796,Z1229,Z1229⟩,⟨Z2361,(R (R Z7131 u34 34) u98 98),Z2361,Z2361⟩,Z3234⟩,⟨⟨Z747,(R (R Z4793 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1430 91),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2482 u108 108),Z7463,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3384⟩,⟨⟨Z904,Z4959,Z904,Z904⟩,⟨(R Z1653 u94 94),Z6800,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2706 37),(R Z7723 u94 94),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z5039,Z932,Z932⟩,⟨(R Z1812 u103 103),Z6851,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u119 Z2850 119),(R (R Z7763 u34 34) u98 98),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z272 u38 38),Z4148,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,Z5457,Z1112,Z1112⟩,⟨(R Z2219 u108 108),(R (R Z6997 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3074⟩,⟨⟨Z650,Z4672,Z650,Z650⟩,⟨Z1348,(R Z6058 u94 94),Z1348,Z1348⟩,⟨Z2409,(R (R Z7333 u34 34) u98 98),Z2409,Z2409⟩,(R u56 Z3275 56)⟩,⟨⟨Z776,(R (R (R Z4849 u8 8) u36 36) u72 72),Z776,Z776⟩,⟨Z1516,(R (R Z6560 u34 34) u98 98),Z1516,Z1516⟩,⟨Z2578,(R (R Z7527 u34 34) u98 98),Z2578,Z2578⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z5118,Z989,Z989⟩,⟨(R u37 Z1885 37),Z6889,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2879 56),Z7807,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4292,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1154,(R Z5610 u36 36),Z1154,Z1154⟩,⟨(R u44 Z2246 44),Z7028,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z680,(R (R Z4742 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1385 91),Z6122,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2438,Z7365,Z2438,Z2438⟩,Z3302⟩,⟨⟨Z806,(R (R Z4869 u8 8) u72 72),Z806,Z806⟩,⟨(R u27 Z1571 27),Z6717,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u119 Z2632 119),(R (R Z7644 u34 34) u98 98),(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,Z5266,Z1022,Z1022⟩,⟨(R u37 Z1969 37),Z6929,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z485 10),Z4436,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1201,(R Z5761 u36 36),Z1201,Z1201⟩,⟨(R u101 Z2322 101),Z7090,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3195⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4766 u8 8) u72 72),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1403 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2454 44),Z7430,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3352⟩,⟨⟨(R u1 Z840 1),Z4912,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1626,Z6745,Z1626,Z1626⟩,⟨Z2677,Z7678,Z2677,Z2677⟩,Z3614⟩⟩,⟨⟨⟨Z182,(R (R Z4024 u8 8) u72 72),Z182,Z182⟩,⟨Z1040,Z5382,Z1040,Z1040⟩,⟨Z2117,(R (R Z6972 u34 34) u98 98),Z2117,Z2117⟩,(R u121 Z2976 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4536,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5804,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2369,(R (R Z7136 u34 34) u98 98),Z2369,Z2369⟩,Z3247⟩,⟨⟨Z754,(R (R Z4801 u8 8) u72 72),Z754,Z754⟩,⟨(R Z1496 u94 94),(R (R Z6533 u34 34) u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2487 u108 108),Z7479,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3413⟩,⟨⟨Z909,Z4988,Z909,Z909⟩,⟨Z1657,Z6821,Z1657,Z1657⟩,⟨(R u56 Z2757 56),(R (R Z7736 u34 34) u98 98),(R u56 Z2757 56),(R u56 Z2757 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5065,Z936,Z936⟩,⟨Z1850,Z6859,Z1850,Z1850⟩,⟨(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),Z7771,(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4168,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),(R Z5472 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 Z2224 44),Z7003,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z666 u69 69),Z4692,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1358 u74 74) u94 94),Z6066,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2418,Z7340,Z2418,Z2418⟩,(R u56 Z3279 56)⟩,⟨⟨Z781,(R (R Z4853 u8 8) u72 72),Z781,Z781⟩,⟨Z1520,Z6572,Z1520,Z1520⟩,⟨(R Z2588 u98 98),Z7533,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5141,Z1002,Z1002⟩,⟨(R u101 Z1898 101),Z6896,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2885 56),Z7812,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4320,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1177 85),Z5661,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z2278 37),Z7054,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z684 10),(R (R Z4750 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1390 91),(R (R Z6132 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2442 44),Z7383,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R Z3311 u120 120)⟩,⟨⟨Z813,(R (R Z4876 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1586 91),Z6723,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2648 56),(R (R Z7649 u34 34) u98 98),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3979 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,(R Z5274 u36 36),Z1028,Z1028⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6940,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z541 91),Z4460,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,(R Z5774 u36 36),Z1206,Z1206⟩,⟨(R Z2350 u38 38),Z7110,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3205⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4777 u8 8) u72 72),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1422 91),Z6335,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,(R (R Z7444 u34 34) u98 98),Z2465,Z2465⟩,Z3359⟩,⟨⟨(R u65 Z866 65),(R Z4927 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1632,Z6774,Z1632,Z1632⟩,⟨Z2687,(R (R (R Z7691 u34 34) u94 94) u98 98),Z2687,Z2687⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4044 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1073 85),Z5394,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6977,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z608,(R Z4564 u36 36),Z608,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5825,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2377,Z7148,Z2377,Z2377⟩,Z3260⟩,⟨⟨Z759,(R (R Z4806 u8 8) u72 72),Z759,Z759⟩,⟨Z1504,(R (R Z6537 u34 34) u98 98),Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3420⟩,⟨⟨Z916,Z5005,Z916,Z916⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2768 56),(R (R Z7742 u34 34) u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R Z5019 u36 36),Z924,Z924⟩,⟨(R Z1788 u36 36),(R (R Z6839 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2798,(R (R Z7754 u34 34) u98 98),Z2798,Z2798⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4080,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,Z5431,Z1095,Z1095⟩,⟨(R u44 Z2175 44),(R Z6986 u94 94),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4612,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5992 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,(R (R Z7297 u34 34) u98 98),Z2382,Z2382⟩,Z3268⟩,⟨⟨Z765,(R (R Z4826 u8 8) u72 72),Z765,Z765⟩,⟨Z1509,(R (R Z6547 u34 34) u98 98),Z1509,Z1509⟩,⟨Z2554,(R (R (R Z7512 u34 34) u94 94) u98 98),Z2554,Z2554⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z959,Z5089,Z959,Z959⟩,⟨(R (R Z1866 u98 98) u108 108),Z6873,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2872 56),Z7786,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4196,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1131 85),Z5592,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2233 44),Z7011,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3105⟩,⟨⟨Z673,(R (R Z4733 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1378 91),Z6085,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2430 u103 103),(R (R Z7354 u34 34) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u56 Z3284 56)⟩,⟨⟨Z796,(R (R (R Z4860 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨(R u27 Z1554 27),Z6618,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,Z7554,Z2594,Z2594⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1012,Z5163,Z1012,Z1012⟩,⟨(R u101 Z1939 101),Z6920,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2932 121),Z7843,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4364,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u119 Z1183 119),(R Z5716 u36 36),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z2307 101),(R (R Z7072 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨(R u10 Z689 10),(R (R Z4756 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1395 27),(R (R Z6254 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),(R (R Z7401 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z824 u72 72),(R (R Z4891 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),Z6732,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2656,Z7656,Z2656,Z2656⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z3996 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1033,Z5322,Z1033,Z1033⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R Z6948 u94 94),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z554 91),Z4488,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1219 56),Z5789,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2356,(R Z7124 u94 94),Z2356,Z2356⟩,(R Z3210 u94 94)⟩,⟨⟨Z729,(R (R Z4788 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1427 91),Z6366,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2476,(R (R Z7450 u34 34) u98 98),Z2476,Z2476⟩,Z3378⟩,⟨⟨Z896,Z4953,Z896,Z896⟩,⟨Z1650,(R (R Z6796 u34 34) u98 98),Z1650,Z1650⟩,⟨(R Z2695 u120 120),(R Z7700 u94 94),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,Z5029,Z929,Z929⟩,⟨Z1800,(R (R Z6844 u34 34) u98 98),Z1800,Z1800⟩,⟨(R (R Z2802 u117 117) u120 120),(R (R Z7759 u34 34) u98 98),(R (R Z2802 u117 117) u120 120),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4112,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,Z5441,Z1109,Z1109⟩,⟨Z2211,(R (R Z6993 u34 34) u98 98),Z2211,Z2211⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z640,Z4652,Z640,Z640⟩,⟨Z1318,Z6038,Z1318,Z1318⟩,⟨Z2403,Z7311,Z2403,Z2403⟩,(R u56 Z3272 56)⟩,⟨⟨Z773,(R (R Z4838 u8 8) u72 72),Z773,Z773⟩,⟨Z1513,(R (R Z6555 u34 34) u98 98),Z1513,Z1513⟩,⟨Z2568,(R (R Z7523 u34 34) u98 98),Z2568,Z2568⟩,Z3470⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3828,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z979 91),Z5095,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6882,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u56 Z2876 56),Z7791,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4272,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1140,Z5606,Z1140,Z1140⟩,⟨(R u44 Z2242 44),Z7023,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z677 10),(R (R Z4738 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1382 91),Z6092,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2435,(R (R Z7359 u34 34) u98 98),Z2435,Z2435⟩,Z3296⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),Z6690,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,(R Z7639 u94 94),Z2623,Z2623⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z5238,Z1018,Z1018⟩,⟨(R u37 Z1959 37),Z6926,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u10 Z481 10),Z4412,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R Z5754 u36 36),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u101 Z2316 101),Z7086,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨Z701,(R (R Z4760 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1400 27),(R (R Z6309 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2451,(R (R Z7424 u34 34) u98 98),Z2451,Z2451⟩,Z3339⟩,⟨⟨(R Z828 u72 72),Z4904,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1620,(R (R Z6738 u34 34) u98 98),Z1620,Z1620⟩,⟨(R u56 Z2665 56),Z7673,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3603⟩⟩,⟨⟨⟨Z176,(R (R (R Z4012 u8 8) u36 36) u72 72),Z176,Z176⟩,⟨Z1037,(R Z5376 u36 36),Z1037,Z1037⟩,⟨(R u121 Z2106 121),Z6955,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z560,Z4524,Z560,Z560⟩,⟨Z1232,Z5799,Z1232,Z1232⟩,⟨Z2362,(R (R Z7132 u34 34) u98 98),Z2362,Z2362⟩,(R u119 Z3239 119)⟩,⟨⟨Z750,(R (R Z4796 u8 8) u72 72),Z750,Z750⟩,⟨Z1447,(R (R (R Z6496 u34 34) u94 94) u98 98),Z1447,Z1447⟩,⟨(R Z2483 u108 108),Z7467,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3385⟩,⟨⟨Z905,Z4963,Z905,Z905⟩,⟨(R Z1654 u94 94),Z6801,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 Z2708 37),(R Z7727 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z5060,Z933,Z933⟩,⟨(R Z1813 u103 103),Z6852,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R (R Z7765 u34 34) u98 98),(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨Z293,Z4156,Z293,Z293⟩,⟨Z1113,Z5461,Z1113,Z1113⟩,⟨(R Z2220 u108 108),(R (R Z6998 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3089⟩,⟨⟨Z651,Z4676,Z651,Z651⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z6060 u94 94),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2411,Z7334,Z2411,Z2411⟩,Z3276⟩,⟨⟨Z777,(R (R Z4850 u8 8) u72 72),Z777,Z777⟩,⟨Z1517,(R (R Z6565 u34 34) u98 98),Z1517,Z1517⟩,⟨Z2580,(R (R Z7528 u34 34) u98 98),Z2580,Z2580⟩,Z3475⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3841,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z992,Z5127,Z992,Z992⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6891 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 (R Z2880 u55 55) 56),Z7808,(R u56 (R Z2880 u55 55) 56),(R u56 (R Z2880 u55 55) 56)⟩⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨(R (R Z1170 u21 21) u55 55),Z5618,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7031,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z681,(R (R Z4743 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1387 91),(R Z6126 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2439,Z7372,Z2439,Z2439⟩,Z3303⟩,⟨⟨Z807,(R (R Z4870 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1580 91),Z6719,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u119 Z2639 119),(R (R Z7646 u34 34) u98 98),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5267,Z1025,Z1025⟩,⟨(R u37 Z1971 37),(R Z6935 u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z518 27),Z4444,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,(R Z5765 u36 36),Z1202,Z1202⟩,⟨Z2325,(R Z7107 u94 94),Z2325,Z2325⟩,Z3196⟩,⟨⟨(R Z719 u74 74),(R (R Z4769 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1404 27),Z6318,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R (R (R Z7434 u34 34) u94 94) u98 98),Z2455,Z2455⟩,Z3353⟩,⟨⟨(R Z852 u21 21),Z4914,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1628,Z6747,Z1628,Z1628⟩,⟨Z2681,Z7679,Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨Z183,(R (R Z4028 u8 8) u72 72),Z183,Z183⟩,⟨Z1041,Z5383,Z1041,Z1041⟩,⟨(R u10 Z2124 10),Z6973,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4544,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5805,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2371,Z7137,Z2371,Z2371⟩,(R u119 Z3251 119)⟩,⟨⟨Z755,(R (R Z4802 u8 8) u72 72),Z755,Z755⟩,⟨Z1501,(R (R Z6534 u34 34) u98 98),Z1501,Z1501⟩,⟨(R u57 Z2490 57),Z7482,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩,⟨⟨Z910,Z4993,Z910,Z910⟩,⟨(R Z1658 u94 94),Z6823,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2758,(R (R Z7737 u34 34) u98 98),Z2758,Z2758⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z5066,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1851,Z6860,Z1851,Z1851⟩,⟨(R (R u119 (R Z2857 u103 103) 119) u120 120),Z7772,(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R u119 (R Z2857 u103 103) 119) u120 120)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4172,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z5474,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2226 44),Z7005,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3100⟩,⟨⟨(R Z669 u69 69),Z4700,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1363 27),Z6070,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2420,(R (R (R Z7343 u34 34) u94 94) u98 98),Z2420,Z2420⟩,Z3280⟩,⟨⟨Z783,(R (R Z4856 u8 8) u72 72),Z783,Z783⟩,⟨Z1523,Z6582,Z1523,Z1523⟩,⟨(R Z2590 u98 98),Z7534,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3860,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1003,Z5146,Z1003,Z1003⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z6897,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117)⟩,⟨(R u57 Z2916 57),Z7833,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4324,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5673,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z2284 37),(R Z7057 u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3155 u117 117)⟩,⟨⟨Z685,(R (R Z4751 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1391 91),Z6138,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2443,Z7384,Z2443,Z2443⟩,(R Z3312 u120 120)⟩,⟨⟨Z815,(R (R Z4883 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1590 91),Z6725,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,(R (R Z7651 u34 34) u98 98),Z2649,Z2649⟩,Z3575⟩⟩,⟨⟨⟨Z139,(R (R Z3980 u8 8) u72 72),Z139,Z139⟩,⟨Z1029,Z5277,Z1029,Z1029⟩,⟨Z2048,Z6941,Z2048,Z2048⟩,Z2946⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1208 56),(R Z5776 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2351 u38 38),Z7113,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4781 u8 8) u72 72),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u91 Z1423 91),Z6338,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,(R (R Z7445 u34 34) u98 98),Z2469,Z2469⟩,Z3372⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4930,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1640,(R (R Z6783 u34 34) u98 98),Z1640,Z1640⟩,⟨Z2688,(R (R (R Z7692 u34 34) u94 94) u98 98),Z2688,Z2688⟩,Z3642⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4048 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5400,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6978,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4584 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5854,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2378,Z7149,Z2378,Z2378⟩,Z3264⟩,⟨⟨Z760,(R (R Z4810 u8 8) u72 72),Z760,Z760⟩,⟨Z1505,(R (R Z6538 u34 34) u98 98),Z1505,Z1505⟩,⟨(R u121 Z2523 121),Z7503,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3441⟩,⟨⟨Z918,(R Z5013 u36 36),Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6830 u94 94),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,(R (R Z7743 u34 34) u98 98),Z2771,Z2771⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z5021,Z925,Z925⟩,⟨(R Z1789 u36 36),(R (R Z6840 u34 34) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2799,(R (R Z7755 u34 34) u98 98),Z2799,Z2799⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4088,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1106,Z5432,Z1106,Z1106⟩,⟨(R u44 Z2179 44),(R Z6988 u94 94),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6012,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,Z7301,Z2388,Z2388⟩,(R u56 Z3269 56)⟩,⟨⟨Z768,(R (R Z4827 u8 8) u72 72),Z768,Z768⟩,⟨Z1510,(R (R Z6550 u34 34) u98 98),Z1510,Z1510⟩,⟨Z2563,(R Z7513 u94 94),Z2563,Z2563⟩,Z3463⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),Z5090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1867 u98 98),Z6874,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2873 56),Z7787,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4204,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1133,Z5596,Z1133,Z1133⟩,⟨(R u44 Z2235 44),Z7012,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z674,(R (R Z4734 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1379 91),Z6086,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2432 u103 103),(R (R Z7356 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3291⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),Z6654,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2604,Z7557,Z2604,Z2604⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1014,Z5176,Z1014,Z1014⟩,⟨(R u101 Z1940 101),(R Z6921 u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2933 121),Z7850,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4372,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u119 Z1184 119),Z5723,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z2310 101),Z7083,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3178⟩,⟨⟨(R u10 Z690 10),(R (R Z4757 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1397 27),Z6258,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2448 44),Z7403,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3317⟩,⟨⟨(R Z825 u72 72),(R (R Z4901 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),Z6733,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2658 56),Z7662,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3598⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4000 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1034,Z5324,Z1034,Z1034⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6949 u34 34) u98 98),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z555 91),Z4512,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1222 u8 8),Z5790,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2358,(R (R Z7128 u34 34) u98 98),Z2358,Z2358⟩,Z3211⟩,⟨⟨Z733,(R (R (R Z4789 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨(R u91 Z1428 91),(R (R Z6454 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2477,(R (R Z7452 u34 34) u98 98),Z2477,Z2477⟩,Z3380⟩,⟨⟨Z898,(R Z4956 u36 36),Z898,Z898⟩,⟨Z1651,Z6797,Z1651,Z1651⟩,⟨(R Z2698 u120 120),(R Z7701 u94 94),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,Z5033,Z930,Z930⟩,⟨Z1801,(R (R Z6845 u34 34) u98 98),Z1801,Z1801⟩,⟨(R (R Z2803 u117 117) u120 120),(R (R Z7760 u34 34) u98 98),(R (R Z2803 u117 117) u120 120),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4116,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,Z5443,Z1110,Z1110⟩,⟨Z2214,(R (R Z6995 u34 34) u98 98),Z2214,Z2214⟩,Z3052⟩,⟨⟨Z643,Z4664,Z643,Z643⟩,⟨(R u10 Z1324 10),Z6040,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2404,Z7312,Z2404,Z2404⟩,(R u56 Z3273 56)⟩,⟨⟨Z774,(R (R (R Z4839 u8 8) u36 36) u72 72),Z774,Z774⟩,⟨Z1514,(R (R Z6556 u34 34) u98 98),Z1514,Z1514⟩,⟨Z2571,(R (R Z7525 u34 34) u98 98),Z2571,Z2571⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z5115,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z6886,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2877 56),Z7793,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4280,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1147 u94 94),(R Z5608 u36 36),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7026,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u10 Z678 10),(R (R Z4740 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1383 91),Z6106,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2436 44),(R (R Z7361 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3297⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),Z6713,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u119 Z2626 119),(R Z7640 u94 94),(R u119 Z2626 119),(R u119 Z2626 119)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5247,Z1019,Z1019⟩,⟨(R u37 Z1960 37),Z6927,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z482 10),Z4424,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u119 Z1193 119),(R Z5755 u36 36),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z2317 101),Z7087,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3187⟩,⟨⟨Z706,(R (R Z4762 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1401 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2452 44),Z7428,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3341⟩,⟨⟨(R Z829 u72 72),Z4908,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1621,Z6740,Z1621,Z1621⟩,⟨Z2675,Z7674,Z2675,Z2675⟩,Z3604⟩⟩,⟨⟨⟨Z177,(R (R Z4016 u8 8) u72 72),Z177,Z177⟩,⟨Z1038,(R Z5377 u36 36),Z1038,Z1038⟩,⟨(R u121 Z2109 121),Z6956,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1238,Z5800,Z1238,Z1238⟩,⟨Z2365,(R (R Z7133 u34 34) u98 98),Z2365,Z2365⟩,(R u119 Z3245 119)⟩,⟨⟨Z751,(R (R Z4799 u8 8) u72 72),Z751,Z751⟩,⟨(R Z1469 u21 21),(R Z6498 u94 94),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2484 u108 108),Z7474,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3386⟩,⟨⟨Z906,Z4980,Z906,Z906⟩,⟨(R Z1655 u94 94),(R (R Z6819 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2722 u21 21) u55 55),(R (R Z7733 u34 34) u98 98),(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5062,Z934,Z934⟩,⟨(R Z1814 u103 103),Z6853,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R Z7767 u34 34) u98 98),(R (R u119 (R Z2854 u117 117) 119) u120 120),(R (R u119 (R Z2854 u117 117) 119) u120 120)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4160,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,Z5462,Z1114,Z1114⟩,⟨(R Z2221 u108 108),(R (R Z7000 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3091⟩,⟨⟨Z654,Z4684,Z654,Z654⟩,⟨(R (R Z1356 u74 74) u94 94),(R (R Z6062 u34 34) u98 98),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2414,Z7335,Z2414,Z2414⟩,Z3277⟩,⟨⟨Z778,(R (R Z4851 u8 8) u72 72),Z778,Z778⟩,⟨Z1518,(R (R Z6567 u34 34) u98 98),Z1518,Z1518⟩,⟨Z2582,(R (R Z7530 u34 34) u98 98),Z2582,Z2582⟩,Z3486⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z5136,Z995,Z995⟩,⟨(R u101 Z1890 101),Z6893,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R Z2881 u55 55) 56),Z7809,(R u56 (R Z2881 u55 55) 56),(R u56 (R Z2881 u55 55) 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4304,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1175 85),Z5622,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7033,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z682 10),(R (R Z4748 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1388 91),(R (R Z6130 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2440 44),Z7373,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3306⟩,⟨⟨Z809,(R (R Z4873 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z6720 u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2644,(R (R Z7647 u34 34) u98 98),Z2644,Z2644⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1026,(R Z5269 u36 36),Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R Z6936 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z522 27),Z4448,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1203,(R Z5766 u36 36),Z1203,Z1203⟩,⟨Z2329,(R (R Z7108 u34 34) u98 98),Z2329,Z2329⟩,Z3198⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4771 u8 8) u72 72),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1420,Z6332,Z1420,Z1420⟩,⟨Z2463,(R Z7438 u94 94),Z2463,Z2463⟩,Z3355⟩,⟨⟨(R u65 Z859 65),Z4924,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1630,(R (R Z6769 u34 34) u98 98),Z1630,Z1630⟩,⟨Z2682,(R (R (R Z7688 u34 34) u94 94) u98 98),Z2682,Z2682⟩,Z3618⟩⟩,⟨⟨⟨Z187,(R (R Z4032 u8 8) u72 72),Z187,Z187⟩,⟨(R u85 Z1069 85),Z5387,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6974,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u44 Z583 44),Z4548,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5814,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2374,Z7140,Z2374,Z2374⟩,(R u119 Z3252 119)⟩,⟨⟨Z757,(R (R (R Z4803 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨Z1502,(R (R Z6535 u34 34) u98 98),Z1502,Z1502⟩,⟨(R u57 Z2499 57),Z7485,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3417⟩,⟨⟨Z911,(R Z5002 u36 36),Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6824,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2764 56),(R (R Z7738 u34 34) u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z5070,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1854,Z6869,Z1854,Z1854⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),Z7775,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩⟩,⟨⟨(R Z298 u69 69),Z4180,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1125 85),Z5478,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 Z2227 44),Z7006,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z670 u69 69),Z4704,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1364 27),Z6072,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2424,(R Z7347 u94 94),Z2424,Z2424⟩,(R u56 Z3281 56)⟩,⟨⟨Z784,(R (R Z4857 u8 8) u72 72),Z784,Z784⟩,⟨Z1524,Z6588,Z1524,Z1524⟩,⟨(R Z2591 u98 98),Z7541,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1005,(R Z5148 u36 36),Z1005,Z1005⟩,⟨(R u101 Z1933 101),Z6898,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2929 57),Z7836,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,Z5677,Z1180,Z1180⟩,⟨(R u37 Z2285 37),(R (R Z7058 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3158⟩,⟨⟨Z686,(R (R Z4752 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1392 91),Z6146,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2444,Z7388,Z2444,Z2444⟩,Z3313⟩,⟨⟨Z816,(R (R Z4886 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1591 91),Z6726,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,Z7652,Z2651,Z2651⟩,Z3579⟩⟩,⟨⟨⟨Z141,(R (R Z3984 u8 8) u72 72),Z141,Z141⟩,⟨Z1030,Z5278,Z1030,Z1030⟩,⟨(R (R Z2058 u103 103) u120 120),Z6942,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z546 91),Z4468,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1210 56),(R Z5780 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2353 u38 38),Z7114,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3207 u94 94)⟩,⟨⟨Z724,(R (R Z4782 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1424 91),(R Z6358 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2470,(R (R Z7447 u34 34) u98 98),Z2470,Z2470⟩,Z3373⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4935,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1641,Z6788,Z1641,Z1641⟩,⟨Z2689,(R (R (R Z7693 u34 34) u94 94) u98 98),Z2689,Z2689⟩,Z3644⟩⟩,⟨⟨⟨Z191,Z4052,Z191,Z191⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5403,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6979,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4592,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5956,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2379,Z7167,Z2379,Z2379⟩,Z3265⟩,⟨⟨Z761,(R (R Z4811 u8 8) u72 72),Z761,Z761⟩,⟨Z1506,(R (R Z6539 u34 34) u98 98),Z1506,Z1506⟩,⟨(R u121 Z2529 121),Z7504,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨Z920,(R Z5014 u36 36),Z920,Z920⟩,⟨Z1765,(R Z6833 u94 94),Z1765,Z1765⟩,⟨(R Z2778 u38 38),(R (R Z7744 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z5022,Z927,Z927⟩,⟨Z1791,(R (R Z6842 u34 34) u98 98),Z1791,Z1791⟩,⟨(R (R Z2800 u117 117) u120 120),(R (R Z7756 u34 34) u98 98),(R (R Z2800 u117 117) u120 120),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4096,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1107,Z5434,Z1107,Z1107⟩,⟨Z2207,(R Z6989 u94 94),Z2207,Z2207⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z619,Z4620,Z619,Z619⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6018,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,Z7303,Z2389,Z2389⟩,Z3270⟩,⟨⟨Z771,(R (R (R Z4828 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨Z1511,(R (R Z6553 u34 34) u98 98),Z1511,Z1511⟩,⟨(R Z2564 u34 34),(R Z7519 u94 94),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3465⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨(R u91 Z971 91),Z5091,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6875,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u56 Z2874 56),Z7788,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z324 u8 8),Z4220,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1134,Z5599,Z1134,Z1134⟩,⟨(R u44 Z2236 44),Z7015,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3110 57)⟩,⟨⟨Z675,(R (R Z4735 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1380 91),Z6088,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2433 u103 103),(R (R Z7357 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3293⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1559 27),Z6658,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2616 u55 55),Z7558,(R Z2616 u55 55),(R Z2616 u55 55)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1015,Z5180,Z1015,Z1015⟩,⟨(R u101 Z1941 101),(R (R Z6922 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z478 10),Z4380,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5725,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u101 Z2311 101),(R Z7084 u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3179⟩,⟨⟨Z691,(R (R (R Z4758 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨(R u27 Z1398 27),Z6262,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,Z7406,Z2449,Z2449⟩,Z3319⟩,⟨⟨Z826,(R (R Z4902 u8 8) u72 72),Z826,Z826⟩,⟨Z1606,Z6734,Z1606,Z1606⟩,⟨(R u56 Z2660 56),Z7663,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4004 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1035,(R Z5373 u36 36),Z1035,Z1035⟩,⟨(R u121 Z2093 121),Z6951,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z557 91),(R Z4516 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z5793,Z1228,Z1228⟩,⟨Z2359,(R (R Z7129 u34 34) u98 98),Z2359,Z2359⟩,(R Z3233 u55 55)⟩,⟨⟨Z739,(R (R Z4792 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1429 91),(R (R Z6456 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2481,Z7453,Z2481,Z2481⟩,Z3382⟩,⟨⟨Z901,Z4957,Z901,Z901⟩,⟨Z1652,Z6798,Z1652,Z1652⟩,⟨(R Z2699 u120 120),(R Z7719 u94 94),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,Z5035,Z931,Z931⟩,⟨Z1811,(R (R Z6847 u34 34) u98 98),Z1811,Z1811⟩,⟨(R Z2804 u117 117),(R (R Z7762 u34 34) u98 98),(R Z2804 u117 117),(R Z2804 u117 117)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4140,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,Z5452,Z1111,Z1111⟩,⟨(R Z2217 u108 108),(R (R Z6996 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u44 Z3069 44)⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨Z1329,Z6046,Z1329,Z1329⟩,⟨Z2406,Z7315,Z2406,Z2406⟩,Z3274⟩,⟨⟨Z775,(R (R Z4847 u8 8) u72 72),Z775,Z775⟩,⟨Z1515,(R (R Z6558 u34 34) u98 98),Z1515,Z1515⟩,⟨Z2574,(R (R Z7526 u34 34) u98 98),Z2574,Z2574⟩,Z3472⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3830,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z985,Z5116,Z985,Z985⟩,⟨(R u37 Z1881 37),Z6887,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u56 Z2878 56),Z7803,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4288,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1148,(R Z5609 u36 36),Z1148,Z1148⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7027,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z679,(R (R (R Z4741 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨(R u91 Z1384 91),Z6114,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2437,Z7362,Z2437,Z2437⟩,Z3300⟩,⟨⟨Z804,(R (R (R Z4867 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨(R u27 Z1570 27),Z6715,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u119 Z2627 119),(R (R Z7643 u34 34) u98 98),(R u119 Z2627 119),(R u119 Z2627 119)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z5261,Z1021,Z1021⟩,⟨(R u37 Z1962 37),Z6928,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z484 10),Z4428,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u119 Z1194 119),(R Z5758 u36 36),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z2320 101),Z7089,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨Z712,(R (R Z4765 u8 8) u72 72),Z712,Z712⟩,⟨(R u27 Z1402 27),(R (R Z6311 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2453 44),Z7429,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3351⟩,⟨⟨Z830,Z4910,Z830,Z830⟩,⟨Z1622,Z6743,Z1622,Z1622⟩,⟨Z2676,Z7675,Z2676,Z2676⟩,Z3613⟩⟩,⟨⟨⟨Z181,(R (R Z4020 u8 8) u72 72),Z181,Z181⟩,⟨Z1039,(R Z5379 u36 36),Z1039,Z1039⟩,⟨Z2112,(R Z6971 u94 94),Z2112,Z2112⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z576 10),Z4532,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1249 u120 120),Z5801,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2367,(R (R Z7134 u34 34) u98 98),Z2367,Z2367⟩,(R u119 Z3246 119)⟩,⟨⟨Z752,(R (R Z4800 u8 8) u72 72),Z752,Z752⟩,⟨(R u85 Z1493 85),(R Z6518 u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2486 u108 108),Z7475,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3390⟩,⟨⟨Z908,(R Z4981 u36 36),Z908,Z908⟩,⟨(R Z1656 u94 94),Z6820,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2753,(R (R Z7735 u34 34) u98 98),Z2753,Z2753⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5064,Z935,Z935⟩,⟨(R Z1817 u103 103),Z6858,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),Z7770,(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4164,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1115,(R Z5464 u36 36),Z1115,Z1115⟩,⟨Z2222,Z7001,Z2222,Z2222⟩,Z3096⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨(R Z1357 u74 74),(R (R Z6064 u34 34) u98 98),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2415,Z7339,Z2415,Z2415⟩,(R u56 Z3278 56)⟩,⟨⟨Z780,(R (R Z4852 u8 8) u72 72),Z780,Z780⟩,⟨Z1519,Z6570,Z1519,Z1519⟩,⟨Z2585,Z7531,Z2585,Z2585⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z5139,Z1001,Z1001⟩,⟨(R u101 Z1891 101),Z6895,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R Z2884 u55 55) 56),Z7811,(R u56 (R Z2884 u55 55) 56),(R u56 (R Z2884 u55 55) 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4308,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1176 85),Z5641,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2276,Z7035,Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z683 10),(R (R Z4749 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1389 91),(R (R Z6131 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2441 44),Z7374,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3309⟩,⟨⟨Z810,(R (R Z4874 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1585 91),(R (R Z6721 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2647,(R (R Z7648 u34 34) u98 98),Z2647,Z2647⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3976 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1027,(R Z5270 u36 36),Z1027,Z1027⟩,⟨Z2011,Z6938,Z2011,Z2011⟩,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z531 27),Z4452,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u56 Z1205 56),(R Z5771 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2341,Z7109,Z2341,Z2341⟩,Z3201⟩,⟨⟨(R Z721 u94 94),(R (R Z4776 u8 8) u72 72),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1421 91),Z6333,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,(R Z7440 u94 94),Z2464,Z2464⟩,Z3357⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4926,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1631,Z6770,Z1631,Z1631⟩,⟨Z2683,(R (R (R Z7689 u34 34) u94 94) u98 98),Z2683,Z2683⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4040 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1070 85),Z5390,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6976,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z596,Z4552,Z596,Z596⟩,⟨(R (R Z1253 u72 72) u120 120),Z5820,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2376,Z7147,Z2376,Z2376⟩,(R u119 Z3257 119)⟩,⟨⟨Z758,(R (R Z4804 u8 8) u72 72),Z758,Z758⟩,⟨Z1503,(R (R Z6536 u34 34) u98 98),Z1503,Z1503⟩,⟨(R u57 Z2503 57),(R Z7501 u94 94),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3418⟩,⟨⟨Z913,Z5003,Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6825,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2766 56),(R (R Z7740 u34 34) u98 98),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z951 27),Z5082,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1863,Z6870,Z1863,Z1863⟩,⟨(R u56 Z2870 56),Z7783,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨(R u85 Z1127 85),Z5507,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2229 44),Z7008,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨(R u27 Z1371 27),Z6082,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2427,(R Z7349 u94 94),Z2427,Z2427⟩,(R u56 Z3282 56)⟩,⟨⟨Z787,(R (R Z4858 u8 8) u72 72),Z787,Z787⟩,⟨Z1525,Z6590,Z1525,Z1525⟩,⟨(R Z2592 u98 98),Z7543,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5157,Z1008,Z1008⟩,⟨(R u101 Z1934 101),Z6900,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2930 121),Z7837,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4348,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u119 Z1181 119),(R Z5708 u36 36),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z2291 37),Z7059,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3172⟩,⟨⟨Z687,(R (R Z4753 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1393 91),Z6150,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,Z7392,Z2445,Z2445⟩,(R Z3314 u120 120)⟩,⟨⟨Z819,(R (R Z4887 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1592 91),Z6727,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2652 56),Z7654,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3586⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3988 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1031,Z5283,Z1031,Z1031⟩,⟨(R (R Z2059 u72 72) u103 103),Z6945,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1214 56),(R Z5786 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2354 u38 38),Z7115,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3208 u94 94)⟩,⟨⟨Z726,(R (R Z4784 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1425 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,(R (R Z7448 u34 34) u98 98),Z2471,Z2471⟩,Z3375⟩,⟨⟨Z883,Z4937,Z883,Z883⟩,⟨Z1642,Z6790,Z1642,Z1642⟩,⟨Z2693,(R (R (R Z7694 u34 34) u94 94) u98 98),Z2693,Z2693⟩,Z3645⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4060,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5405,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z6982 u34 34) u94 94) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4595,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5986 u94 94),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2380,Z7169,Z2380,Z2380⟩,(R u56 Z3266 56)⟩,⟨⟨Z763,(R (R Z4815 u8 8) u72 72),Z763,Z763⟩,⟨Z1507,(R (R Z6540 u34 34) u98 98),Z1507,Z1507⟩,⟨(R Z2537 u117 117),Z7506,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3445⟩,⟨⟨Z921,(R Z5015 u36 36),Z921,Z921⟩,⟨(R Z1786 u36 36),(R Z6834 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2796,(R (R Z7745 u34 34) u98 98),Z2796,Z2796⟩,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30764 ok30764)
