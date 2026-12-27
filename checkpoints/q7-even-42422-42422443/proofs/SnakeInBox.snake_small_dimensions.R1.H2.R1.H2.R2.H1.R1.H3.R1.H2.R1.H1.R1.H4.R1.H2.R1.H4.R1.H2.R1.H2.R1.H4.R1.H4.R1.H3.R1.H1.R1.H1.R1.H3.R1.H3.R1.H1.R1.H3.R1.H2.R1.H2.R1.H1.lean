import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 8191345250811324891172) (lf 57349)) (node (lf 12483674274) (lf 8412724187497681911832) (lf 12483674274) (lf 12483674274)) (node (lf 14698586323) (lf 846751500763291656) (lf 14698586323) (lf 14698586323)) (node (lf 7584194665) (lf 130851279847436) (lf 7584194665) (lf 7584194665))) (node (node (lf 13490135177) (lf 1035935126880305176) (lf 9445804944504986124382) (lf 13490135177)) (node (lf 1098981675520925874) (lf 9150611967044938924060) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057693) (lf 13288128563) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 103363622961166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 120409073885339) (lf 878304193998700596) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311925) (lf 1035920280788975656) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 1112516664463523908) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 15972810784) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1368227) (lf 1135033563021803622) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 1144030867007455316) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282160193960349040680) (lf 738665108095631368) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326235) (lf 8781541976481743814682) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3309929) (lf 8707854098070271393852) (lf 1335431)) (node (lf 15906218125) (lf 900806797361922076) (lf 15906218125) (lf 15906218125)) (node (lf 120960574963908) (lf 1071931486091722760) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056439) (lf 1062926485121400844) (lf 2056439) (lf 2056439))) (node (node (lf 9961448981879698046982) (lf 1116999920441557020) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1368215) (lf 774706004842872862) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 17181335680) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 999877188910317582) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51131384602653) (lf 1116999922454822970) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665309) (lf 1144024268058640428) (lf 103916399665309) (lf 103916399665309)) (node (lf 128108474425541) (lf 1112516666074136668) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926621089857) (lf 129754989428796) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 95119098552453) (lf 9150287705672744402968) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 1144040762612105318) (lf 117111478853765) (lf 117111478853765)) (node (lf 1117020815994978472) (lf 7305757404690416893960) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3326257) (lf 1062939679260966944) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 8707908145663846449220) (lf 11074117765)) (node (lf 4362461229) (lf 9297915703657241051164) (lf 4362461229) (lf 4362461229)) (node (lf 8120885333) (lf 1044933529236733964) (lf 8120885333) (lf 8120885333)) (node (lf 8389566549) (lf 8781496932788888633356) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 109964250382376) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1026907583976079390) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 135802839924768) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719069) (lf 8707745986390446866446) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52229017165839) (lf 126457260564582) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697964) (lf 1008901981559586862) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8707908163813707907236) (lf 8781280757807751200776) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 1157564759124410560) (lf 122060555403356) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 11745435815) (lf 9150341748868272947224) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 1117010363386036310) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127590573) (lf 9445624753240890982408) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375425) (lf 990900775847247904) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 8781695123058330501190) (lf 11208351879)) (node (lf 483379) (lf 9150449837458353291292) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 999897533097164814) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 8707854071681992327180) (lf 1040503) (lf 1040503))) (node (node (lf 2214797321) (lf 954870334929666092) (lf 2214797321) (lf 2214797321)) (node (lf 12819325083) (lf 1117002670025932840) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 882803944261713956) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023726687) (lf 107762474844186) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53328528793629) (lf 1117010368419266646) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325103) (lf 8265096213702441074752) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 107761266884616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326217) (lf 882790193923620890) (lf 3326217) (lf 3326217))) (node (node (lf 128105521160357) (lf 9371810764144247308312) (lf 128105521160357) (lf 128105521160357)) (node (lf 876623) (lf 1144052852273938544) (lf 876623) (lf 876623)) (node (lf 110620845065368920025317422) (lf 78074720927756) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342663) (lf 1071984262045827104) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3277151) (lf 8707863092075386617892) (lf 548869)) (node (lf 7315234853) (lf 9298167903037351002136) (lf 7315234853) (lf 7315234853)) (node (lf 14698569875) (lf 1112497968739041288) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 7305604284502109274124) (lf 1007733) (lf 1007733))) (node (node (lf 122891) (lf 878294296783290396) (lf 122891) (lf 122891)) (node (lf 93696104730989123072213014) (lf 1116978477548830748) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 14765416540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615723) (lf 122055320911886) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983952629915) (lf 1008913530995081268) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538661785629) (lf 9298275998224501112872) (lf 33538661785629) (lf 33538661785629)) (node (lf 59930162520133) (lf 1112519962998456388) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808609) (lf 108862657576996) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528357437477) (lf 139651063988336) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 1117010368754810966) (lf 565315) (lf 565315)) (node (lf 128108608659625) (lf 990866690986475528) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277089) (lf 8707854079378573721626) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3244397) (lf 8560181070686570725444) (lf 1597603)) (node (lf 130304812884109) (lf 711654510547943452) (lf 130304812884109) (lf 130304812884109)) (node (lf 134155184283844) (lf 12013633548) (lf 134155184283844) (lf 134155184283844)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044522893318) (lf 878307491057238046) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 7084387480700872769566) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 806234503587856410) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419804) (lf 7231862345302922264590) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730843) (lf 963877535526600768) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 963864885774172204) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081112293) (lf 1153057310265835630) (lf 134706081112293) (lf 134706081112293)) (node (lf 116061638510494949099438144) (lf 120959433146436) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 125906229502117) (lf 8264852997332330070040) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 1135043458961997944) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941613) (lf 8781496930589865377800) (lf 1941613) (lf 1941613)) (node (lf 3506485) (lf 891816085010481184) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3408249) (lf 9445795923012080205892) (lf 1105927)) (node (lf 7583834159) (lf 7084324429206577840156) (lf 7583834159) (lf 7583834159)) (node (lf 8120885273) (lf 1071955127001006092) (lf 8120885273) (lf 8120885273)) (node (lf 7852433461) (lf 8560172032700990390284) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 1026927928699289640) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 9371720700947792756776) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 120954265763872) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224522429) (lf 8560181040999756775438) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87421577519247) (lf 139651400097918) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 7084387492795500675124) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 6051171642093026263048) (lf 1892455) (lf 1892455)) (node (lf 1157563659344150720) (lf 140752253354076) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 15503581351) (lf 8264916047727113371672) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 1117015860944175200) (lf 13490512069) (lf 13490512069)) (node (lf 138554371768492) (lf 8781641045777941495816) (lf 138554371768492) (lf 138554371768492)) (node (lf 3547567) (lf 1071965570347876384) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 8560289170271767347292) (lf 7305658333200028598407)) (node (lf 1532083) (lf 1144024266984898588) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 1153057303823384590) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 8707863078881247084556) (lf 2089207) (lf 2089207))) (node (node (lf 10268885128) (lf 107213927350316) (lf 10268885128) (lf 10268885128)) (node (lf 35738222026805) (lf 9150539916047970631720) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 1153019921904435236) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634616894) (lf 127553684439066) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 35736342732825) (lf 1035951072684589152) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841)) (node (lf 3260685) (lf 7305649328194964455450) (lf 3260685) (lf 3260685))) (node (node (lf 1044936279962468516) (lf 109961364242456) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1786050) (lf 806221308240166920) (lf 1786050) (lf 1786050)) (node (lf 17047609574) (lf 8190993956846249820172) (lf 17047609574) (lf 17047609574)) (node (lf 3260747) (lf 1153052355081388064) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 9445804912619148918820) (lf 286739)) (node (lf 33538124849165) (lf 9150611964845915668504) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933445) (lf 999897532694511624) (lf 5704933445) (lf 5704933445)) (node (lf 811091) (lf 9445426597056309575692) (lf 811091) (lf 811091))) (node (node (lf 1206988890263601156) (lf 878307490923020316) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515671) (lf 6420223629252828135454) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 15570722920) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 140747018862606) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888236557) (lf 1116999922052169780) (lf 18143888236557) (lf 18143888236557)) (node (lf 95509714830349899919687724) (lf 7084360466799689891884) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 64328745918533) (lf 990900777659367494) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023611969) (lf 129753378816036) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88255274414894044227608610) (lf 5829873772398985314328) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 1135030264822464608) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 1152996279987732488) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309861) (lf 9445795899922336022554) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 8191345268403510935620) (lf 2483101701)) (node (lf 11745419407) (lf 6420223628153316507676) (lf 11745419407) (lf 11745419407)) (node (lf 122609976631495) (lf 806234502648332300) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 8707601870102859120652) (lf 1728691) (lf 1728691))) (node (node (lf 9597722761) (lf 107212987826206) (lf 9597722761) (lf 9597722761)) (node (lf 8120639541) (lf 9298023791147809767454) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 90163376324640) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792886373586534460) (lf 9445471634152094990350) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120958896808090) (lf 107215269527616) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115557073053) (lf 9371954890327439704108) (lf 106115557073053) (lf 106115557073053)) (node (lf 134705812644005) (lf 6051162634893771505672) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358969569) (lf 130855037943876) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8412490009117514285188) (lf 7084306412609045069848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 9150548947436481200212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722662957) (lf 8560172030501967134728) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473719) (lf 1071960072789655584) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1543626759) (lf 3539321) (lf 8707854103567829532742) (lf 1543626759)) (node (lf 7583834153) (lf 7822203199355556839452) (lf 7583834153) (lf 7583834153)) (node (lf 8120967193) (lf 9529876494) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 8117459182130410602508) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 837761897184313384) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 127555362160672) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139104127525053) (lf 9445723835731228196878) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592719) (lf 1035944475614822484) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 109963645943866) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 8117206978352254140424) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 140752387571806) (lf 3318163) (lf 3318163))) (node (node (lf 3825541157) (lf 8264925054926368129048) (lf 3825541157) (lf 3825541157)) (node (lf 13490512009) (lf 9372063005305799114848) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574823) (lf 8781650052977196253192) (lf 69826572574823) (lf 69826572574823)) (node (lf 3260741) (lf 1062970465587003424) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188972292462395396) (lf 878288798956634136) (lf 8707908158857985982556) (lf 1188972292462395396)) (node (lf 93091568025198314593337380) (lf 8265105201110486532124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070875) (lf 974880) (lf 14967070875) (lf 14967070875)) (node (lf 8658034793) (lf 8781695091172493295628) (lf 8658034793) (lf 8658034793))) (node (node (lf 12349284488) (lf 878300895061114926) (lf 12349284488) (lf 12349284488)) (node (lf 33539064504365) (lf 8412724196293774934056) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 990895284127760444) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 11006148640) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756950164884652056) (lf 1144037463741677664) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362575905) (lf 1116998268758130752) (lf 4362575905) (lf 4362575905)) (node (lf 66528037642343) (lf 693629111553441800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211535) (lf 7231970438291049119770) (lf 3211535) (lf 3211535))) (node (node (lf 1044936279962452104) (lf 7896161310237346398232) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630382) (lf 90169349013516) (lf 139654017630382) (lf 139654017630382)) (node (lf 3424599) (lf 7305793448880598712356) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 9445615774628938547260) (lf 1204357)) (node (lf 11611185293) (lf 1134990677303492632) (lf 11611185293) (lf 11611185293)) (node (lf 12544308438262509879364) (lf 1112516660436992008) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056437) (lf 891789696731185164) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 1008913529384468508) (lf 11610988677) (lf 11610988677)) (node (lf 1466519) (lf 756691606333358110) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 16577822828) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 846754799298019342) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 109964250529850) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 9150449846254446313516) (lf 106115557187757) (lf 106115557187757)) (node (lf 107598382910851810972958756) (lf 1153030368271532102) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889525345) (lf 108864268189756) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 95119098552483) (lf 7822122132363240767512) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459212463387459588) (lf 1117018065336205412) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117020816129425608) (lf 8191093033839028895752) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178801) (lf 891802890870751264) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 9445723865418042146884) (lf 4630814725)) (node (lf 16040452239) (lf 8412471988117571960860) (lf 16040452239) (lf 16040452239)) (node (lf 1108003719927611542) (lf 891811141905858572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 7305757406889440149516) (lf 8121131109) (lf 8121131109))) (node (node (lf 9530605704) (lf 878296496611885096) (lf 9530605704) (lf 9530605704)) (node (lf 8120639529) (lf 1144024267119116318) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 135802302988320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180253) (lf 8560136005003482988558) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18144022454287) (lf 116561655914580) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 900825490267832366) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497435301) (lf 8117197971152999383048) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751809) (lf 127556637229126) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154452519) (lf 8264898033328603856920) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 9298185950421209350228) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429734148749317144620) (lf 8191246156226359771144) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195197) (lf 1044942872669356064) (lf 3195197) (lf 3195197)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 8707863110767084290118) (lf 10134560903)) (node (lf 1369155863667130408) (lf 7084387479601361141788) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1549304248956272664) (lf 846775145766289422) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547861) (lf 8781541968785162420236) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 878300894926897196) (lf 14429642887) (lf 14429642887)) (node (lf 12819341499) (lf 9371810772940340330536) (lf 12819341499) (lf 12819341499)) (node (lf 1144036915530088606) (lf 135805524607008) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872513899808129212) (lf 9445795893325266255886) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459918) (lf 1008923977362178134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 109964048597056) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 84671522357256) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211529) (lf 130857722298476) (lf 3211529) (lf 3211529))) (node (node (lf 7046766601) (lf 900825488791437336) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 1117018059967430756) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438324271) (lf 9445777875628221857800) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211591) (lf 1062971565098647584) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92919001325703) (lf 954870333587488792) (lf 9445804943405474496604) (lf 92919001325703)) (node (lf 134702591025317) (lf 1008892085954936860) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 13153894451) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 9445804899425009385484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897477251082) (lf 1035935128356700206) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570860077) (lf 9371954888128416448552) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 1112497972765573188) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 14764703776) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241696) (lf 9372062987713613070400) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227497) (lf 7305604282303086018568) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326223) (lf 8117450182627737239578) (lf 3326223) (lf 3326223))) (node (node (lf 102266259734690) (lf 9150539907251877609496) (lf 102266259734690) (lf 102266259734690)) (node (lf 1835208) (lf 98415417753608) (lf 1835208) (lf 1835208)) (node (lf 70926084202601) (lf 120955675049996) (lf 70926084202601) (lf 70926084202601)) (node (lf 3195229) (lf 8781532974780047196196) (lf 3195229) (lf 3195229)))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 8707854084876131860516) (lf 90117)) (node (lf 1417261) (lf 8486511163792654336024) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 846775145363636232) (lf 14295916691) (lf 14295916691)) (node (lf 8657969261) (lf 140746884644876) (lf 8657969261) (lf 8657969261))) (node (node (lf 13490266249) (lf 107212585173016) (lf 8781713156148537688168) (lf 13490266249)) (node (lf 1098979476296319140) (lf 9298185919634883772444) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718556701) (lf 13289021510) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 107761669537806) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 120409073901723) (lf 878307492533633076) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221912093) (lf 9150620980841263448104) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 1062957276212330564) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 17180917792) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1859747) (lf 1144040762276560998) (lf 1859747) (lf 1859747)) (node (lf 140750441922744) (lf 1008923977697722454) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605860028456) (lf 846751500763136008) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440927) (lf 9445624763136495632410) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597575) (lf 3342697) (lf 8781641074365243818044) (lf 1597575)) (node (lf 103915460010125) (lf 7822131141761518780444) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 1112519958971924488) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 1152998479010988044) (lf 2023635) (lf 2023635))) (node (node (lf 9961593097067773902854) (lf 1135014318951071772) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023591) (lf 9371720695450234617886) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 17180917879) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492541) (lf 1044913185855111182) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569869) (lf 1144021520219095098) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 8265096202707324796972) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681093) (lf 1062970470351863900) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926620958785) (lf 130854501072956) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125905692598437) (lf 9297861658262689251352) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571875973) (lf 136352864600176) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 8117414143935113560072) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 1071946878649925664) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 8781695121958818873412) (lf 13221601413)) (node (lf 7583686701) (lf 9371702679952213475356) (lf 7583686701) (lf 7583686701)) (node (lf 5839167513) (lf 1112516660705427468) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 7305793435686459179020) (lf 8389566517) (lf 8389566517))) (node (node (lf 945853788618670227) (lf 954870334661230632) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622837) (lf 1116979577060458526) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 108863664209952) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719037) (lf 9445615749340171108366) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52228882915343) (lf 13423370352) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 9150593962542034059310) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003056068993060733092) (lf 9445363544462503018504) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9482770506747171569856) (lf 127558113624156) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11342766215) (lf 9371702677753190219800) (lf 11342766215) (lf 11342766215)) (node (lf 1035937878814244998) (lf 1144031961552912470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16913375460) (lf 8191345235418162102280) (lf 16913375460) (lf 16913375460)) (node (lf 3408193) (lf 999907975236206624) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 9445777909713082318918) (lf 13355835527)) (node (lf 417827) (lf 9371810766343270563868) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 1044933529370951694) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8781641047976964751372) (lf 974951) (lf 974951))) (node (node (lf 3825475609) (lf 1008913530458210348) (lf 3825475609) (lf 3825475609)) (node (lf 16845856923) (lf 1144024267790204968) (lf 16845856923) (lf 16845856923)) (node (lf 8657838175) (lf 1112496871106445348) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726655) (lf 108861986488346) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 35736342749209) (lf 1135024766928781398) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 963875880890449984) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 108860778528776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178765) (lf 1044919782924877850) (lf 3178765) (lf 3178765))) (node (node (lf 128104447385737) (lf 954873082366558232) (lf 128104447385737) (lf 128104447385737)) (node (lf 876635) (lf 9372081032898448162936) (lf 876635) (lf 876635)) (node (lf 110621361578709332567638062) (lf 6051171644292049518604) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3162443) (lf 1153049056546455584) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8781650068370359042084) (lf 155655)) (node (lf 4094009357) (lf 9371954879332323426328) (lf 4094009357) (lf 4094009357)) (node (lf 8043744303020015894674) (lf 990866690986631176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 8191048000041778364428) (lf 958563) (lf 958563))) (node (node (lf 221195) (lf 878297595318222876) (lf 221195) (lf 221195)) (node (lf 1515699) (lf 1134992876326748188) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 14898937907) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615675) (lf 127552879132686) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983818403986) (lf 1026927929504596020) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430971973) (lf 1153029268759904324) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808577) (lf 120957285662756) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 1144031966519083094) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 999873890375434248) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293473) (lf 9445723842328297963546) (lf 3293473) (lf 3293473)))) (node (node (node (lf 873787397950718084) (lf 3260781) (lf 8707755023276515573828) (lf 873787397950718084)) (node (lf 1062952877763625100) (lf 9150296715071022415900) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 16577036300) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8117306059743079727116) (lf 2056371) (lf 2056371))) (node (node (lf 11745222791) (lf 109964250300446) (lf 11745222791) (lf 11745222791)) (node (lf 4362543157) (lf 7896071241543333707806) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232471708) (lf 1112479278249050138) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 7305649321597894688782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 1008913531800387648) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 9371909854331165917228) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132933) (lf 76974940848136) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304359002361) (lf 122058944790596) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229436549) (lf 711652311524687896) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 1144050658216755320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930667) (lf 7305793433487435923464) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522869) (lf 990895278289027104) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 9445804930211334963268) (lf 1006706695)) (node (lf 4362444841) (lf 900814493943431196) (lf 4362444841) (lf 4362444841)) (node (lf 8120967253) (lf 1112519959240359948) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 8707745985290935238668) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 1035935127954047016) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 900815594260381736) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 135804450734112) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527069) (lf 9445624756539425865742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014032031887) (lf 963886881576763476) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 109963243290676) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 6936615357632695353352) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 127558247841886) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 8486276976612030644248) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 1135030259722092640) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554371768492) (lf 9445723832432693313544) (lf 138554371768492) (lf 138554371768492)) (node (lf 3178821) (lf 1153030364848504864) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3277185) (lf 8707863122861712195676) (lf 1122313)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 10335182874) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 8781650055176219508748) (lf 2023655) (lf 2023655))) (node (node (lf 12349284502) (lf 1116999921515298860) (lf 12349284502) (lf 12349284502)) (node (lf 35738222026797) (lf 9298113868637915480104) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321697) (lf 1153057305299779620) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985967) (lf 129752707727386) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53330676293661) (lf 123158389456992) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 129751499767816) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293453) (lf 8117306067439661121562) (lf 3293453) (lf 3293453))) (node (node (lf 1044928033423917192) (lf 1117002668952191000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6375989319) (lf 1112466082901360648) (lf 6375989319) (lf 6375989319)) (node (lf 139654017630382) (lf 8559928838321111941132) (lf 139654017630382) (lf 139654017630382)) (node (lf 3293515) (lf 7231970443788607258660) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 8117450201319434911804) (lf 548883)) (node (lf 59926403915789) (lf 1035911484695953432) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820741) (lf 999873892053663752) (lf 6241820741) (lf 6241820741)) (node (lf 811059) (lf 738667307118886924) (lf 811059) (lf 811059))) (node (node (lf 1206988891270258698) (lf 109964250284060) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 2023609) (lf 7084306415907579953182) (lf 2023609) (lf 2023609)) (node (lf 123709890977949) (lf 16577790056) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 7231817309306648477710) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477275) (lf 1135014320561684532) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899919622172) (lf 7084387488397454164012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 59930162274341) (lf 1112510067527876678) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590897) (lf 130852890460196) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88255274378863047984037892) (lf 6346382606463792283672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 1144037464077221984) (lf 1859779) (lf 1859779)) (node (lf 136904835899561) (lf 6936714436824497684488) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 9445804907121590779930) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 8560280149878373056580) (lf 4630585349)) (node (lf 16040452263) (lf 7084306414808068325404) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1112479277309526028) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 8781388846397831544844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171597) (lf 1135014319085289502) (lf 1171597) (lf 1171597)) (node (lf 4362543145) (lf 9371810767442782191646) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 90167939727392) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768237) (lf 7231970431693979353102) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 990895282651873420) (lf 1116999922857476160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 1116987273641852972) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474179749) (lf 6936606350433440595976) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358969537) (lf 140750642741316) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8412526037914533249156) (lf 900812294651707416) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 8412724220483030745172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 8707745983091911983112) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 891820483057057824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 8781641079862801956934) (lf 2617368583)) (node (lf 1369129474180087848) (lf 783712104586002460) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1549304248956272724) (lf 12013649934) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549861) (lf 8191246158425383026700) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751533025091634) (lf 900825489865179176) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1008928926708973726) (lf 127551335628832) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872513900345131228) (lf 8560289127390813863950) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771350710796430) (lf 116561319690324) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341883) (lf 1144024268998164538) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 8559928836122088685576) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 129757942218856) (lf 3547567) (lf 3547567))) (node (node (lf 2751766537) (lf 900818891721572376) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 9372081019704308629600) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856897071) (lf 9445732839631948070920) (lf 62129856897071) (lf 62129856897071)) (node (lf 3293509) (lf 1071977664975962144) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972293469052934) (lf 878296495538143256) (lf 8781695135152958406748) (lf 1188972293469052934)) (node (lf 11363716799950966136882) (lf 963856089681149980) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569883) (lf 11006271524) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955258445950943288) (lf 9445777877827245113356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1008898683024703528) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821471) (lf 1112510066856788028) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 12616957984) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8657575997) (lf 1135012667536048192) (lf 8657575997) (lf 8657575997)) (node (lf 62129454243881) (lf 6051225685288554807304) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244303) (lf 8560136011600552755226) (lf 3244303) (lf 3244303))) (node (node (lf 11745468579) (lf 8265096191712208519192) (lf 11745468579) (lf 11745468579)) (node (lf 6375989263) (lf 16577003528) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946281) (lf 103363488743436) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227993) (lf 8117450188125295378468) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 8117459208518689669180) (lf 1335429)) (node (lf 15906218149) (lf 9298275989428408090648) (lf 15906218149) (lf 15906218149)) (node (lf 121510330785989) (lf 1062947927477813256) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 990868890009731084) (lf 2007267) (lf 2007267))) (node (node (lf 11611119757) (lf 1026927927893983260) (lf 11611119757) (lf 11611119757)) (node (lf 1564839) (lf 7084324430306089467934) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 15973376110) (lf 139103322218709) (lf 139103322218709)) (node (lf 1144052860663316666) (lf 882783596853854222) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51131384569883) (lf 1008913531397734458) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 9371810775139363586092) (lf 106115557187741) (lf 106115557187741)) (node (lf 107598678058756990325784612) (lf 1153057307581481030) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889525313) (lf 120958896275516) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125905424130211) (lf 8264843990133075312664) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221259480481796) (lf 1144039663100477540) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117020816129425576) (lf 8707601867903835865096) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211569) (lf 990882084149297184) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 8560289157077627813956) (lf 9463472261)) (node (lf 131404458745999) (lf 8486258964412544385052) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553853078) (lf 1112497969007476748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 8117414146134136815628) (lf 8121131093) (lf 8121131093))) (node (node (lf 5570256915) (lf 878300894658461736) (lf 5570256915) (lf 5570256915)) (node (lf 8120639513) (lf 963857189192777758) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186910) (lf 107756703342624) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139105067180221) (lf 8117450176030667472910) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52229017165851) (lf 117661167542358) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971869) (lf 1008916279371497518) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705543946405) (lf 8190984947447971807240) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224555201) (lf 129755660517446) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6912548903) (lf 8412471985918548705304) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 1008923971792142422) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314407980) (lf 8560181037701221892104) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277117) (lf 1062957271447273504) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 8781650087062056714310) (lf 11208302727)) (node (lf 1369155863667114024) (lf 7896071240443822080028) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1549304248956256280) (lf 1112492471583473678) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16443547829) (lf 9445624755439914237964) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 878304193461829676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685107355) (lf 1026930677478359080) (lf 12685107355) (lf 12685107355)) (node (lf 1843297) (lf 140749501890592) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 10335027226) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552427150) (lf 1026938375871692886) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 1117002671636545600) (lf 12953575599) (lf 12953575599)) (node (lf 127008828350631) (lf 9127067656) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227913) (lf 140753327095916) (lf 3227913) (lf 3227913))) (node (node (lf 89464347826474012186542088) (lf 8265006119719660945432) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15638012041) (lf 1117019159479058534) (lf 15638012041) (lf 15638012041)) (node (lf 69826438291503) (lf 8781713103371979554824) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227975) (lf 1071978764487606304) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342520453) (lf 963877532842246168) (lf 8707908159957497610334) (lf 11342520453)) (node (lf 134702859460773) (lf 9150593952646429409308) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718605853) (lf 13154803780) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 84671925010446) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85232590957988797898440714) (lf 107214061568046) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 8486529186987256873000) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181475939) (lf 999906881429028932) (lf 7181475939) (lf 7181475939)) (node (lf 9408965512754617893054) (lf 14898937888) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 1144039662764933220) (lf 11208532131) (lf 11208532131)) (node (lf 106115624304824) (lf 9372081002112122585152) (lf 106115624304824) (lf 106115624304824)) (node (lf 66527500738601) (lf 8117261021547782684680) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162395) (lf 8191237158922709663770) (lf 3162395) (lf 3162395))) (node (node (lf 11678351522) (lf 8265105198911463276568) (lf 11678351522) (lf 11678351522)) (node (lf 1728595) (lf 135798813097992) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 122055186694156) (lf 7584211049) (lf 7584211049)) (node (lf 3244381) (lf 8117459195324550135844) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 8781641061171104284708) (lf 155653)) (node (lf 4094009381) (lf 1008889886931681304) (lf 4094009381) (lf 4094009381)) (node (lf 14698602707) (lf 1112492471180820488) (lf 14698602707) (lf 14698602707)) (node (lf 8657969257) (lf 6051225687487578062860) (lf 8657969257) (lf 8657969257))) (node (node (lf 7379454317793297612932) (lf 1116999920173121560) (lf 9445795942803289505896) (lf 7379454317793297612932)) (node (lf 1098981675319574692) (lf 1035913683719208988) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12839492374438441861204) (lf 16577511494) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056315) (lf 108861181181966) (lf 2056315) (lf 2056315))) (node (node (lf 837756402579759250) (lf 109964250480692) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311917) (lf 1116985074618597416) (lf 68723839311917) (lf 68723839311917)) (node (lf 1035953273856082082) (lf 1112518863486812228) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 70927023841345) (lf 103365099356196) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1351717) (lf 136352529055856) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 1035945575461994582) (lf 140750441906360) (lf 140750441906360)) (node (lf 136904835916005) (lf 882780298318970888) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178785) (lf 8191345245313766752282) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3178861) (lf 8117459212916736180292) (lf 1335443)) (node (lf 130304812884133) (lf 7895918118056491204636) (lf 130304812884133) (lf 130304812884133)) (node (lf 134154714497220) (lf 1153019920025387016) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023603) (lf 6936714439023520940044) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105863866925062) (lf 1144021518205829148) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023575) (lf 7084333437505344225310) (lf 2023575) (lf 2023575)) (node (lf 1008927827197329564) (lf 84665818152986) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889361469) (lf 1152999578522615822) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 103914386186381) (lf 109964250579008) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 9150539918246993887276) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497681061) (lf 1153049059969204328) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926084087873) (lf 140750105870396) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 125906229469349) (lf 7084261376612771282968) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182341) (lf 138551887888496) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742819) (lf 8191201120230085984264) (lf 7315742819) (lf 7315742819)) (node (lf 3391797) (lf 1153011673150554144) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 9445777908613570691140) (lf 13221798021)) (node (lf 4362461225) (lf 6641602571436743295004) (lf 4362461225) (lf 4362461225)) (node (lf 8120967255) (lf 1062947927746248716) (lf 8120967255) (lf 8120967255)) (node (lf 7852564565) (lf 8117450174931155845132) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080579607) (lf 963877533915988008) (lf 2080579607) (lf 2080579607)) (node (lf 12953526441) (lf 7084324435803647606824) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 120952453488672) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224653533) (lf 8117459183229922230286) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882882575) (lf 136352865214584) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401632412) (lf 9298167915131978907694) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074083391570215076) (lf 78074452492296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564759124213952) (lf 129757136912476) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 15503532199) (lf 900814493674995736) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 9298185957018279116896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906668716) (lf 8560280116893024223240) (lf 15906668716) (lf 15906668716)) (node (lf 3440961) (lf 1044943972181000224) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 9445795924111591833670) (lf 13355901063)) (node (lf 417811) (lf 954873082634993692) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 1062947927880466446) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 9445723834631716569100) (lf 974935) (lf 974935))) (node (node (lf 3825410057) (lf 1026927928967725100) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029082) (lf 7896161319033439420456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 999889283538378788) (lf 6510338081) (lf 6510338081)) (node (lf 115457138711704186634747998) (lf 120956614574106) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 53328528793625) (lf 1144031966183538774) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325179) (lf 1008911877164236864) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195149) (lf 1062934181702795290) (lf 3195149) (lf 3195149))) (node (node (lf 128105521160329) (lf 963880281621315608) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328519692063621130) (lf 135800021213210) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361578709332299202606) (lf 7231763265011608305676) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3195211) (lf 1071986461069115424) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286727) (lf 3342687) (lf 8781713118765142343716) (lf 286727)) (node (lf 7315365933) (lf 8486529178191163850776) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 990866692798906376) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 8559982881516640485388) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 878300893853155356) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 9372062967922403770396) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 14899634270) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523833403) (lf 129751902421006) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952621714) (lf 1035935128759353396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930430971941) (lf 1153057307447263300) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023743073) (lf 122056797306916) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 123158725001312) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 1044909887320227848) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 8560289133987883630618) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3309933) (lf 8781541999571487998020) (lf 1089541)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 98415686189068) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 8191093036038052151308) (lf 1859795) (lf 1859795))) (node (node (lf 11745353871) (lf 963877533244899358) (lf 11745353871) (lf 11745353871)) (node (lf 3825639465) (lf 8265006123018195828766) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 990876586591281178) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 8117306060842591354894) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103364630364300) (lf 1026927930309902400) (lf 103364630364300) (lf 103364630364300)) (node (lf 106115557138589) (lf 1008900882047959084) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132901) (lf 5682227753418909384712) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002337) (lf 127556503011396) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6641602578041397330052) (lf 6346436649659320827928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 1144052857240010876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478821) (lf 8117450172732132589576) (lf 68726792478821) (lf 68726792478821)) (node (lf 3359031) (lf 1044938474622779424) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 8191345269503022563398) (lf 2617319431)) (node (lf 7583670313) (lf 7822194192156302082076) (lf 7583670313) (lf 7583670313)) (node (lf 6510256153) (lf 1153019920293822476) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 8781532961585907662860) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 92366493474856) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 783718701655769128) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 122057803939872) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527037) (lf 8191345238716696985614) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 1008922877850550356) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 1144024268595511348) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 7231763262812585050120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 129757271130206) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 774702706307989528) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1144037459111051360) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 8560289124092278980616) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 999920069864292384) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061028098481635332) (lf 3309953) (lf 8781650099156684619868) (lf 9740061028098481635332)) (node (lf 1466515) (lf 8412670146501176623132) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 417824) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 9445732841830971326476) (lf 2023639) (lf 2023639))) (node (node (lf 101165338640520) (lf 1135014320024813612) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 8265105207707556298792) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 882808893070671932) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358985951) (lf 130852219371546) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53330676293657) (lf 1117015865977405536) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 1026926275673751616) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 130851011411976) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326221) (lf 8707601877799440515098) (lf 3326221) (lf 3326221))) (node (node (lf 8560118005452542083208) (lf 1135017067461705752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449731143) (lf 1112467182413004808) (lf 7449731143) (lf 7449731143)) (node (lf 16040902830) (lf 84671790792716) (lf 16040902830) (lf 16040902830)) (node (lf 3342667) (lf 8117414159328276348964) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 8560172059089269456956) (lf 77978150488493595035746308)) (node (lf 59927477723149) (lf 9150620972045170425880) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852499029) (lf 1112511162878771208) (lf 7852499029) (lf 7852499029)) (node (lf 111830139851395718072385586) (lf 846753699786391564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887652997285959254020) (lf 954870333855924252) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564851) (lf 8264898036627138740254) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 15838576691) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 8117261024846317568014) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521691) (lf 1144021519816441908) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899516968988) (lf 8486367059599694495788) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 107598678076773038304280644) (lf 1044943972181000243) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889590881) (lf 140748495257636) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88255274414894044026257412) (lf 7084252369413516525592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 1035953272043389028) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 7305649318299359805448) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375401) (lf 846766893925957664) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8707854102468317904964) (lf 2483134469)) (node (lf 12819226767) (lf 7822176177757792567324) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553951430) (lf 1112492471449255948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 9445471633052583362572) (lf 2007157) (lf 2007157))) (node (node (lf 1171593) (lf 1144021518340046878) (lf 1171593) (lf 1171593)) (node (lf 8120705081) (lf 954873082769211422) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 135800692178976) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768221) (lf 7305757407988951777294) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120958896808076) (lf 1135014321366990912) (lf 120958896808076) (lf 120958896808076)) (node (lf 139101174472861) (lf 1144008871808729132) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079493) (lf 7231754255613330292744) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358772929) (lf 120959567364166) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412526040113556504708) (lf 7822176175558769311768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 1008922872280514644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792429613) (lf 9445615746041636225032) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 990899676335603744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 9445723866517553774662) (lf 4764852231)) (node (lf 1369155862459154472) (lf 6862999529118679597084) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1549291054145634328) (lf 16577052686) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549845) (lf 8560181039900245147660) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 1144021519011135528) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 8265006128515753967656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479582) (lf 135805256138784) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513900345131196) (lf 8707908115977032499214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999886538786652302) (lf 1117009268907638868) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341871) (lf 1008908578629353530) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 8707502788712033533960) (lf 131407277777095) (lf 131407277777095)) (node (lf 3383707) (lf 130857453863016) (lf 3383707) (lf 3383707))) (node (node (lf 7046766629) (lf 8264952076524132401176) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1035953266137808996) (lf 15638012101) (lf 15638012101)) (node (lf 69826572574767) (lf 8707908112678497615880) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342661) (lf 1153042459476590624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972293469052932) (lf 878307490654584856) (lf 8781713149551467921500) (lf 1188972293469052932)) (node (lf 11363716797751741530148) (lf 9371909845535072895004) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846119067) (lf 12616958003) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 8781713105571002810380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85231410240267290920763402) (lf 109964250431534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570860085) (lf 9150593959243499175976) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821469) (lf 891820483057057843) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106302) (lf 13153894432) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225560) (lf 125357412712548) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567457) (lf 1144019866925006912) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 6936669400828223897608) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260687) (lf 8707709964190497603610) (lf 3260687) (lf 3260687))) (node (node (lf 12550791341) (lf 8412670144302153367576) (lf 12550791341) (lf 12550791341)) (node (lf 7449731087) (lf 806229004821676040) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202605) (lf 107761535320076) (lf 70926084202605) (lf 70926084202605)) (node (lf 3277145) (lf 8191237164420267802660) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 8560181066288524214332) (lf 1597573)) (node (lf 12684992653) (lf 6198817663272125448220) (lf 12684992653) (lf 12684992653)) (node (lf 134705007206597) (lf 1071931485487259656) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 999876089398689804) (lf 2007251) (lf 2007251))) (node (node (lf 94568470126724) (lf 1035935127148740636) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564823) (lf 7895981169550786134046) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 16577839214) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 891790796242812942) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 1035935129162006586) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472891) (lf 1035937877001551916) (lf 139101174472891) (lf 139101174472891)) (node (lf 107598678076773038304034852) (lf 999920075568562268) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926889394241) (lf 122058407919676) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125905692565667) (lf 8412417942723020161048) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910645915652) (lf 126457259884646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1049465172316979368) (lf 8781388844198808289288) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244337) (lf 999889283538255904) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 8707863109667572662340) (lf 11074084997)) (node (lf 1071961176664227982) (lf 756690506821730332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1112510063635562508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 8560136003903971360780) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 878304193193394216) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 1008893185466564638) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 107764152565792) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067049149) (lf 8191237152325639897102) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18144022421519) (lf 123158725681248) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905906333) (lf 109962840637486) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229124) (lf 8559919828922833928200) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141303956119745) (lf 130855172161606) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 6912598055) (lf 8486258962213521129496) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 9150593984532266614870) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845590572) (lf 8707754990291166740488) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309885) (lf 1071964470836232224) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 9445732873716808532038) (lf 13355786375)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 990890333842407438) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8191345237617185357836) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 1035937876733116456) (lf 16845873339) (lf 16845873339)) (node (lf 6510338141) (lf 846766893926080548) (lf 6510338141) (lf 6510338141)) (node (lf 9445872510601273245884) (lf 90170288537626) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 18144022470681) (lf 1035945575126450262) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 1135017070146060352) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 90169080578056) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260681) (lf 140753461313646) (lf 3260681) (lf 3260681))) (node (node (lf 92919941079177) (lf 864774698855563288) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 1135043453861691504) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438094895) (lf 9445795890026731372552) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260743) (lf 1153043558988234784) (lf 3260743) (lf 3260743)))) (node (node (node (lf 92919001325701) (lf 1008913529116033048) (lf 8781695136252470034526) (lf 92919001325701)) (node (lf 846777897163571364) (lf 9371954881531346681884) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725987057749) (lf 13154312260) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 9529720846) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957989897410068490) (lf 1116999921649516590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738221977645) (lf 1026913081534218280) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181492323) (lf 1112511166905303108) (lf 7181492323) (lf 7181492323)) (node (lf 2105473) (lf 15570108448) (lf 2105473) (lf 2105473))) (node (node (lf 1351843) (lf 126456924340326) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 1008922878186094676) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66528037642281) (lf 8191047997842755108872) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195163) (lf 8560172040397571784730) (lf 3195163) (lf 3195163))) (node (node (lf 12483674284) (lf 963853890657894424) (lf 12483674284) (lf 12483674284)) (node (lf 5839167571) (lf 806234502379896840) (lf 5839167571) (lf 5839167571)) (node (lf 8657969263) (lf 127552744914956) (lf 8657969263) (lf 8657969263)) (node (lf 3277149) (lf 8191246171619522560036) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 9445723847825856102436) (lf 286725)) (node (lf 3020201997) (lf 9150593950447406153752) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 891811141637423112) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 7231817308207136849932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 106507) (lf 1135014318682636312) (lf 9445804952201567518828) (lf 106507)) (node (lf 417831) (lf 9150620974244193681436) (lf 417831) (lf 417831)) (node (lf 12839366271999406669852) (lf 14764703795) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523849851) (lf 120955809267726) (lf 8523849851) (lf 8523849851))) (node (node (lf 981871590655615122) (lf 963877534721294388) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311901) (lf 1144006672785473576) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1071964475467087940) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 107763145932836) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 29140078370853) (lf 138551552344176) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 117661166862422) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 891787497707929608) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211553) (lf 8560280126788628873242) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3195245) (lf 8191246189211708604484) (lf 1597587)) (node (lf 130303739076749) (lf 8264852999531353325596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364932) (lf 1153057303420731400) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 7231862344203410636812) (lf 2056419) (lf 2056419))) (node (node (lf 9961593105864873598986) (lf 878294296917508126) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361316282518) (lf 783713204097630238) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520860) (lf 738675004706947098) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68726792364093) (lf 6936714440123032567822) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 954870336271843392) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 8265105209906579554348) (lf 139100906021037) (lf 139100906021037)) (node (lf 125909316706469) (lf 1153057309863182440) (lf 125909316706469) (lf 125909316706469)) (node (lf 116061638510497148122693696) (lf 108864805060676) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125905424130181) (lf 900806797093486616) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276696404162) (lf 139651399532656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8255283307) (lf 8560136001704948105224) (lf 8255283307) (lf 8255283307)) (node (lf 3473717) (lf 882808885621522464) (lf 3473717) (lf 3473717)))) (node (node (node (lf 882795696314450053) (lf 3375481) (lf 8781713136357328388164) (lf 882795696314450053)) (node (lf 7583686697) (lf 6862963500321660567580) (lf 7583686697) (lf 7583686697)) (node (lf 6510272537) (lf 1112518859728715788) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 8191237151226128269324) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838675991) (lf 1008913530189774888) (lf 5838675991) (lf 5838675991)) (node (lf 12953526425) (lf 774711502401011752) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 120958292295712) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653501) (lf 8191246159524894654478) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614550765582) (lf 138551888470140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592315) (lf 9298276001523035996206) (lf 4362592315) (lf 4362592315)) (node (lf 9003074085041038983332) (lf 639585916024897544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564758855778496) (lf 130856648556636) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15503515811) (lf 7822194189957278826520) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575395639430) (lf 1035951067114553440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16913375404) (lf 8707854069482969071624) (lf 16913375404) (lf 16913375404)) (node (lf 3522881) (lf 1062958370958917664) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 9445804931310846591046) (lf 13356032135)) (node (lf 1482931) (lf 1035937875927810076) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 1153019920428040206) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 8560289126291302236172) (lf 2040055) (lf 2040055))) (node (node (lf 101165338640520) (lf 1035935128222482476) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548349) (lf 8265096200508301541416) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 1062947929356861476) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634747966) (lf 122056126218266) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53330676293663) (lf 1026943873429831776) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 9150593972437638709312) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 122054918258696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244301) (lf 7231862351899992031258) (lf 3244301) (lf 3244301))) (node (node (lf 828755251310133384) (lf 1008916277895102488) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794243) (lf 16576307232) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 7305550241306580729868) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244363) (lf 1153051255569743904) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 9445795905419894161444) (lf 548871)) (node (lf 7315234829) (lf 1026904285441196056) (lf 7315234829) (lf 7315234829)) (node (lf 6241820755) (lf 999873890375589896) (lf 6241820755) (lf 6241820755)) (node (lf 1007699) (lf 8707556834106585333772) (lf 1007699) (lf 1007699))) (node (node (lf 1206980094170578948) (lf 878304192388087836) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515687) (lf 6346436652957855711262) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 15570108467) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114833147) (lf 130851414065166) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 107214464221236) (lf 1286173) (lf 1286173)) (node (lf 95507501207548606221221916) (lf 6862999537914772619308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 57731139018789) (lf 990900775847247923) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023743041) (lf 127554355527716) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 1117015866312949856) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 1062924286098145288) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227941) (lf 8781650062872800903194) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3342701) (lf 9445624786226239815748) (lf 872488965)) (node (lf 7449468943) (lf 9371657643955939688476) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038389123694614) (lf 135799081533452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 8560027917512914272268) (lf 1859763) (lf 1859763))) (node (node (lf 95668115988614) (lf 1008913529518686238) (lf 95668115988614) (lf 95668115988614)) (node (lf 3825639449) (lf 864777997390446622) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 999897533902471194) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672121417788) (lf 8191093037137563779086) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120956816408716) (lf 1035935129564659776) (lf 120956816408716) (lf 120956816408716)) (node (lf 139101174472885) (lf 9150593961442522431532) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705812644037) (lf 630578716770140168) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304359002305) (lf 129755526299716) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113757855906) (lf 6420223625954293252120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 8265105231896812109908) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 8191237149027105013768) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 1062952873400696864) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3473785) (lf 8560280150977884684358) (lf 4764803079)) (node (lf 7583834157) (lf 7084333436405832597532) (lf 7583834157) (lf 7583834157)) (node (lf 8120868889) (lf 1153057303689166860) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 9445615748240659480588) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 107213658914856) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 810740299420041256) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 127550328561696) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 8560280120191559106574) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122608365592731) (lf 1026937276360065108) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 1008905280094470196) (lf 4228341807) (lf 4228341807)) (node (lf 108203214755541699262988326) (lf 7305550239107557474312) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 130856782774366) (lf 3252619) (lf 3252619))) (node (node (lf 2751782949) (lf 9150359763266782461976) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 9298276029010826690656) (lf 15638012103) (lf 15638012103)) (node (lf 62129856929839) (lf 8707863076682223829000) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227973) (lf 1044956066809085984) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188963496369373188) (lf 878287699444989976) (lf 9445732885811436437596) (lf 1188963496369373188)) (node (lf 1482805) (lf 954848890426392604) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 1466400) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 8707908114877520871436) (lf 2039929) (lf 2039929))) (node (node (lf 101165338640520) (lf 1144021519279570988) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311931) (lf 9150548923247225389096) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838113) (lf 1112496872717058108) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887647) (lf 140747824168986) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625612834976808796184) (lf 1135030264486920288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8657575999) (lf 1035933474928508992) (lf 8657575999) (lf 8657575999)) (node (lf 57731273498665) (lf 140746616209416) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162383) (lf 9445471640749164757018) (lf 3162383) (lf 3162383))) (node (node (lf 1044936279962468488) (lf 1144024266716463128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302181903) (lf 9127223304) (lf 5302181903) (lf 5302181903)) (node (lf 17047609518) (lf 9395503116) (lf 17047609518) (lf 17047609518)) (node (lf 3490133) (lf 8707709969688055742500) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 8707746011679214305340) (lf 1106053)) (node (lf 12684992677) (lf 1116976278525575192) (lf 12684992677) (lf 12684992677)) (node (lf 7852433477) (lf 1044933528968298504) (lf 7852433477) (lf 7852433477)) (node (lf 2023669) (lf 882782497342226444) (lf 2023669) (lf 2023669))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 10537246853) (lf 10537246853)) (node (lf 1466535) (lf 8412471989217083588638) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 15839158380) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 738668406630514702) (lf 17114816699) (lf 17114816699))) (node (node (lf 33537051025421) (lf 878307492936286266) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 864785693971841068) (lf 106115557187765) (lf 106115557187765)) (node (lf 107598678076773038304280612) (lf 1044943973187911750) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590849) (lf 107764756545596) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274414894044227608580) (lf 900805697581842456) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1459221260487139394) (lf 125357748256868) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835670185) (lf 8117306057544056471560) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457321) (lf 882795691481792544) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 8781641078763290329156) (lf 4630618117)) (node (lf 16040583343) (lf 8264898035527627112476) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 882803942651101196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 7231970430594467725324) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155209) (lf 774711499381112872) (lf 1155209) (lf 1155209)) (node (lf 3825541145) (lf 109961766895646) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 103358119960608) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768189) (lf 8117414147233648443406) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 9372062976718496792620) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 7305541231908302716936) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751841) (lf 122059079008326) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855876) (lf 7895963151853741735960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736550504384708614) (lf 9150593983432754987092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 8117459179931387346952) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 999906875724562464) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 8560289158177139441734) (lf 9597689991)) (node (lf 1369155863667130412) (lf 7084360458003596869660) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1549304248285167640) (lf 806229005224329230) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980549813) (lf 8707754992490189996044) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 878297596391964716) (lf 14429708439) (lf 14429708439)) (node (lf 11585104751532957909018) (lf 864783494948585512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621446814) (lf 129754385448992) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513900345000124) (lf 9445777878926756741134) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552459926) (lf 1135023667417153620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 1008916280579457088) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 9445372551661757775880) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 140753058660456) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 8264979098121896673304) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 9150621013826612281444) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 8781695088973470040072) (lf 61030076833839) (lf 61030076833839)) (node (lf 3162439) (lf 1044957166320730144) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342520455) (lf 109964250251288) (lf 9445795936206219739228) (lf 11342520455)) (node (lf 103916265447589) (lf 8412724189696705167388) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 12617932860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 9445795892225754628108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85232590831888008332066826) (lf 1026927929101942830) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589668572) (lf 891820490371940420) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099733975230) (lf 13288128544) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516209176) (lf 1117018065000661092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8657575969) (lf 9298276011418640646208) (lf 8657575969) (lf 8657575969)) (node (lf 66528037642341) (lf 7231817306008113594376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293455) (lf 7305793443383040573466) (lf 3293455) (lf 3293455))) (node (node (lf 12550791331) (lf 954846691403137048) (lf 12550791331) (lf 12550791331)) (node (lf 1843401) (lf 74770213502984) (lf 1843401) (lf 1843401)) (node (lf 7584211053) (lf 108861046964236) (lf 7584211053) (lf 7584211053)) (node (lf 3178845) (lf 8707745998485074772004) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 8560280145480326545468) (lf 1204359)) (node (lf 15906349229) (lf 7084261378811794538524) (lf 15906349229) (lf 15906349229)) (node (lf 1098999269653364932) (lf 1071955126732570632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007219) (lf 1044912086343483404) (lf 2007219) (lf 2007219))) (node (node (lf 1171471) (lf 107212853608476) (lf 1171471) (lf 1171471)) (node (lf 2023615) (lf 8264916051025648255006) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 17180917811) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019261) (lf 990869989521358862) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129505521677) (lf 107214866874426) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665325) (lf 109962706419756) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132963) (lf 1044956071842349148) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926621089889) (lf 127555966140476) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 99517413531813) (lf 702645112269930520) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 1117019164847833190) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129196200) (lf 9445471630853560107016) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3309873) (lf 1044925280483049504) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3359091) (lf 8781650085962545086532) (lf 13221568645)) (node (lf 3154485289) (lf 9150341751067296202780) (lf 3154485289) (lf 3154485289)) (node (lf 6510272597) (lf 999897532962947084) (lf 6510272597) (lf 6510272597)) (node (lf 8389566565) (lf 8707709956493916209164) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 878307491728326696) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 9150593953745941037086) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 107760126033952) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719085) (lf 8560172033800502018062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34636831121423) (lf 125357748936804) (lf 34636831121423) (lf 34636831121423)) (node (lf 7084401006900703232156) (lf 1144024268192858158) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 8707493781512778776584) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157564759124410592) (lf 140750776959046) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 11342766243) (lf 756688307798474776) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 1035945569556414550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13429788193594314358828) (lf 8781541966586139164680) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 1153029265336860704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 8707908146763358076998) (lf 10134610055)) (node (lf 434227) (lf 864776897878818844) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 1112510063769780238) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 8560280119092047478796) (lf 991351) (lf 991351))) (node (node (lf 1677910025) (lf 109964250415148) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393243) (lf 109962437984296) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 846775147242684452) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 117660831318102) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 1144024269400817728) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 103363220307976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293449) (lf 738675003700281370) (lf 3293449) (lf 3293449))) (node (node (lf 101716168319113) (lf 9150449835259330035736) (lf 101716168319113) (lf 101716168319113)) (node (lf 745551) (lf 1144050653250650224) (lf 745551) (lf 745551)) (node (lf 110621361578709332567834702) (lf 9445804897225986129928) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3293511) (lf 1062977062656868384) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342651529) (lf 1026927927625547800) (lf 8781713150650979549278) (lf 11342651529)) (node (lf 9002857885867424759972) (lf 1026906484464451612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 16577495108) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284664) (lf 90169483231246) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 1144021519413788718) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221977629) (lf 9150611973642008690728) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 1044942877702815812) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 15838576672) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235063971) (lf 1117019164512288870) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 116561655234644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044900) (lf 9445426594857286320136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277083) (lf 8707745992987516633114) (lf 3277083) (lf 3277083))) (node (node (lf 12483657890) (lf 9150548914451132366872) (lf 12483657890) (lf 12483657890)) (node (lf 14430150867) (lf 1112479277041090568) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186217) (lf 129751768203276) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293533) (lf 9445624768634053771300) (lf 3293533) (lf 3293533)))))))
set_option maxRecDepth 524288 in
private def p34373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e11c81fa887319b421c52098f1205ba903c37104ad48163b288550eb2480e070806ea40308648ffc17d03fd2076426881c8f431efc3d051fd87fe18ca8fdc1d9217147e600f810ca38f00840d851a18472471a52dc44914b5209e4138855234147de8e68632a3eb00dc285874ea3e713ac24351f186ee47be1fb8b58a3db07648f5c0e100e547a609d84e523cf03840b8475b86f60a740764075908a1d6c039c075000201ca8f2c3d507f1478e2099150a3c30a741bd51df84b647763ad88450f39476e1c683e8a3b3032c84c51d78ed21e240bb51d5808a47428e9c4d10cda035c21c47f1909a1fc28e8c17d0365473e3e68786a39b0e4c1f451cb847217ba8a7c66d229d47261b88172a38f080401080aea38b0af41bd51c384ae05cc1168137015d470601383e8a37f11c408451bd830608028ddc6ef0bdd469e02091a6a3730e4c31951b78432441a8dac17d03f146ce27280e102ed46c60be81aca35f1e6c3dcc8550f7146b6163837aa357137c244519d808205f48ce47bb906a1eea8d4c20d0416395a3b6c7bf0ed9469e10c809ca34b1bac2f751a381c205ba3c4c8350f1146863cd8256a30f08048c381fc8ff321543fc519f903a2134432519d843206b28cdc239220d466632a86d4a32f00bc04851958cda19a426c51938cda19a4268519182a20da4057518f82fa00aa317c2970c5e15828c6c82107351dee04787630eca214c42a877b0eb203dc0058070a31700bc038518985b604223bfc8350efd461e0be822a8d8705f410046b78d6e1b0c319518583aa43728c1c9ef08a22eaa8c0c21722ff05f40d8517da2ee02428bdc6a7042a048c2dd90a5012545e6136826b005545de85285ba831f074c0c7517583b22b7a86dc02f03b2436a8b9c55507960f0a3cfc80b0f3d45c60dd908a905b202c416516f859603ba8b6c0d3086d4466334836522311bde33486f6a2d71a1c33087010baa1b9a8b4c26705820a023b7c76f10a61d5a3f6c7ed07c9438e33390e2a2cf21143ad46838cce1a0a8b2c40d0945458e3b8916190aa209a85bc667216d1f0e3e18272a2bf0b3c85b42d584c20b52430c291051a054a3e0c7c110bf218442f515d88c6050c07b515b853a0e0a8acd14b0121455e3b887cd90aa1f328aac7d71049454e8548762a2a30e248a6c037229a023a871c59721c5453e1ff8438a29b0e648a5c76d0f7e1f528a4c7db108a1dca3d9c8610f65451e08c8ee09ae304646b85145838a158a8a1cef51bea044477051419c0244fe0888eeca27b147c319513b82b209ca89cc6670b2619f288bc667222d44de1ae8382a26b18a436b50e986d217b23c1c28921d21e0a3d5c1231e3d1d4e3a987aa84e7097c13951338cd21a3c37951319df644be0a18eda8f2f20f43cb484b909a212a896c6530dad0a161338284a2571a3c36a512984ce0af4140512782223b7a0acc7a5109105560aa829d02b144960b891238eca21543c351218c4e1b4a88fc6570dad1f1e3a987c6a23b0d7c1c1481f907a207a41fc6670ca20b0c33e47558eaa20fc30a511b89fe158a3e1c7c30f4b21643d251198d2e1bda3d6c7550f5a0a2240cc8611031445e325867c907720f441d5115823e3b6a889c65b050544468878def022a37e2887c11902223be2886c2690cd21a5c319427f84ce09fa141c2670505442e34582d384c20b4a3cac81910c21e52884c68f0de9441e0be81fa939f0b2c88349c7939e112c4e35107819e03b2882c3ff08491b76235810684fb099c13e46d98dba186436c51038cda033c1ff8436a203199c32689fea1ff189c29f50fb8cce43ea87ec6550db52bbe3338aee8a8f19ac0e385030ac1150630c862908450e162a0861b0a8d03c62098e8681d303c414880e887030e141468380a1f70b343278680a1f32dac5e6872117a107b616580ef054207b287bcb7117ba1c145ef50f58cb214f2879c2cb03dd20863e985810ea31d4441050f190521f3e42287cea1df0a6c1be50ed85921a0a875c043075543a642687ae87870e3c1e150e78cce438e16686828853438c14e86f88843108430e8428a1cb1864314841ea1c719a421b86290de507c60e2856483d707ac14781f093ff0b3434049f9a1c627e44ff843f140d2bbe167868095d343945778af5087e2ba2872d0e515da110457350e5888a112c57250e393e227ec22089f293e3111422589f0a1c3072427f8560a1bf193433d50dd806a081c86dc09121b3095486bc76510aa1e6a86ac3890a1600cc1cd474f81221d9c3a787cf0735434e28585b8a1a30af41bf50cf8ed2433641a87fca1970e242898039073543260c18632a18f08842e250c58fa61e464058790a18711b431950c180aa42fe11780a4a17b11c41f450a3806a428c048c087012142ee01c81d32173013c03850b78c9619fa052c089014942d616383828faf214c3eb50b38f1a21543ac50b18bee16e2857c055014942861b5868f214142b63b190ab90a61dba854c8530ef5429e3be88550ee14296416880b0ed5428e0c987670f1f21143c750a18cd2131c39686f6a13f19ac0e282a6a13b0d9434b82e4a137066c0d3802aa1330b1c07750978cd2179c5edc1c90acd2c0e84b8bdb0af22c0a84bc56b0ade2c1284ac56b1745424e0e28560a12315ac27c8516a11f026c115508d819e10da845c4f90a9942260cc81a10055) (ReplayFast.packedGroup 6 0x6c429b8280a65f1b142e3532d876a4cae11685490bd94ca63ed87faa64f11ac1f453258f3e0952991c76722ce490a990d23907d14c7e29583a7263b107498dd23923b54c6614e9108a62f08e41005315a5024c4e3b7806ca5db0fcc9765311858619fa987c53924494c369779242a6170b0c14052b9a57242ba984c3b5229242ba983c21b03614c16234846b24194c0e10381d32603465c916918aa5ff11cc31952fda45a024297dc23924b54be62e192f78d961ae4914d239245218ca97ad2ef24454bce916808ea5e3081c85d92efa45a465a976c14301454bae10185c4a5d3086c2e252e7871a0eac1d483e90a4614d4972c40108de18ca971c76501294b8635f8632a5bf1b142e152dd8ee21d9404952db880a132421b52d9857e197414052d7809601c296ac69d0b854b4e022853907594b463a487470d1e1bea967c3650d2e1bea89ec52922794b3627f85608fcf145c40a87e6903f1cac36b4289903e0a22965c05f054d4b261ff8436a5030fd494052c783b201c492b8398a58b118407d52c388be121a947c45f251d4b063b6808ea57f0e6495ec7d70f954aee287839aa57308b492d52b786c2483295ac4b9256720243ee52b18a6a172432a83aca55f195436b52ad8fae1d5a955c03325531f3c93c52a78b7220a43e7839aa54b1bbc26840d58d320b92068c2a701a2035401552a3a156028a950c77f0eea028a94fc78d03254a7635086030b7d4a6e32c8544a53315541df52978a1a160294ac6950c654a4e1d492918cb214fa947c4dd090d4a3602e802aa5171a8430185baa51300c40e98070a50f495c1cd5285885a1d5c3eb83b2a5071fdc2435281809642fa1dcc5f109ae152421583b8a4ff117c3f6527d80c608b4057527b806e49e6209839890d3118407c47b78f6e21a293bc3e3091149d6293853b0c6549ce326858524e313fc29f526f906e1782935d0a908c249ac07b526d88be1f8a935c0130f5d49a62a583b4a4cf0ed42f09265906e1f7a931c02f011d498601b8398a4bf012c05151f5841e465a8f1c04b00dd463603180aea2e301548aec42d0765454611790aea29b050c41e90958016028a845c5a3045e178a4f8c555078521b6031917290d701541d9485980961d8c85580a490af01741c7918e90ab206c41886ac90a70e248c6484d810e4532422c08723c5210e1c491f49083021c8a8474f87121d3a41ec08b22b920d633191709027197421244298cd210a2407c45113e11996331908a8a9f198c2a7454d8cc615321ccc38907310e761c4839c872f0e241cb439b87120e6a16bc26105ad10be332842e8ce7197c33946e98cc21ba2372c6610dc91b9e33086e687730e2c1dc40fd811603f207ac08b01e903ee04580fa81f3022c07c43b187160ec21dbc38b076d0ed61c583b48f9315b484a40f7811603da053c089014d09c612f827084eb097c13a40a181120282054c0890151028e04480a287670e2c1d9408f810e023a049c0870125025604380948f6f1f243db4615909a18523a6c84d0e991efe42688128f271efc3c947818f7e1e023bcc7bf0ef11f8e42a87e28f1b21543c647ef901e1fba40ac83d102920c642c88568f6b21643da480b901621b23dec80b0f79200e41a886a8feb20d43fa4015908a00523f9c8450fe51f6e42287da8f5f214c3d7474b90a61d2a3f5c85310611fa642988028c2b210430a47e7908618521f2c7e907c91f963f383e48fc71f941f247b18fd60f923d7c7e307c90a263d882888e9b1ebc14440158e9a00523a5c74b002942be1f78089215d497601f83aaa2bf199c8af516b86aa45aa8a2c66b228945b6203916ca21319a48845139859a44e288dc66b2235437e33390dea1db199c87649ff8cce27fa870c66b21c107c633581f0878f0e3c1e343bf871e0efa379c6690de51bee33486fa8deb19a437a440b8722102a340c6670d0119f6333867c8cf7199c33d46f98cd21be2061c26d018519fe333867e8503099c14045638cd6158a5edc66b17b5159e33585668abf19ac2af50938cd6424a2b0c66b0ac115963358564878b0e3c1e243c1871e0f02282c3930a090e9e1c683a6875b0e341d643ab871a0eaa846c66d211910d63368434887b19b421e44378cda10da21dc66d087549561c692548c5f1894317525b8436441a880c593220143ae1c690eaa4b310342524809906a202292bc7cd0eb14956022841d0a760eb2929c6e117bd48e62349238a31f00f48c75251885a0f941d987e510aa1f6241bc80b106d493e290852f0c65493637085e28e9f00dc10985130e9d492e34981fea493016402d82a68aff152c2bf5247888601ba3b0c7bf0ec149163538488a487013c8c5524181c213ac0bb41b7809e480a0d7c1b7003606ba91fc6530db548f62008476a4770524153523988ce18ca91bc0370e9d48d6006806c8efb21543be5233858a0dea918c5a10b3e13fc2b343a9871a0ea2917c1d900e548b63ac876590aa1d92915c1a303d548a61c883e8a44f0ddc7925225871a01141d55223805e47ea80cd0130d42406284ec26921391ff63fe88350fa1488623284a4a43f1a5437b521d8d4e16ea90dd1190bdd486601781d90122435c12d477b805e1dea584cb0915ee1c245865217a1ae095a90ac235054d0b96134836305c9484e11c80aea4231a74189520f89da1222906c26905c9)) (q (ReplayFast.packedGroup 6 0x52c614e828d01dd52be0c4818b062947068e0810aa6e3005c9b854ad804a06caa55c42b29530fbc43554a780ea1d9aa52c2110129528e24d86550da55286095809ca8cb0f0c21c4b49886e203a589d275061301141d642f786060c2417b8b4896232c4c5708a4505d22922570cb1305da0bcc5884adda8ca2b842b88adca93f012c9fb80709627291c58782ff162552760ec8ae8819b42742f840c9819a0324015549ba13a17baa4cc03300dd525e01b8090a92b0a2c14c80eca92708cc11b82a6a923075457e548f8a7a086c2a1548d8a4215449a35473a8e63d4a8c7c3e7231d522e289850d1c91453685490ab07e64532a44d3551e59521e0ea81d31ad1521628f9238907b4cfc41e8771000a4b8aa41d25721714d5601b9354a903034c015547f84d6060c91c547d8ab20f1a7f7c65d050538fe71f94710416081c7f74e3fa8e238fc1028e30a8f74d1c91c4e2f9c5e144c73746c18d8219642554b898c9e1a025c1cb831712279c22289ea971311242238b8e97072e0c4f28451171151e61458680a8ef170c11540a980aa0fbc0545475807a020c8e854739e223cbc99a8dfea8e3083c104820d1c4951be6fe8f2d28db083ca3153b58c7a4ed2a35c643061a09cc35894698ea62172a33c575150951962be8573173d518e01b91590731518633586690bd1517e04e801b03fd4b1e03283c2a14f020c0f74bbd88ce10925dbc033258d2ec61f3829900d245e25d7c58b0d0127e612b93e5215d20f699f90a71079203e4fc880f175e111c2218bb6975f2ec42268bbc901f113c4078449175d51762c3911aa8b7154491c5249a4920212a2cd45928b62e5c2bd8ba2a8b715e42be8b98a8b32b7c570857715b5515e3b18090a547012c9518762a8ab083c2fb85baa8a704dc26953c3a7861da284ad09501ed4aa69548766a8a3046423080f6a89f433c243544d80ba0f02a25c05507694e7e117939ea89304441078092a88f040c100544585c20b8c37a5443806e4fe2a20c42d08a950fe37084bca2ef45dc04a543d844207faa1dc7fd09154e061f5842d270150e61cc87fd090d50de3b58777012200040515435821600940ff543388261212a18c04f076550be08c942d806e023aa15c2db021550a637c86f3051a186433f49ff8b2e27faa13c1c90ac150961dd914f0542158aa11c69107d15086056815a86ab0d54373541f802e00840da43d387a601744f8541d806a14349f65237871248daa0dc68f0e5a1b4aa0cc68d05a9505e1ac920ca82b190424186aca8271a1c37354118cae1a4c906828d06c2496c13f540f8e0a0d341bc540d8c3218742618437053a1bda1a5c34b06f1502e19d9168a8131a3c37b51ab88be46aaa03c001011d4fc61c593f0a80b152c2c094038ea21f7aa00c36b0df54ffe3d788250b754d869b083e88f4f1e5c3d353fd8d8a1d229fdc02f27f3047c04753f7a5461d5a9fac6670b354fce00a8766a74f4a3c22f93a6a7e348ec2d187e4a7df1b1425153ed8b724fae8528090a7d3057c12b53e784aa029c9f2d0ab0f314f8e27f83c2a7c342ac9e353df88e2056a93cc03324f14f763bc87eca2af00cc1f7925f22ae0e6a9c9c65b27251ec693787b0a7b7003403850bb806642ea9ecc69324194ede20993b6a7af00c494250b3a166064a862d0c503254f5601993d3882647cc3fe8398a77f1d8403850bba77e42ea9e8c4ff0c654f3e23783e8a79b11bc23693a8a79720b43d853c98072144c1ce53c780aa0fbc05147e58fb61f929e2c7f723e54f0e86691f2a78347cc3fb87fb21521f3c07b800507314efe3ac85130f9a0e6a9dec77926c54e4e0d4827ea68b03849c943d987b24d129ddc4b908560f029dcc22f014d4ede9db8398a17f0fd485f53b78ffa4b0a9dac2b10ce51a5e206839886cb1a5c1b286f4a76720c435553b1841242c29d7c7f50fb94eb61ff8422a75711d423993a98a4614d431953a7a19a0f929d2c77122c242c29d1d2c326c64e863bc8800a73f04e41fa80a70bc24e7641b8776a73710fc1d95399888227029cbc3ef272b04e492f539380964daa9c8c42d170d47ce20991f2a71f144c858538d885a12e29c5c5a308ba1eba9c4c76d012942c62d190b0a50711849ba84e121524a0a9c3c6530a7d4e1623283e8a7070fc43d753818222118c09d84b9100a201c3be87db01ee002c1d9537fa6720252426c11f10994c1e0be9306a42b08c490a537d888605c2961c4e125854de69bc81b6a50b06dc02783eb25094dee23284a2a6f31d643b29262a6ef0a340ab53758276118c07b526980be0184153523b87da49a20a5c14b247548160259204a6e7118409c92a101ed21361c5884ca6e300840d9536fa45a06da9b6c38f07d14dae0a084e526c64da60b893678f121dd29b2c75721564d8e1f9814101454d861c992f8a6bf01541f7813902224d7605190ad011d4d6e0eb90b8a6b303848f15357806e142c9aad339011d4d4e0fd81ff03820d8411e535180864d329a7c227008202729a6c22101394d2e3b78070a693081c048534783061412988c65126214d16295925ca66f4cdc8575343885a4cf29a0c42d170b152c5c2484d8826213299fc3f30286029a99ec3ed0a960ec299ac037040e4cd299dc0912673452c1cd53378ee21d9404852538ce2494a99ad15925750a1632d8284a667060c2a15331835a) (ReplayFast.packedGroup 6 0xb5634582d4aae31c14374c6870dd14a8e87381b2a4c74a8c931552787ea549aa89c4612a26454c049556f857e196c0d28282aadb15e49aa52e3805e4b8a4f8c3cf13e155a63289568aad70144029874caad30b0c34055678586194413f532d87de4cb23ddc7bb0ed144a632e9128aacb1b1c2e35563a2ce01b2ab0c6d10b8d557e1c783912965557639590b68eb70b1c3ad555b84b6435c0495559839208f28a4d1492475028e05184b8aaaf1de4406555586620e02aa9c0a727ca095a9c6c45f2719554608f809283bf00f413b81df03590ace12a82b304ad405e80b820b1c95553e10e94a0aa9b0814903554b825654caaa4c1270139551e01a9348aa8b11aca1555438d9e18ca9a5d34b250154f6232953ca31311ac0949188a42b0a9c90a82d903f155060e9820704b554fe031802aaa7b13c426a553ba50208bca9cd3e504a954ce0209532aa6f087404e553586e24902a99c223013954c68b391eaaa5f0a840f35527aa4e0292a96c055247554ae06e8176aa5319448b453f7a7ee01ba8e3c017238d549e3bb88370bc55496010854707854d6e018935aaa470fb41da520d8abe159431391bd239a0a6c238920caa430f4402e83c2aa3f13fc2af40a3901a1de405150b9809e42e4956923aaa3b4364049551b827205cc3c387850efa42ac05380a107be002c07b5519857e09f2a8bc1212391545610b910683bb018c4f8417b83ba05ec0d65513823203daa88d0cf0125543e1128428aa1b14dc2928632aa171a9c2d19176aa1306eca83c4f90a9d541619986d8a3830b6c0fe42df88ea0b7c8e0486b87de21aaa81c3cf07f2130c94c5501843647faa7fc52d29fb089c2e2532d80aa42ac3eb932d01494ef68b88055277a1f82a7dc04f085a4ad41d954ed88c2045407b54e58242138422f9244a8a7047404a53bb87920e9a98fc45f0fd242ac2709363028201249dd486b8fae42ac02a886b014610aca29442982fa0b6c0ff43b5809e0ed21f0c3e108524c7c6b683d707f213c4a72531f88520f84a7684f11e9e0fac79e83c907e63a3c03183c309ea3d7464d8c9d29f618143018f551eb2154c98f54fb87c253b478084f11e9e10a41f58f3d07920384a7cc06b29ef03a44f454f1841e0242a76c42929e238041fc83c929d953c62148f01005e53c4047876722ce0fe41e481b71e7953d61bb94baa9e7148c29a9239094553c62148f0107c2044477694df88d6476a214cf0107c23cc42148f3d07d63d3c23284f129e2380401b94df1ada013c90187590eca1f34047839924b3043c92c54df88523cf41f794dea9e310a4a76cf3d07de02cc74744299e623c041f094f11ada00cc07084291c0253b47aa81d900e61d643ae87cd0f12435495d8f591e264d3c059810f0256049c7478f231dda0dc409c816ea9db0f3c1f083f9016613c4a7644299e0253c46b680e11e6203a41c783e129e60f3c1fc89e909e213d47a78f5d07e63a3c03183c10852180c1bb89ef1eb2276438083810da227b2a79c0e11eaa00cc1f081d900e61d643b2808f02224c9c77654f1816a0f441f08e8f07e63d3ca77c4f107f153b67a783f31d1d0f867a383e11e7a0fbc74780b5016635b47008f0126f300bc08f937893eb0e643fe848487c327d41f094e59e9e0fcca6fc0b51d1d0f864fa8f4f07e63a3c1f094e4a9bb0ffc987c0d7086d0f861f08d6d1e8e00bca6e92c1081a27d47a7928f1e8d0f864fa8f4f1e8e35b41f98e8f07c23d64a768d6d00c60f2498783a707863c4c291852b1eaa158484981d705420a3c0768f01246b03844d943e1a9de00b41f094df1e620f241d38043008a141c7008f130426537404a876b0ece1da441691670f1216e4780924101c2094491a90a2a9bf0fcca6f8e8ea9df0fcc74792e729db3cc4a6fd4df29cb02cc70054df882600bc1cc87d1219a4a3ca6ec11f1e014b9e1e483a893eb3d1c9738f5929ba27d4a6f8e0129ca53841d48f30a9cb0f2479894e1882651b2a6fc9f51eb202dc6b694df079e0f247aa8f3121aa104c3e887f529c1537e1d48f310826537a4facf5929ca136c2798f011eba1a84a768e010076010c0208d6d01d23cc478980e10826144ca6f89f5079e0e12a76c02d07be53ae08f94e989124b069608800a9cb53942098f3129cf0f241fc54e59eb2539401d80430082539c1e794dea9cf3d647898f3127921f443fa94e11ea9539670094e51e260114a368f30a9cb06141fc83d10792011aa6ed2e71eb23d1c2068421079253941e08431084619641d590eb005a01147008f1304260fe426d94dd1e01539621083c90a824b9c7ac8f4700ba35b41fc84f31e0203a47ae94a301c2538e35089eca9c335b478080e909d603844f9845b09e619c47ae54df9e0235b407480e113c553761ef811f289d536e27983f8a89f513c04a54d98caa108a973c38f193632741f494d907924b9c00b83c1097e0fe2a6cc38f07d211c47768f471e623c041ef811527aa47cc6b68801016e1db4a178e00a9af04549ea54d5a2a6023aa69c6c70b95534608f94cfa89e024a372c6870dc9533603f916ea99745343b154c9829a0432a63c0e9101d531604080e8a987045c8a654c180860eb2a5fc04f00dd2c8e597844f164547468e8822aa97b00cc9ac54bb89de05daa5ac35f296952e6088942ca96f018c1e054b5858e0dfaa59c0cf0871))) (q (q (ReplayFast.packedGroup 6 0x1bbc8e5521d841a4872af3cc950055121e2308486a85f180c1bb942f25394ffe2d185f727fd57963c895a1a2ce5682aefd42f0b7d572609391a6890f0454243551386ee139c0b9543182fa0b6c10b81f8897304ec23184b8a85f47e412d52c3843a0b6c092945ea3f345843cd51658dc22dd25f2c08b17c9452e28982090b71215e64a8856a24f0d741bd511586ee096a887c11d02e53d7e1ba817299cb015c03183dc99bb443c88a8ee4996f099c13581b4995b04748934ca788c204642444ca5829a47e40574c8b8cd619b463ac063078d31ce08e8f1a98d73be40918ef298a302548a583989803104c6444bf78cd60f1a5f7c11f25852f9e1f6943097cb118c3d747bb88c604ec07c425d84da09a408540f59f3604647af4015802a03d4628418f8a0e4be207ac0f5040600dc048876b0f7a57940c7821b04b9063e07a8203006e02443b58791031e2fdc3dd80b518011eee01b87ba81eb03d4a894b0f82fa4c9a522c54b2a4503d607a85c50a0e4d54283803718ea50bc65b425d99ba572465840f5948a141c58793550a0e1b445f78c6b01ea149429b825d17ca04445f392392a020fa416e83912a192f96292853704ba2f9491c950107d20b741c88c8a81eb00dc6588ca7022203d4047813b0ece33943e784f108ca45941ce4c6b8a0e2fbcaef4b0f948a141c5878cad19492c3ea878a450a0e2fbc6394a45948a291e36885ca948b31acaef826104be081caa3876b0f22063c2e595e717ee047c522832906762c3a522c26104be29141918a4697ef02d45fb55e7816a302aa17c20b26754bfe23a92fea64f07fc95b81fa990f06d499385c898d7321ca178c6a8f77082cae487bb0121116e338845a84cb007401481ac81eb099413080370222535407a55d98c32189c2a155d58cda035c15355c58d8e50229fac66b27e9570e19781ae98eb047463a55878b8a150c32985c6995b32b49aa4ca5994a50bc6624cad823e0444656558383fe5404999524d87e24932abec11f26a9544e00a8c50a18b00e4862550b842a542a9b9c11526e549ae045926aa9f70464a8953bd87d653ea570c3ef27790bde17b8ae0a83b084ca0e5283822a4a0aabcc0332405422e2fb908aa2f7021c8bd418f8062063a0acc2b102b155de389957ca2e30fbc8b85453805e514a5d8c297176150861b39420a57700e495d557180624aeaa84c21b2b85512e10f95c4a83315acac35411856255e20bdc03d02f5502e1a69570a7e70fbca2553498ade5422214c21708512ebe3278baea64f0c8ca0852b986a6506241ac56f106944a61969128a4c30cbcabb516d80860ea27f7c2c11fdd44e632b940a992b19b48b64c8f8c9a44e2645c25d194e2f94a864c818c6609ec0da4bef806e49823a5c46b26d90d8e1c79384832b0ddc12b4015abaa321c9f98bef032a31cc3a58015190201741e883c1192a0d8c6474b5186b608f21b1cc6d04c2097c1fc84f109ea322c64f814106ee181455b91ef16a22d2c1b182bd0705325601e81e30a5a0fe404285a109e213d484682cf0c3a19fa131c6d12b8d005601b8389011209941318055002a1dcc3a58195257231ca3a5cc95041e4fcc5f781952baa321c01b83890112099413180910ec61d2c0248055190231cc42b838f07a20f040698407264e030a188c5f70bc1065601b8195192a144c10995832bb10656af28c7504225754643803704c2098c12f93490ed61e443de81950a0e170c34e86c506220dcc64f55e5abaa321caf1c6d12bc3087c2e35261a692081c3b5879124c14fce1c4803701120994131804b0e961d8c8cb82032baa321c9f9820b192a558463a55d5a4f61f2c85495d518d61f543b68037108a048c63a94f126923254aefd50f18e5577622f84b8abb7047c9e1d3c3288557661099260abab0464aea55c984165722aebc65b0a7950be08c942f22a657561328261258943a687485e8aba713fc2c49092a4c3098c12f803503294966930925928595746021809cab9f0f3492e55cd87ae4972ae5c4f507f1063e131825f031d5726130825f023a57229f9c26504c64fcca78515f8e6e457aae4c371061d52660279498a71f08249c755c788d604a425455c585b207f28a4c4e5085a0fac25c50c180aa0fbc8a490c0ab8700f40f1817d2b8314b40d855bf845e4372adec61b0c9a159c2ce55bb859e19faadcc02903f556de92383b2ab6b104c94755b389220fa2955d2ab0ecd4d8e0259362ab63117c24455af841e210a8dcc391237156b6a988766ab571f543b081b6a6cb012c9b29202ab5307649df90d4ab4f089c2e455a58c9e19eaad1d32d0ead5686036800d0325567e1c6848f07d114ce1ea85332449488e0179223245a53c2acec38b08be0fac3d7559b809e4572accc3d50a560eaaacbc04f0ec61f5c8ae559587e64c7a081c03f079a0ea206ac10301a94316862839a814705041f984e108be028aac9c40d24c14efe9df87d4ab230ffc21a538388be4e0aac7c5a30be616e23dbc20701291b9e1a9868d05a61edc3734159aaf205649da515d87d64572ac6c0cf01d51ab634586acab1718fc34585af0d55562632e9168ab0f06f42e98664ab0b18e42bd82b90ce5560e3c8876b012156063d9910aaaff193c4ff557d8c6e15f4339557b8c8609caabcc63d04e155de15e827f8cae09faabac739059242daab9c64b0cf5) (ReplayFast.packedGroup 6 0x89c0d6572f83a64372a9fc26b04da0e3ca9f572d84d609a498b407d8df61cfa03cc07d00f200aab95c52b0b855ca61019720ae4f087cb90572586e22372b91c2192e410976092825cae4309ac13481fe99cf339c0b2815d14b9339e4ed81611329306e60d81d319cd4f969f29206a87b09ac134943c89170f8c245564ba15a50b29efc26904da592a12ec295053209a4136810527be09729f0d3e10ec55c7e1e5970ca51b09ac136838f25195c76114809cae37026c09a571981aa4632b8bc5292641579e031838f2bcd36966d28da28027044400955e7a96e5494af35701ae0238b29bac78502e1004e854963d00264dd2411c12110455c5610a9692ae27196c319427984f214c40d755f5a19e1232a42d69721a60004afa8824900714a4a4241f183e2547c2a381b08e4f1a8cb498727100620aab88c14d015d5c16b828766ae1f11c40a684d2ade35bc4255570d8a560e9a404c7dd101212da85cc03121714fc61f693f0a173075c85c5389a71220ba3f2c38b08be1f94acd54a5a57a29122dbc6a10b6d455691d91550b71208e353848c8f2716043c98822901b00d4a5247818f022032935d26b0fed5c2e46c818b11c95c26067843aae0f0c6408556e5806a3c1a403c42d027612e42318113100a201c3be87db2dca03daac3c3932b0d510673594411cb15c163e7839cae07104c6fc57018dc238d295dd2bb1bf95bfe71e81131c3d3e2608f8f88a26b187489a56fd82223baa889c405086d0d06889834098e7047c63956fb823e3d02b7cc0cb02ad5bde2628436adeb1b24b3255438d7a550ab79cef702223b8ab78c46b025935c66b8811f022235ea56ecadd17462e742ba8adeacaf196420f862d0a853dd6b2b8f75023a3d92b77c11f1e895bb69ef810aadd7104c7a2567f9dfe04747905259acfe13c43b187cb24b1480e9018efea0430fbc9fb4faf9f5e04740918fd09f5f3ebc08f9020add3104c7a156e780ba0f441e056e580164572b71c1391ab15b8608f8f1aadbf038477f56dd826e4622b6dd24b264d5b669b683dcacff13c4b3f56d78c961b5ab6ac6a523555b4e5c6871b16ad488627892209f1304447c456d1823e2112b67cfd102323d92b66c76124055b2e35986329ae335c46c456c980e2587c3ac543f87ea118c0a1943ead8f2bcc57c870f15a95b160a093c6ad870d7c2f756c1823a3a02b5fc12902160c9cae356bd8cd6199c2cf56bb84ce09ac0d656b9823a357aaa2c1292a895ade206937aad6b047408f8da2ad6713d43a256b19ab65abe08f8d64ad5b358c5708d66ad5742dc33f864f09515aa62168fdcad4f0f3cae556a58ece5a8e8b39578a3c71d848f156a1879e0fe2b4fc2131ab95a763eb8762ad37448c047569984d209ac10056978b46142c2f992a6ad2b1a74b3556938d4659f2b38d67124f14fae9f585be8c53155494c92c70bd243a421b86290ded5a461f2968fa19a122ab46c05d07895a2e31486d2ad130c8c0ff45b78b4617d42db47ab8f563d0ab43c5130a163c3a9fbc04b27ed5a160918f48ad07104c82a4da588be3692b40c4131e6959fe232886aa5534aa404a567d8bea585299dc507267559ee1dd880ea7d700dc9f5447b810e1f4c3e587d5105a1ebc3b685bd08f60252b3cc74f1ab959de97f810caceb1dcc3ed9170815304dc0544c51806e104c0918c50aa17048ca8556738826518ab38d62f0f9559be3b287cd24b159b608f920eaa27044409d9512a41f1a84907566b806e128c253840d021e3142b34c4131df1599e33086630bbd59962358129094d56de02795b69a27322c689537b89e24deab31c50703c64602b30d09d2341529e0e994a72a8d597e27295f8a6fb10fc9be565d822205c2b2dc11f2b631384ad84ca588e23292b2cc2071e21595e08b81111f5d434e2d185f321a52f961f58be4acab076485c414b82964632a6ac11129aa5922b29c39302fe00aab28c4e706ee05d2b27c2db04550656301819494ff15ec53f564d83921592b25c46b021959260889374ac8f194c2a250d9a1b253c2b22c11126ad590e2839236ac83044477f563f8b4658f61f88be4a90700cc86a81d9290558ee21581372bb958e610686a70b7d39061068e40819b08e40be80cd233558de84e9186ac6b1cbc8845633838207a2b18c35b06f958be3eb959aa707168c9c1562d8efa4dd2b15c11302dd58a69cd817681f70b4407d56278b460fb43d756258b460fb43f153db8066432c289820903a61f54862876127b54ffe10686a727fd1be61af86f8819b085c0668200ac4704ec23184bcac434d1c319561f8f9a49e2b0ec7d50ec247aab0dc1b71e1158660bf850481f304dc07c561786ee1b8439356158b4616eab09c5a31ad95846aa58d5eac1f07348bfc041043245fab06c5e7078d09de0be821704ee06d22f8c6690cd608e42f856038b4617dcb01526f87da49bab05c44d02dd49be2a5926eac130cdc0d9526f8a1617dc2d1839b254e214c3e9823f24dd53b600290a929d9581e1ae833106f53e7e289850b1f3d581605e802aac0700e42898209254d5806133826b036557fe00294ecabfb067c15f833704f957ee14d8156abf310b425c55f781960a9a903c20d240d57d63eb923aabe7547c5ce55f1827657b2af7c21723354f062098461022a4f0293ec257026e49f2af6c113239157ae11d918cabd3)) (q (ReplayFast.packedGroup 6 0x2f5e16080ea9733383c0898e20972b1bfc57c4b0397322e542b88b96820b5bb4082457b8af615dc4674aff91a226142bc897695f72bec5818bd915fe2f5a61ac4830902253253aca75185e30f40908c3494eb29d4679811d199529d608f8123197129c6bef8a7514e212d453e4a75896612c453a57df944e28942578a2ea82f1a4ca0b57dd8c023cb2be2c3bb0871405e80b820d041e38da0e1c1c32f895d960e080ad2ec954be16594cd00fe54babedd5b5265245729bac139229a4dd2a03c02f280d4dbe0a084e108be4ad2400d36f10015f6627991e4afaf13a43508ca6a3571a848d557d580664a12be9c7d50ec255e292cc46524b15f4610d950102fa17142e385370a4a5b6c34991b90c665f3e23983e8a76f00dc08f93b6af9b00cc99c9196a61301541f79308af9719ec86f864b0b85475e9fd811f23ad5f260a093b8af8f067c35757c5837e00aabd6c6390aee19caab8c5132ae15b2e0e0823cad5300dc9c490d2a7675aa47e541978c7a4ed49d98848832317142e385290a3e5b2a036c03100d9001e0cb8007032158b634c93269b2f58b4bd68d96ac5b07540e98dc4abf3144c2869032a57b45c495e90ca900f0fac403514989ca118c09d83eb2bf24524402800b2c5943febe28fb88c33186487f568f8c5a189c23b4f9f85921a022dec7f922c216f2415d68f10553e361ca8f9f2f8a3f7a3f2c3eb0fc92bfe2b98afe97ab050409c8f8c95f72bec5ea8afd0ada2c025eac57b0aea2f5257dc57d0ae215dc57d57c5af8a3e842878fbaaf8b142c2868f96af8716348a243bd992a00ac1de80d908755f060c58f0eaf7f0a6c14681e6ab5300ccad44829905242c2bded3cd0b895eee9e691daaf7317bc2f481c90ac55ede215804901454c7e1f9811f263d5ed608897b4adf352c4b7c57b5a29a1d8ca5c51258276044489294b8aec300bc94243538f660d4ab82c655220955c61099704847708ec0574bd388ea11cc92746b1a5ae1d643e695708d5f0afc13f46098d5e18243584b2b89be3eaa593c70f17a52a8e31e913b27692a7e385870f16092a7654e8b27153e12d45984a9d96562a742578aa2965712c42598b2aa1ef5d8c87b976116e95ece1c6852326415ec601f83cd00ba0212bbed77d2f5f074cbd6c1d91e1d5df66d381d51b255d8e36f9762ab0f0e34ac34be587162f92845c3f5211505fe292817eadcb047463b4b118c922c421a9c35305a509e60f08278aaef00dcb7242b9857255daa10c0cb28415b4e06b977c8ef7022c3bd4b91ada62e42bd5c76328595ea63b887652a8d5e9e0ec8074af4b074c0179563aa8e428c3b3800d2ac55e8e27594cea9db04e4275841308c247cca1c94ed0fed5e86891942ca80f48149fd531fa63e028c3b19406af3f10349d1579d8dd617a2bcdc65908455e6601b935eaf2f015437793098bde17a4116854926115e562d183f10621589e1c59626ae2f147cb8b417f82fe156428250b3806242cc96b53cb8b464f2c85857938c5a14fabc8c20903255e3e2f490e9243d5e360219598ac3f4a04b0f8770af17080ca3152afa1ca4abaa2ac5a328a95e262fd822f23095e1e3029114abeb104c08f944309d657d2bc2c62d0c36108ab9ec2130bea168cb9e57838ede48ba9dcc3f5277152ee1bb80e1297548269048774af030efcbbfd2c725915df626292c8a3ff085c8ff577b9cee17dc73c5049aef641043029048aef7180c3009044a4cb54b493285f30a96168c1f685e0aef30c6c0ff52a9806e4aa2b04d60903615dde1b486f4a917522c7135147a28e3ca2bbac65322421512bb9c207041e400abb8c20f1e5d5dbeb818df4aedb18c421c576b86c207fabb4c44f13d15d9ebb090f717c75d845f15763aece43dcbb09762aecf1c1c387870116ed5d961b3823c97c71c6c5f157618e421c2cbb057638e0e1bfc5b957618e2e2f82baec2990c6210da58cc7070e1e2c62b82c0372e0938bebae8e2eae0b5c1404a575f9e5e0824713575d8a16143c7185539aa720292b51d6a30ee55d6e235966ea7472fbc08f93a3100200049b7c76d27f14aceae783cd00ba4f8c9b75149a2ba4acc8a4575986e2554a1bac507298105de1ba8176a957549c3b986df0fb652ac2685757826a46fabaac47126d9528611494a0aea742ac85f5751802e019c96683aaae9f168c2fb921cae9b17dc903574b829a13529e8c46d08de1bbc2e385c50bd21afc9e856cda4f200cc02596cd0fa959b61149564a517083caa8876b0ed220b4866928b07c659b2b06d1f903294dbeae7929102051f9e0178689a6de53c22d6c4c92c1913ee27d85ad0d121f9aba4c7690f125d1e27295f0ae8b00bc04a5743824a54ca281c1c70a06158a93bc139278d16f693b85bca56b0fcc21692b529515d0632793acae7f0b24326873d0cfd2c46157827494b318c430f841e94af14e4ae64a55822e39ea4eac99b13ae0bcc4ea42f796220bdc52c8a5505d6295a52cc2fd05e229625e8d73f2e822d9c3878bd0ae831c343928b78ae7f1c8438f870716d55cf6350917cae770e349c2468d9dfa3d0c08f8dfc85a71a34169573989820fa2862c1d321894fde08c808e880f012c09c9373000a4fda069c40701a6030ab9bc64f0cfd5cd603183c2ae630a5c14597312e6a14b40f7573584d6099c113934f012e06d2b99c42509455cc613582670082) (q (ReplayFast.packedGroup 6 0x12765af8b931756127422889ef0e464c2c5718251174d127617f830114d22eb42258b81088a128432a985681db112cac28b81173606a47f740c9889e2e0432e849d30b101e616580c900f203b2c2ec3392f8d54660cf9518b0b711444f758598892615e21183ff171561560c38158b0a70af4195837ab0a309145a9984f83ea2cfac26c465094d031e06387aca4473d0c6fc8d6524463cd2934d269015d0abe157957ab0970b2433f5581ab021e8ac24c2bd06560df2893c861224d611e2f481c90bdd61160908df2b08700d41088090a3ef4f3c8fb55f98a06158c1c9802aa0bb4174bda8f82aab740d4afc8ff28c171acc2e1451d86e20474aad45198a32182c28e584182824f9ac1fc03f075148a6a309228b07b137cc1dc41313e955c60e09570b07300dca78583797922f2c38b8b64a7c7040c20d841d2b9e01741e6803f08d260cc94693e30c6560d686f95a50759003e85585a30f5e003c85f48538a1e214ac19c66d0cd60efac18d3a90b8560be92b922eb05b07ac4d9582b88ce11a492783a7083a60aabd2c2072f4960ae91c85530a0a00841e1582985220a340ad58278d8e5782c12c4732a19608ebbc809cb0430af416281b2b03f00a41ac981d86b60802c0dc229303360442e35817864207fabcec393072214c42c3979d0c65605635986bf2371604e2c285e8b0231aec36691b8b01f060411881fab01b5efc919580b83a600c49a54c878852321a8ccd4232331602614d828d03dd4cee01b86d12ac2170c101933aa61f132c98741bd837a176c33255f786e6081412b553b88ba1212a0ec5a328394f3610790b1104a20bc855876d217e0004a7852eb8dbe17ba8c7c20903a654ea640d6db0b8d09de16281c103cd070e299838d008a460413b83092b9a100c0e181ee98eb011493a8c8085c743047e340f5841e03d477f414385ba47fa07ac2032e424bac105820705c603d4883852d2a0214e429b8525045a3ee41688fa7198210a416e8edb2a1a46e465a8fb707d248e420484051f6a050c74d92fb1f7a43848c78d85005e595463a8fb2a31f015c8c7414382324cfc0a187710efa21a265ac46d07d103d6b908cb51f2a3e5c29185352bee3a5c8ed85c708ba4f3491c869d0d761b1c7ce8f9b27523e9423984df1db603d4244914d0fed5f3e8608f98abef5c842958f0f196a02d46c091db005e4f34afb8fa32caa3e64bf4854721c207eaafbc2390b8e472ca2595c485c7080cb9092eb041657dca808537301210a41718cb92a1a46e4be758099de6141c9aa956119b95d9e29497670b8d601e202950c951b10c427b4a7d94fa2984531870914b929f653e8a8d0e2229ea53ec70b0e4629f29ecd50124b64d3c296836127b21722c02c40123b5321ea80817d0a7201146435457806e515ac01c3f3045e1b842f255a983b21576019855ca50f012cad4455da50e4b5a033c0670aba0f0aa2bd32d28ad60062008422a697012c9a5553b8bee54ea9adc0c901d54bf601a92fd26b545562d185f322a950762f9941cafff013cbfed5a300e15fee1ea83aaaff300dc08c846128715fde35394e8aecf1aec31955f7840e3bc21bfc3590e760c741bf55bb86d21a3ca0493850dad569e3959408a82b0ad41a5c15f06952176164867c8c1f1914139875310ba1ea43f79415154651ac307850b083103461b380d0aae30d9cafb54818c9e56ea985c2cb2a5e01fca668185054205642b481ee8ca30db43a097671e490b0e328930a85071944161828281b30364a40546587fe51929ecc32927b1532689985c6a8674d3c29c92d30942569a1bac40d06e94f7e1f184dd286532be1e883f898c3126c20f4c5d882655c262bcc61028204ec62e93df18ad31866308d1d02724f7c657426d84d209b423894c8978319c42ff842d17815fd6bb1976716f551e630f9478afe700bc8be485990b2465abf8c02f2ca95fbe01b9696afdb1384aee57eb8872135abf4c3c92e695f9e8cb90a521615f9611783f52a715d4e02a9752afc70ac455157e1879243aabefd0bb1e1d5dce0229600adff0e7c21056ed8726519a8acc03722b20e72b67c391071a129c2134f65adfa3d92a33c38d0b8e151284fc35b07053e261af873307052a2e5378a7908fa2a2a536ca6d1be92bae66e8aeb1bf137b634a90c29767188c2114af79dea04547704aeb9bde04546f64a6d9e52047c77a4a419f125b3a51bcbb314d928d65208a37090211f451a4a4195d62bdc23f8a40a0335dcc73082091c55383e0c081fe946f383c51b4fad87ce00aa7c3c5a1213e16627b9c46b08ce030a541d7bf0705287650e8a3694ef3d2408c8e0294db2a0c536847d14ed3d8e17d86ac9137226c0154a43912600aa50eca43096628725e2c06b01dd2ee62c895689607009410047c98f922c0a5cccb991e412ece5d9847f09022ee25d9cbb309062f127b0cf631ec23ed40898f789ec7404c7b881151f4d3d86090811b1ec1383e573848315ed2e667ba8b9899e733ccb7f8e0c99e733cc7b9811d1ec533ce08b81111f5930f633386690e7d2f665ec90191e412f6635286a320692a1e5438fad1ee6045480f4a87950e3d8c08d8fce950f04840898f8694772a1c5ec8a3b0ae228f25ecc57d28cd2a1e51f8a890ae62a1a082c35d020a054a5cfc30907b91f263e48b9f0aee2e7257fc081213115ee283857b15fd) (ReplayFast.packedGroup 6 0x11342278af492ab25344aa8b4d87220e3c228844510f252cc4a54b3f871a1082598c6530a792cbe21684dd12b12c962098f48959f104cbfc4acd871a3cca55cc891122e0bec49a46b183ae1ac2551c29122b529de9d78454939f00fc236925d2f360ea2403c465071a107420d91f68f8700a40ff47ab804e041c192810c8f530b6c10f94348e8714b46fe469189ca201a26fc5250a6e14e4296948f0b8d0cfe147828102f506ae21b97550871069e19f85c12e42069c363801726da1d0c0d5433f8a5a14e419f803d07b912060258bb683570f1c33597d0834f010429681a71bfa069c29c852d0a0e52244e7852d0f563d0a0d3c5070b82069cb908691007a00749aa83e90356137c08c8bf30902356226fc9cf007a35920d3c53918fe00742e083e9034e5c8424041a7803a0fa422e8a770d22069c4e7803d005a14e434e9147035636b426f8dae8357273c329801d28461b5c0d58a76834f273c0d38041003a14e42e083e908e21ea48a387c32e422b323e1c66b0cce04bc51d47a9803a0fa401e802d002e1704283972107362b3c3d48acd0e861f2c1e387d717e632145228c9c8d2301042e097210d2230ac56646918a7201046fa8653139e2a8c34886d70f8629dc020802d0d3a37ec22f983c94ef010470189cf008214e42838f3326aa29dcb428f2508523bba240c69130490cfe0d38ab907f21704592873715ba5c8419f434789020d1c08e81211bf12c9655c81a70a5a1704b90833f2f962b7219fc33f24b52c86c23911b0bd10cfe292852d284e072419f911a95730fe44e78041003a00b4296869d16422c945978c4118862ae2597c4db07d21a3422e94e8964b273c2968f4296430fe44e78041005a14b434e8f431bfa136c7a5845f29d21eae08c87ab08523ba219fd461067d1ea63d48acf0bd12c0e1f583b4867f0cfc9b686912a192b8e7428a451d1d2b46a52839a89bf137ca74485d8e722172567c66b159b007455cc3e9284611b4a86446f88de5432551c01d07d1271e2b198472a3d1fbe3f789c716621c1c59749cf939e0074ad983f894d3082c79249cf8b8214b429c803d0da2006cb6c846b2db5271e386871f166d1fbe5998b350e122cb23d4c5c12e421a3c334801d0a7214b42e086532a1a32d43d491192b051f0e01e80410a5a399469c8e5f035718140d547a98cd21b1cbe847a78e56445c1469108867f005c1e0840526d906ae2e09561034e076456381ab0082149429681850ca65c8419f833515ae09043d38acd06d21ea219fc2e7159e007451e833f15ae0c7442e8ad1160a50443d187b30f862c1c1af87a98f5250223e1d11125711ea600e86691bda0fa219fcac706da090419f8acd06c21e9c1f4940908da44323d3cb070cf62a7a3a1c66d0d22601a372cb0302151ab6acd91e30fc119962fb820f2fca08bc00090d8846f08dc10081fb05b208aa328c3cb253118f61f69266850f13e440e8615050e1992307c68f0c961cac36a4609851a0a3c0569829047a12b42e686e485831c6416044c586b646b224ec2232ba1077e0be821703bd12066358dee8833271c226845116490d1e1a396e1308a38ea1a3cc6b1c29016602c9604860b1ef4189430388e25d2a15bc2b703b61e9c58842d58c1251a413842c188fa18220f6c0d72ded032607681ed01922eb419e830281930b540648b4d03da0b045d58b5f0d3a0c145a983250ca10c1638b93b5108e1ecc65c42d5975603245a681ed05820b545af833d175a0c945a983472b020c121fdd78525210c1631e8b5f056a09ca16ac2c116be2eac5d384810ca103260f68337058203b45d58b5f0ca244e406489ee83db0b045d58b5f056a29a424e8bad0c6e1c5c0f68b4d174e194418f8b53068e0c143398847109221443d988310f8e0b547b1811506f10c162b4857d0aee15c45718b9b17420afc0d281c503d107b65d580ed058229a424e8bad174e2d7c38b8637056a07b455c87c3282907b638b8637056a07b45c0848304e651ac30787a915460c142d48b9b0fde15a41fd861d0c5a14f41ca841883db1c5c31b82b52da62e2c26282b92f5a4ed45718b9b0ad215c422481a3174227bc0e284ff0ac651340f644c5856a44ea24ec2c117562d7c15a8ba70e42120424e8aa316991276c2e825115c512062bb84810ca62e6a240c5690afa15dc2b88ae317362e840d185c124e10c16227844113de2e2c262908c85832d7c1828a6905822eb41768b5303ea2cfc17f8b4d30ba091457143078b8248fa182cb5f05ce03b41608bad0607127cb8d42c185ce0c041778b4d16a60c14a8c8ae281db2d7c24e8b4d139e0b0459080ed06062eb418382ef14d22d4cafe8ae3060b0914c274303a27261745348ae305da6142076c2c1164212745a689cf17562e4c07683392b123fba076c2c116422eac24e8b4d01da21244188b5f17261c8c5d687430c6e3c9418f833716a629a424086ac8583273c5d5849d169a03b442887c7109220c442387b316be2e4c39182b506060b045d687431e4a0c14534832116a632e61a3910a860b1204304824b0b6a2b8cab78b9a85830c0c1608267227229a40b5834b06f22ae41a4834704962cfc5a98ae32ae20c8c65c4303860a0c0c5d6913914d1273e8c18b9281db2e4cc2d8b5f17261c8c4e78ae301da092c59049cf888a273c5c54fef88962e024e7c07f139d))))) (q (q (q (ReplayFast.packedGroup 6 0x250c1278243049a249447a88c110d70b1484f44fb89f621ac49e44fb871a22a47df84fb07ce0e3c05a966f1cfa1f6492c93b3295121ae1c688a91f7e13ec7ea927b09ba1f2c7ee83e7016a21ac73e48a989f60f9c1c680b5127a139427588a920723b44837803710d64d7c3b18f8b292e50b4a788a69021e1ea483b493d927a02144718083118e09344b548a989f602d41c68f3307ce59bc3b887d91d220fbc02a93c72736058442047ab88c64ad2042c0bb1c0602141f380270f5622a420696bf11522c9456648a9af162b32449d4970ece459c01b81b68f573bbc1018acd292e1d9c3e795931e0604445668b8b1e9232141f387ab094a0fdc44947ab8f563c0c04283e7067a0cc425183f701d2249445488ab02c621da642c0b50f552e2e05d8479025e2c9444a47ab871e1eac1018acd28c65a0c1018acd28c610341c787ab1d96346c68c8f03010a0e4c1c895432b8e4dec82e47ab8f562b34042821f042e3b643a78eb08f573c0c1018acd292e1d8c8558037010a4d7c9e381370f56087c10b8f910e9e3dba3d5c3e70f5522a60428029003a008c0138a43128602b419888f5049224920b2c165115e05b445446afa27a170a0aec5710ae62342042c15d190a3c9405d8381010a388c1b886af0172350c49283f7009e0e3405d8e4f0066388c1f38391071e0384942957910ea39b43ae94b32e1e1e242698e11026e58aa357c0bb1c460dc435783f701020f6c49588751ce6114430089332f9639da357c0bb1c460dc4492408582ba0e046428f2504062e2c1b88c430d5e05747928203190a2e2c1b88c43016a04741c68247010a3b0c96e90ae810b091c0e6801d004600dca4b956d266e1da476b87890109310e1c08f2517160dc405d80b9124a2e2c1b8811d071a008c1fb892b188607346518db5292e518c3b587690f3e1e24129822d015e04dcb054ca3a646514a621cb8b06e20fdc45f824711e602b4454816501d221d25c5c38d005200747df803718863644978930d03b25f347d29463039a3f8c28381b326222e2a621c38d1f7e525c3b18037016a39f499b822f1945057605d815d1886388a0aecc8504060e346218fbf006e525c3b3916702ba02d46c8804f28c6250c03783f7089a25aa0aec38d1f7e525c3b190ab02ba39f2651d32d1fd132161c78fcb1886080c1c780bb1cb60e3481780371f963c9408e80950ec642ac1f3802707020dc46428ecb1946419c11793b911e604dc09c81f5021a3e0a651c203071e02ec72d838d205e00dc7e58f25023a02541c08371190a02e43b487890ed61ef43cf83930052328c45f8253045a17b48a285890402078ca3b82d12421328e1c7838d205e3f2c05d8e5b003a008c0e6956d20c602161ed83f9010a136ca954c8584060e3c05d8e5b071a40bc01b8fcb1e4a047404a838106e21da43c4876b0f3e02d46e08c8504720e3c7e58371016a370405d8e5b023a008c0578137234532161c9838f20ce321447982470ba622fc4978c9f838a159a642c38f20ce17ec83185f720ca0e4c1168bdb04a624bc0e985d11ffe24dc29683692212170a357c8bf0106249227dce030177007405d86af09f60e04114971d176f0cd42e346af8176088405d8acd003a35fca5086af176d31a619481fe976f0e341c895870b8a171c32984270f862c9447047c3849e092c4a18595119d1abe6bf80bb016602dcb9894ff071e606c68d8b931a4e430463444fb81760e4427d8f250f8653fc3578269176e23742e285c70d2644f41028cea976f088405d4ab9922e224455c82f32f8e240a357c0bb122e088405d87c3126253fc27d8f2511ba171c17886af176d1f0e27d8f250176321446e87c3122e1714498958705e209340d288be990b02ec05b822703d622fcbd78d291bb11f0e13480b701760e4446e85c70d26171449895872a1a093414982a303de22fa27dc0bb003a08a4b8e84fb0652171a27dc0bb04521f0a196d817035902ee05b84fb065a3d6c05d8c851e4a083410c88dc990b02dc27d832d01762b34aa58c84865b0f9c014801d070254cc111832d06360cd413281b5058a0e0c14f829506be602434d8531237113ee014801d09f60e0410e982295070b1454144fb81662b3405b8f5b01760e3c27d8fa51ffe367c758804f126217dcabc95a3202113ee56683e707260e34104851311ba24b404d85451122194c32c8935124e12a42418f48870f00cc1c790652ffe4d2c84340bb9eb6355c0c280b7159a32e479295332e86552c08780b31e0635bc1c3838f1e7e013ca418e91193e328c7778f4901120fbc93b813908c2101c9b9877122ae05b405d87f90fc6144427d84889aaf355c6bfccb91e49355e7ad80b7159a0e3c6d68d911b82367c86592c30f9635fc85580b324ee355a6d6cf1527b62b3265cc3711e052e6e1c68385071e07ac65c8d2917362322694c1d903aa367a65ccdd920c65f7c8424b9bad0e2e6a642c38d08422c944934c6b92ea23242be897685e331ac46e82f1120531ae17582e911b105960b281631255057699691511fd1041600e8027013a227c0ae8169116224c418c8aa30209310e792838106e224c2620d24b237130ae12688dc976f093445f4ba18b8a171c925913c9737143c8074b93a8c234a25c5c04f005200742cd85490362080c04887630ece1f5c8b39247076d2e061c78f3e96a7) (ReplayFast.packedGroup 6 0x358240bc02930390c6e01488fd07020c6c014864686370e0400e802905920214c11838d005207fc18d82db102d2e06263911892f75dc4baf493d92ea16d44c3457b8af631aa47ed09f03f523c68a38df48c8f0c740ff42df990a0e3416f8f2c8a3300a410f81fe862f0c5c0ff42df8a32191c2e185293096191c2e185290b8e14641c882df11fa23c489e829f1a4d23c6478838091fb146447bc295070523c62e3831907ce447434d42df8b8e1464042838d05260a2c8dc8381066208a416f8817a2862b42323c51911fa073432388171d86146493088fd071a23dc474890f047e061c47d8ce119c623c247bc24d048e427c46b48f1b02258c2323c51900520ccc32382c919d5191e28c8333197223f40e685c1190a16a40428393071e166c47885670bde0d6cb189849055223dc323897b12ea1c1c4bb48f7921e2444383891491e323f40e685c10a320e4c1c6838f06be425cc248d2911e2091c4ba87538ea6243a478c38d11ee23c43a9c18b1e0d146628c821f127a1d4c47e481780520074ae04519927a23f428c875391ba09344984519810a1d4c28c821b2ace13ea28cc753127a23f464285a9010a0e4c1c785c1125a24c412385fd170223cc0c285191022206441a892f212e3e423a9c93d11fa32142d48903055a3f742e0892d0c8f062c3238519102e1d4c13a4fdd8b8624f40428393071a13ec3268f83291d2e06042839304ce559c27d88a90b822e0433492f89f234c447b74f8bae16061c0c4890a9f0724942c884fa9b5b16444a3493d9b5a23f4128893d06da02142e18ed789f616444a14db587260e342e385c3044a2e6a692c3392d1124f649e8d25071a31fa49ec38d1b6a33bc49e4db586e602126abc44112b134a6014801d0a5a06ca692d727302124f61c68f1718f6604247ecd2511fa199c76b838d216e4c4414582cd302222ec69488bd05d23c5a47eced71a4a23f46d68c850b5202141c9838d07220e3c7c1893d212e0da42e2859b281207d4c2e8d570e461c844b584c312be110463089529aaf25dc4bf8921122213e415582e90c8e355a49ec0851dae36d449e4f839dae36d4042893d1a4a17046d68529072600a41c8910d03fd3b5e6da88bf1a4a02144988ed71db222a276bcdb51a4a22fc49888fd010a0da4a048ed712663b6616690b69daf0e341c8871f1256130c4948441124e318632a8c609a4b36d46d680851a4a3b6427d4d259b6a021476b88be91fb36d447e88bf010a00a4b4c82011a4a3e0c69488cf0e4223427c1c0851daf234c38d88ce9a53199c1c9869325ee5b5a47ecdad072600a4b4c82011a4a23f433385931db24be434996d691fb349401482011b6a36b40428393072223f44998f6f213a446488694451dae24c432a871f124e24ac2618d289edf22a449848fd9b5a36d447e80851ede24f27b8c70b13113dbe692802904024274a2285ed0b1e09244a148fd9a4a00a4100808511e63dbc47f909d288a23ec2f687210b1a23f27b7c70f11f53d8e1b591089db3164c2e14ecb86e60ddc7d34db5805236d41628ceb1d96578276bc5ed0b12170a765cdb5058a00a4c0f837d063a0ccc0ff4db59d9623546da8085119e1c1caba88d09d973b2c6da866906be0df4c0883332e413b2e6da8ec385260a2c71dd811070136d604288d3119e1c4c38088d111aa35fe1648f8899d335fc67488d29b5b32141c68f2c9aff233c16289309aaf145440b875304e534a6220892899d758c4675837c9a4f087c1be4d258052087c0fd4ceb86b20802674c71311a132e614790ee9947130c21a4b9392fe15dc4b9415d82ba2e4c4c24c858ad25f2c642456f8ad615bc4674c85810a32143028984990b19c40424c438cd21a3c8dc447d88fa22625d0c38d071e33e42a58d08973719342a14b938aea233a5c5d4611a112e06042911f2ace1a3c4544b25919e062c48744fb89f6261c4c2871712612b36566896d12de1c4c4b54ad19146227c38988a0959b2b344c3871f13152b3638c8715130924f645489890e162612484c9090e222452454c8a90e1e1c844c648a9926e1c1c49944fb870e24d43898932870f1c8438d898a84f71c844b640bb82323dc2042cacd04f63d6c05d8037010a1714283933901760e1c04285c50a5a171c01b9547012233a4675981114d102ee1c3827b010a02ec0148391189a313c5d08e76870f13ec05d83871a8600cc739827b1cee313c626838f170202141c885c50b8e561c283950d0d1e2c845688e78870f09ec04283871fc634946939085303222a21c3c4fb006e2e0404283870b8a171c283839b0faa1db43b0949723f629a46138c2530210e1e27d827b170202146ee8b9b03b25fc41c3908723363b6213dcb8109f602ec1c6893d1c9e388c6a1803304f6141cad5839a84f702ec49e8b8109f6350c1c68e4f217638d40278033189e31340428029003a06c40da81cd00e21d643e68399081a2e2c1068f2504f62c925c5c085003a00a40d884fb11be0fdc87180e90832238a49ecb8109f60e3449e8fbf0fce36d2592c143237124f61078085006e2e0427d8091246e1d3ca3187670a0e459c4748c430bee16bc5c988ed164a24f47d24b25806e2e0427d893d036e367a49ec085072600741c88cb72a862c9227dc38f09f63cfa454ca69010a24f479244fb915213ea49ec3812e4922a604283f711be)) (q (ReplayFast.packedGroup 6 0x2c4042818909f50ce6100821d21390aae1f3802702162e040834283821e0f9c1c6839111e2204c2544189816202140c482ab04ce195c62188a91ee2099c32b8c43020a043c05882df010a007449b870912560a0c04e83390db245a424d8875089e249a141c027020a043c1f382df0506042c1c6914285e719541c68391083d0aae05882ab12060bcc1c68421124e113c22088752abe24a2179c0850162041443782f31edd21be1c68c7a85e71a3c334810f07ce0e4c1c68391004e550c8dc8655094a428478b810705e6427448b42ab85560cde16f86d9020a043c1c6801d066e0b7c36c8105021e1d4e1f3802728550e1e1c6810f003a0cdea9b88f0855702141c68ecb07260e341c88c7f15a1062608280b107260e341c8893303120cdc48882ff18fe31ec1554337820a02c449982df07260e341c88267050624841768c7f0557550c78b42838cae1a4c19186d483130b7c36c8085020a02c44998387021e0f9c1c6801d004e261445490a1020e06244788327013906261c68f29021e0f9c013810b15ed04161418189020a0aac0588085066e13ec3908723093e25aa19bc283031204141558085066e127c1c3c89912d90cde1418cea865b0e4c1c695d685070cdc0c4810505560b7c0428283093e183c161c86f0e4a1c3c4b84283865a0a0c0c480b105be02141c9838d0052007416181b31a4e193438d88a085870cdc161432d810a06240e6875306590cde19b8189010a0aac1c382831a4e1c6c05882df07260e34014801d2c121934450ced70a790cde0c48085070e0cb61418d270e36328a141c32d05060cb40c4810505560b7c04288a119d6127c32b912b066d22860148fee865b02c4042832d09f60cb40c481050556021424f827b913209ec4b548998e4a1c8c4c24337866e25c4385896c866f1c8c388898c865b0cdc19687538556041424f8189010a3b643a9486f93121c444b54753919e1c9446343878cce04141c983910677550c14590b6865b0cdc32582ab020a127c196850703120b7c042838d067618ac67086d5067a3e2a19dc64b0cce0e4c1c683912a8646e430786931212062c7f582e912361c444914337866e251c19d90e311a50cee0c48251130d0cde1968189010a0cdc38d838d0ea50cde0c480850e363e42196c189020a0aac16f8085065a0e4c1c6849f066e591c4b3872312ed0cde45089670e4a25d2196c189010a0cb44bc871b12e90cb6042838d05be0e14058818911420e1c76b418981620b7c0428393071a0cb40c48545070a194c7c14189816224b41968105055602c416f8085071a24c419b893509f616bc7fb833b117e062c0c489031a52237219dc0b11ffe439a19bc39300520e4424f892b0e1a1c7c49b89330c96183c886886e865b0aac014801d065a0cdc44c833b067a06d219bc38d010a02c419b893505be3cbc3518f16913302c4196808509f631a4988889898d300a400e883f25450cde08282ab01620b7c042849f125624c4386871f126e183c499432d820a0aac05882df010a0cb419b849f0ca61b54495868f114b24dc3868930866f02c416f80851f0624d41c68f2f0d460e4c80a853d0c9a19c4499432d85560cb419e80b105be02141c689311f064122196c2ab01620cb419b832123fd0cde0428029003a06b464784fa865b0ca48ff410585560cb4058810518d224d2082c0b105be02141c68fdd066e0e1449681052ab50cde1c6808505be3f747618bd901622294450892d1ffe22fc0c58189066d3ffe2cb8924866f237419b89029fbb229404282df071a2f6434e80291fba3fbe19b98169fbb02c449882df071a412444cc085005200747c189250b2e06ca196c2ab071a021416f889917b20cb419b88a5042e0e3404282df1d861c6c4508975121e062c7c8cca3119d3b0e7fb86a11fe5328e87189428e2f0e441c78ca2865b021438d82df065a229445088e912ea16d438b432d871a021416f8bd900520074196838d010a0b7c5ec8029003a2294647981703692296042869d1149226644c82ab18d30b7c36c833d005231a244cc89919d536b632d854499d70214452c0b109f522661558899114a349c6758d29866e559a675cd2719d6244c16f88a112f2234c0c5838d1e0d22861c9838d1141349e16f8393071a349c3268dad0a79349e014801d262206cc675d0e3128d229644c88ed049e261a450c64d0a89226615582df00521b6432586d30d2621be19e81fe8e2f0e3479742ab81620b7c04288910e2e21bc45082ab0e3a1c4445188a506a7192c34786d285570aac446886f26222282155c89910de228438b80b111220b7c1c68391055633ac45186d90c960b9c21386d32836225434988a50c9209cc44783530f4533ae38b82df010a0e3418d48978d423ca2437c0b1112221bc0424717816222440428717114221be390889e8e2f02c444880850e2e2264392889e8e2f02c4448871722be21bc24d889507ce0e441c796ab052210e422188968e2f02141f3838d0722228c2548717114233a63278424997326144c486ff130d3216384898498d719542124ad198f6550a47ec32f21a123961ad96c2902f16bc472431b9e5204163508f2e81630db416f808507ce0e3401383810636555418c83330216205c1c182c9058a0b1c5688ce92286088c05886031e5d02c61c688831e0e3bd40e981050162) (q (ReplayFast.packedGroup 6 0x447215bc2b712921cc41388fef128d0ade15c82cd056e251c39b90b6856f0ae415b89431282174434e82710e02242439e893f124a16bc2b5834d2826219c41d86068573250c46082b9128a0dfc4a382710e7a31821bfc2b9128a250c0148737010a3fbc4a4870f124a0b2484f837f04010ae6460894300520074337857d0572168449f88ab128e20d404287210e0e24944a4835f11fa24140d997c0906b250c37e872d2b0a25242ea8847106a2502455c93f128615f434e82710b5e170c455873518c3094449248ab928625242ea8b4d1282174484142b98572250c04282710e421c1c4a389251292194c304c35f18860a2c1c142b9928623041f38391004e0e3c37e8c61124a1cec39a894712920ae4423885f22d623d41ad84f3086a24ec12688df1ffe22ac056860902aa0decb0397069fff0d5c25a86e898c3230412889428c7719cc31d8c6112713fbe3258fdd98863e46145955c92430e4c1c789209f17099c32b863291b70bf446d4f719ee2255240fc68f0c96207a7c4cad105e621e2499c929087e249a485c1f5123d120e2d8890a84f709ec49589330e3e24c2161c2c309053e0e1068efe9aaf21ec4aa955f1aad3dc64b6843f12c1355e2258d569edf18e42b68672926f24a425789369db32b3446a4ed785260a7c1bd4c85990a1c34383896c990b32144b54c61871a0e446304ec38e5e52d2250c655094137b632a8c4289430e341c884a1084d36b6487818711d135fe383871f12e117561c9838f169a157a2e9c5d50ba626222eac5d50bb625f2566cacd0966229a694c2a3052e6052693c969088a2572566c4ad095e2b3446248b3895a12cc25788b3159a258a675cdd51b4e1a9c6e248359032174441a4cb992ae16bc4a941a983522f6244dc89b114532d62e193930b8d328e01b937e990f261c4878301126131a60ae88cb12fa15f44bf4c5797c6062c48785af12252f8e46985af119d2d3600e8023004e0e3cc2395f90bd125de2c888a0929b09c437e8393071e2d342d78977121605642b4914512992d361c9838f121e26140ac8569228a2d3244dc029003a008c013889b0b5e227a5ecc393071a36b25cdc3930722099cb894b938cce19a43a04b81929a26145a6c94d12fa15b44ba494d972615ac2b889769213164c484494b87260e3c64f4921838a163c2b1488585220a840f7487b92aa21ec227844d12d921ee43e8649110921e64a5887b124221e24a5c94b1242111c4a6494b92b211344a54af795ee248c4ac845112c12bde43e8885088a21ea568c3e707220e3c21a843901ae1352566c391071e035c21e493d80d60f72491c449088e25b2490c443087e21f248dc3612a010d562ed8354922300a400e8023004e2bac44d4189831209c449a490987260e34450864d0346171c29e4817920623b440b88e8920724f447cc5b30b6225e2478c987071a171c4748385065a0614487830b02b1237613886fd128a246448282f52fc512c625889648ba7174c4c148a98ba223e2452c9750ae625ca450c393071a2e6a161c4db058519262258b4c84e719241394899872232d244bc21927b121be09b8c5690bb19a46f6481b8e1e2f8a408c3eb2cbd1eb601b839a8eab089464346e38c96217236ac3d7307d145e202930e89f70d7cb1a42718d3a09c220fc3ef2f2d0ceeb5e9230866f0454a76431b8716589215bc393071e5f0a138c08504e20adc56642df82162baa15bc3f704e225140428713128509c615b83f704e106367c588c91176063445c427184e225246bf82de856f0b7c164808504e23e2415b42df8312021416f818907ee249216fc92b0e3224c215bc9890e3225c2156c1a3070909d61c68391102509c613880850dbe32e43838701131509c60428029003a0b7c18d82ab04ea4c4415689130c9243b4b9f856904e2251a156c08506360aac13a86410e020b7c014801d21da5cfc2b4894304e3438c2c581b304e109d64ab870112a509c6042827112f2261c48988d313020ab40c585d1106a206c3d2827484e31b7c2f486610e021a1c4878975119e25f412f82ad031613e40dd82b72abe257c1fe87550f46204413886a30a2d0ade48782ad04be19844418b11056e3c4c3d186e301be1eb218dc31b0e021c0c4b5431b930e1c344b742df8312021449a8701126106260c4808509f60fdc4a342ab871a0e4467441898312021438d83f71285062627d8084820b0e341c8865d084d02c6042838d05be0414087818905560cdc4508f2f0162225c4c740b18312021419b831b071a041408788a1083e02c4382891305fe3c5c1a182db070d0c6e082810f03120cdc45080b105be02141c6831b12690b0e16188a4866f0cdc0c4866707260e4419d81890c96041408782df07ce0e3401386d50d26042c78b8ee102263bd2241c2c312550aae20f80b110de0aac49a8189020a043c16f808507260e341c888a117b20d0c886864f124e120c794486f8312041408782df07ce192c3478c430da60a2cb5542ab8312041408782df07ce0e34437948109522264082810f083e0624437948107ce12a41c6891312ae0bfc78b8f2908fe25bc155838690df21bc082810f0312228416f838d1133226479748a187ce0e341c88ce90951226604286a1071a0ddc7da486f820a0e3444381691de913ee27d89870e4a25ba27dc71b0e3a25aa20fd3110313) (ReplayFast.packedGroup 6 0xb4e16988dd1149236e4a98251124d22960428271114322940c442d3810a09c40c482d31142229603f871787ee1d22169c07f010a09c40c483f70e92193426f853c85570f9c2538b3e84e3021439e82d307ce0e3413884a7084109c604282d3114a19642e1873d020a1c5c13882ab0e7e0d7c01488ad2ef20e3c8d6866f1167453c57b48ad803a0cc404d923323a122961698895871a0e4421242ab85560b4a38bc73d05a602141f38029003a25bc38b898b0c9e0b244c3807f2e6e2ebcabf87330d0204144c088d315a2263c26885e90b22244c0d988b30ba225e40c5900a8e2f021439e896f07220e3c44a896329661c5a44ac73d010a11144b7471788a2221a28cc391071e133c21a410587ce44a4253810485a7021428c835f05a6225439a90b50e2e09c44b1898b0892221a44ac2d304f52246198971a896b220c2d7887e85a71464042873305920d7c169432d871a0cb223fc38d04ca0e1425a447d88fa255c451847f12dd11f661a847d1129146639e851900fd19be14891e08c8f36d4307c5910b85182645288c88a335314568887885870e4c1c78b81228a15ea042c2c300fe0fdc042865504f512c64b3892d129e05b4b34427b87220e3c6ab895510f625b421f94b312c10216161807f07ee0e441c780850882310c14c843904f60f6ca4a8af684f70e441c7829908720f9c1c684b0810b0214161807f07ee0f9c1c6872f15a209ec258d6d901022bda250c4a11aae3dc213dc2c300fe0f6c1fb80850e5e2b4457b8aff296219bc8d64085858601fc1fb808504f612c43048519058601fc1fb808504f612c432a86cf1d8621ea28cc2c300fe0fdc042827b0a3200a436c95050c8d0bce1c9838d16610b0eaba864b1fba0bcc042873d05850bce179864b0cce0e4c1c887370d921adc1fc828b11b61a02179c8910e6e0fe428c860f0c960f9c56884d1115a27fc46f82f31e3a231c49b8ed911ee09444c448c792d624ac12888c691ef2b3449b84af04a2257a179c8d90c960fe44ff82f315a21ecc47988f505da094445e48f5926624aa479c93105da247a46fc64b11221cdc1fc89ff115a0bcc28c860f15a214f446c88df227221e246fc5190052223c0ff48ad8c961464448873707f214f446c8667003a1ad446082b905161a042cb9601115a223c0c682f119bd22b632588910e6e0f9c1c68391115923762c8807e9123146430780850e7a237228cc5190e7b0fdc03f45198e7a1a3c28c8f911181146644880850e7a19a413d835f1c7609a4145851906f9224639e868f0cd20ae41c983910e5e1b1435f9815221a0bcc46f82f118022244446892691bf1b1439e86690e561b1cc0a82f319e2104c4aa473d91be1acc35f873d11820a2c34088df0d661cf446083f90d8a236e1ed828b053203bc7c4473d91be0fe4363873d0d8a0f9c1c8844111e60f6c56882f309a2236cc0a82a521322d22479c8df1a520fe436385d511e6605414590a718d23242479ced70881237e04284b111ba021229ec393071a164429e48d984d21a4c4604483921e120c46c488b860604b2444c89f1112091c44548ddaaea0b0a46dc28b06f523460898eec9183199c32591b8916b0ccc1c042f185e2245c46d8900915f0e4c1c69646911f007419e809b23a12236447888d05da2402447c2ff05d2223a456c425094922ae592897491230cf4b8d487787ce1bb42684867930e24d412888d2865b0e141968264824b0494b8e483b85fe09ca41ac25118551ece444889104a2227a39ec29f052a6052355c24704a223ca15bc2b7131519be1c9839105320a9435b463b851623da31bc22f0c0f00dc99b44b5831a3c3a258cc85131a35fc4c4444184f61d1c042434d869a25c425888b4869b0d3445784af11590d3625984b512b10c1e46897e311750bf61f38ad109a10bae5f188c885a70e0c0c442b987260e447c542b7930a16cc47542afa12e07ea13ac3e70cb25b3a0ded3c921e2452a0d1c653188501fe1fc82b9056e251403f81a305760ac443b890504ea2f5c49c80cf088224ea0d1c945128625243838085034606f4492873b058a251c31b86870ce6211c424885f106245ac47a835b06f60b9c35585b311be614c18c88dc837b25144a189490e0e02140d1836d0e8218ec42388190f660abc0de82eb120906f616989190d260b9c4a48029003a008c01382ff05fa290c46f849f03ea0c1c2f788f5127e252c0de894085d7250cc2e883a85a70ba4175890530ba237a157c34d0492093c47a88df03ea0b4c48c407f92860ae415b89450346181c37e872d0e6a251c4928637056a19cc42487a500fe0afc165890510ee0c0415741a387260e3c2b48571228a250203fc94305720adc4a286070e6a249441a807f034643cc0e0866e834720d44a182b9056e25143038735124a1cf40d1883b849e237a0d1c1a32a5d20d615b894512860ae43038735124a0ad439686fd106a24e441d873d056e25144a182b90c0e1cb44a386370e6a249415a86fd0ad219cc424883107260e4432c910d12321a2c17786ab0f8616a446f81a911b920ee4a3863712860e4c1c6838f228a25042b88673108e213c40c8815107624fc32c90f50a86068c2e3483b871e0e4c8a289410b5e506484888f5030a58ca41ac877089e251239ec94307260e3c2cc90970cdf092447a4607810a1c84492837f858a)))) (q (q (ReplayFast.packedGroup 6 0x1bf44988441056a1a3c7b782b9109e243c40a82ff0a36227c0c2908e84ef067c085827f0b52061c2a4808501621bf41c6898512ea23a427c863904ee166c4678cff0e7a561442788150a36061445592610697195c621844084ef18e42e6808501621bf4c2e890f05624ed4427884910a220543d287c70a360614847889f04ee0bbcb4c84fb1bda24c441d895284ef01fc041808501621bf413b81f52eca23cc498834b1161067e2fb819e863f01fc1f3838d0969067e2a4827f0216067c18bc07f04460fdc15fc2d304f5067e03f808501620e3400e8391071e099c134829905160a5c67f8d0719da166c1fb83db0bd2079c21c872f196e12844468ab8821701fc04280b107260e341c8819f0d92042c2fb82230d6e0fdc141ca5904f5088e042838d1715042e04280b10d92061c1f3802711d20cf4193889f02160e1a0cfc54904fe067c0c281e1810a02c41f3838d004e205c0f082230e7a1d24198810b094e3ee47be9033022a226a111c07f010a088c05841e1902e01fc04280b103c2088e18c871683c3166c03f80830052228413b8200833f0b9c13f854900fe00a440b819f1e1e166c04181e1057e0c7c0f381c10401078604280b10dfa088a0cfc81705ce09fc0c38549010a02c437e81e10b36067c111c94d1316056448941e1902e088c03f8085071a0e3c8148e4903c20734041930d1b610786111808507ce00a400e802703665824195831f02160a0c3d941878406061c2e281e112060c1a185c085071a08241068fea860f0e340428f2e83c3061c13f82030b8a152404280b107260e34014801d072206242cd81e11a06341435b8f21040a3fdc0da82f9a4960ae20f0c20300520074106820905d606d40f08657060e0a02175c08501620e4c1c6839119c23fac67186b684ff15245c04189810a02c41c9838d0722340467f90410d6e083480a418784060bac2e382eb03120734101808501620e3400e83910d66061c0ae96bb0a5a3404a864187810a02c436386b304060e341c895872e5244f40d1829328c23424671827f030e36b42e8891485d706240e6820305d6099417c8307084e080c04280b100520c5c5c94307840600a4b4442f9840606240e682eb04ca080c0e6832d047e1f0c12688fb12620d6c8e242eb8a320624042838d17b20bac102820d1fed0bae126808501621bf44c29855121d0ade1c9838d003a187cb5d85448313080c03f808507260e3400e86ab0312219c15b861f19fe519c2ca96ba856f062443386ab040601fc04280b10dfa0e341758595096241041c282b7030a23c42d98913041a0562175c1890d56021405886fd05d60be45ec830685f3233c43388d30b660bac7908085071a3414101842704c90bae042838d119e219c46985b31a0a080c196807f01620e4c1c8830b05f222ec45e865b17b24434bce82eb11a9219e101854900fe02141c68029003a0bcc45786530b2a5aec46781a30bd223542e88d0918810626355820300fe0214058838d0b8e06242ca8cff1a0260520c4c2030b8e5ca44678549010a02c41c681a3302a17a40c488d48ddb021405886c7071a33b467798148d57080c28c86098ad202140588393071a0e440ae85c72b0e194c36381a50c1251845a698150e5e44341788cec8c1302140588d290ad201fc5d098150516429a28cc569040601fc1f3838d065a12d604196d88963196c0d296ec884f050c5cd416587220e3c28c94b302ca21c443e816710e9105e355860912610ff6b8d82f085df174c47d85d3115223fa175c5d1208d0b4e04280b1071a0e4432a84270d6a46e2143c1b311563fc2138c4b5110d0986815842d207906262e88d08810b1cf413082d3010a09c40c4838f00fe1d24abf80830b2e2e7c258426184e21cf41c78391050e52cc43388f504c2231c12888db087e257a143c271010a062439e874500fe0984175887f114a19d416985c3172600741c8838f07b60a1cb008c1a850f46e4376843510ce21e2130c73d010a234c16988c90c7e0a1c4538271117e233c43f8189114a19d437e8393071a0e4403f87450b16443428c88cb117a231433184f904c21a2c177958b10b618541fe8894850f21fc04282710312229433a838d07220a1c20b8895884a230a20bc28710fe02141388189114a19d41c68391084a236a208c6ed08720a648dc4287912a237c0428271031222943988391071e0a1c2798434850f105c208841305d6229443f856905a6021413881890dfa257c4b1895b12ca1984343807f0d52162c42d895d0ba20a1a46fc895081a0bac43f808504e20624452867505a6170c5c983e707220e3c3a284a30826348c8dc86ed086a257c46ec92904a2231244ac413081a04dc39e842b05d6021416985c307ce0e3c25184d320a210b4835486790fe02141388189114a19d444a42eb90ce03a4175486785d6020403f42eb810a21fc1388189114a19d45c98391071e0bac21a8439053246e437684f30e890bae43382eb05a609c449885af12590bae46e82d3010a0baa46ec2d310ce12d4042887f04e206244528675071a0e44128897512be110c2128cb890cf021413888668c13091447d456f8c1215bc4be8579119521fe169838d005200741c888a52ad206cc67484b187ce0e3403f96d9016e02041fb82d3010a170c258968728e512c604283e709460b4c13884b110fd) (ReplayFast.packedGroup 6 0xe3400e8023004e0e3c2af95f90dd60a5c8dc8187094609dc23e8f28832305ac08580850162170c0c4818d0b8e1cd433483e707260e341c78cff0322157c37591b9030e128c819827708f906460858085016205ac0c485c70e6a04141c98391130224340c8830d05ea227448e910d030e09da0c8c10512fe021405886fd021605ac0c4890d276a212441889810e6a25a44be85c3031a171c2d4838d058240544a8833104e9063608585a9020a01fc04280b10dfa0e4c1c885690a52161c886897f1302243448e868b05ea065a0c4c2bd0b8e0cac65a416b80fe021415680b08217041403f810b02d606242ca892112fa239c4b985b1060d06260858189020a05ac03f8587119601fc2c3897d049a239a0c4c16b021602141c9838d071e166c0c4881720560634adc8bdb261208e4760418d872600a41c782ae8313042c00e8029036205ac9fa8085071a06247fb82f903190626085816b27ea00a417c810b02d64fd400e8029036202141c6818d19c23104085801d005206c40c682eb05ce120c0b585690caa021405886fd061623ac47488b911c24ed412388351092235c26287a5162221ca0b5c10b010a02c41c9838d071e0c7c196857b032205ac680847f102e157c2ea86eb057105ae082810b11ce25f41618191031223e2085c07f07260e341fb810b07b602040b590f510f505ae085807f010202dc1ed808307ee02141c9838d003a15ec0c88d0119fe099413d8af728ea4744169942503c1042e082810b12fe01fc1fb896907220e3c693845129662202085c105035201fc1fb8085071a00a400e866b1242042c2c3816b04ca09ec0d98d85197a3e5c169827282d701fc04280b107ee0e4c1c7816b212e110415a873e82d701fc0858587010a02c433581a3020a06a41fb8393071e09c40cf816b0536159c37885ee833f026c059808501620f9c1c98029004e0e3c1478567237617bcc148107067105ae03f83f7124209fc444819f0506231c20b816b117d0a0e199837a833f01fc1fb82ab033d09c604280b1071a008c61b8d35017202bc13d80e105a609c48ec874884ff01fc0858587010a02c449083f70046026c05c80af04ca581c447874884e7074c62b88c8834704140d4807f07ee0214058838d07220e3c1418dab04fe068c4bf85e90dde10d469341a3810a0e3c1c68cf719f2023403f83f701620e4c00e839112420a1c13984410e921adc0d191d0850f09fc0468203010a0e341c7836d11ca0a1c81482b78c024862143c07f124202141c7838d19ee33e41fb83e7005200742c3826504f606cc8e888ad05a63fc43a984a718ae244213fc203232e1dac416807f07ee041404280b107260e341c7902d0bee51544be869d0abe159c3a4827f0536614a141c20305060e340428d60850701fc1fb8105009e465c01787630ece1f5c8b383b7124601ba0d4c07f07ee080c04280b107ce0e341c7902b1b66013c0d48e4b05060ed4a9183b707d6411c21592a5207906a61c6838f010a40ac02780b31d824fcc3f08761251206a2141d69d232d09fe03f8085071a00a400e838f12fa24842c3828684e7099c04280b106961d22132c38d0722204c13d4191810a0e34161904082bb0e34141410b871a0e3c1ee807e820b04140ae810b00fe0214058838d072231ec7968c7f302a06441fb85c30a52021405883e7071a0e443a4973311210416042838d020a3cba0aec27f0ad201fc304815d0447020c915410b820a0214058838d18f631fc7979815021506a610c8ff6830f195432c85c2821701fc1fb85c304ea067a082c10b0b52061c04280b10dfa0e4c1c68105130a23a40d4890f0562088c0ae93b510921e9413288af0a8a19644a98273130e243c173830d211e227a132c5a9021604144c2818711d206a4111815d119e06ec132890f010a02c437e93b5108e217c40c8507030a14c40ac82b70d3a16fc41787a1057e24c420b82e912150afe2a4808501621bf41b6872f04ae26242e983550c1a153215bc90f00fe021405883930722261c17a891f221a0ab61fb873e84cb243c04280b10dfa4ed442487a5109e1e5c46782b107260e34179838521ea06144a9815903b62c441738c8700d61d6c441422380fe0e342ca82ac820b042c03f838d071e04142ca808307b90416085854900fe02141c6810504ca0bfc2f482b705de0fdc1118d07057d0bfe04280b1071a0e441c781a30e5e0a6467b85f70872341c3778cfb085a237215bc07f07ee110415acad106660d6c8d68af684cb042c2d48105030e01fc47582b7034623bc2e883f70446238c1698648820b042c2d48393071a04142a28659033f01fc1fb827a820b042c0c3807f033e23ac45c8265106a0fdc47181050c91067e03f808501620fdc3a482b5066253140cf42b5810a02c403f83f70e7e1d241af838f235a19bc0cf88b304ef0f9c2518890833f01fc1fb827510f5042e0c38549010a02c4014801d04fe042c0cf8817056a166c39e873f0e920d7c13b9853036509de1c68085202a16a41f3822b1e1e026c05b84a704ee40ca15ac07f010a02c41fb873f0e920d7c9194277810a0e3435388ed11a6026c0e988a3024236120cfc10b010a0e3413b819f19da0c5a0cfc277033e042c13f85a90a9201fc04280b1071a0fdc4ba82b50e5e17a46838316856b13e44c286390446061c47480850162)) (q (ReplayFast.packedGroup 6 0x146635987408a2b35741ec8f108a0b10d423384a2883b1974211433f883a148498d431f8d7e170a140c1232da906c602a90ab0fae029418f93c6807705f410c803b03c606c48ce853105020cfc146823d03f5126e24d972a89f30bcc7864393a5860e4a26fc0330d6105960ec8164898b0b9c1b8838115a512d6ab08c808963074ca4f44a1a64a1d7a241c17d190111fe22e80b08883142c220447d8d3a54ea1bac375104511062098396884f399c73483d91a75105e11294d2882311c48ed43fd824254d21f4cd592e86357a1f3cae11bf5054e152829f02a6465215fd461057d0ee623583b8877b087c52343b982521ea21dbc46b01610ed607089e887270bcc78e439187c616ea1c7cf6725863faa196c2eb06590e3697280b0870f117c9ee96c486b735641aad2c31abd0d368a8822f27c90d2e1b892268673048478f432da8c2430c058432b824204546ba431f826e08b41dc4059806a3bc200ec01d00b10c5e00e91f6861b00749904079803a01e2185c01d23310c1e00e95b281a3007406840d9803a0362180c01d2b750bfe00e935a85fb00741de42f9803a5ce217ac01d2e2d0bce00e90bc85e300748bc42ef803a508a175c01d279d0ba600e909a85a70074844402b803a00aa161c40d07590b0699687ca857f00741f482612e2e186c2a8947f0a090ae600e9384856b143c1088ca2855f50ec1cb42ad883a14bca6042ab88da44f2143d62d03fd09fe9508868800f14340ea800684f7075494b4277803a49541d58527264109d61af872f281109ce0198ef484e300bc0198e1684cb048c9224261803a5c5c97c40078b7e001c180825a84470da42f3910883c307142c4911a83974a4c92e41c781ea525a0b3c16715262a941238aae82cf059c54882491531059e1228251154d058e673816702c6057c4cd41b38cb247f20d4d6e72a42573436a95d322065ec20d1c6fd09ed067e02a83ef26e600149af419788d228140cf8a07094e1a3c34986bd0d6a282c4eb8707032e3c920cfc4690346282c0cf89d70d26129a0d1c4690d1e129a0cfca05032e0b4423486df0d361af435a8f250e1e55d44ed419785a2266c17382ed05f627544ed8a0924c20af435a96310d85064600e81c7039600aa0c6cadd21c251620c5c01d243e0fa20c4d45922362b720c3c42d07d612da0b5c38b08be49420b2c1d51ab905760ab92688217375c0ea8d9c820b11944e7408582220212058c01d07d1021696e927680ff133490f402987920f04ba883be804f201c910402383f6441c999401d804e007431a807f004600a42d4853d071a0e44212801d010a25e43228956810b0074320810a805302140588023020a1cc43998029004e007431a866700fe0e340ae8cfb207a46e42e186470dd616445dc8f1d207e40ec2fd8c8682bb007431a816a820b01fc1fb8104821718fc4a741058052009c00e8635004601fc04280b1071a1d1417e82c9207a183c3404029804e04142e1838d071e021481584ad003a0e4421a842d0052258a082c07f003a18d401189770a7a137c011808501621ce408540298c7e256a00ec07f07ee0624013802300fe0214058838d02ba164433a85c302ca05ac00e8029031640f40c68027020a0e341c8843f102632e40c3418b804601fc0ae80270b22170c042838d071e062c216902b020a13947d9418b810a02c4011815d0cea199c03f859102ca05ac00e91b90d0a162c2b480270dfa257c4b1895912b6257426e85af09f21aa428a87bf10b500760c48085071a00741c7826719ee580467d8ce1085a062a0b5c1650046199c04280b107ce0e349528877237205ac68341658046199c04280b107220e3c21a841115a105760c48023010a02c41c9838d07220e3c0ae843515a210e437787330522157c0b286811f7219342b7415d871a008c0ae839119d221e20c4c02300fe0e341c780830b2e0f72014c0270046199c03f808501620e34014801d071e164433a85c3036646e443b81891fee3fc47fa842d031b257c4b185af12b5062604280b10046199c33a91b910ee01fc2c8838d0722062c21281888317241c4ad818b1189062601385c3010a0e341c7818718ae09820c3c967087e253a0b5c027004601fc042838d00520074133828b0c3e1a044ff85910366170c6708d030bee22aa013c02300fe0214058838d0e561cdc17e8ad102d6162c2f48027052a0a5c6838cfb05de0d34056823c804f008c03f816b0b16192c4ff808501621cdc3958ad105fa236439c866707ce0e4c1c68391004e230435b82d30d6a21e40c382ef28420d3408690311ef63c7408d87b32a520ff20c3c0850162008c395807f02d6162c2f4873715a20bf41c6838f206e40b4597903e82d7021405880230e6e1cac568864b0cce0574340887905160b4a0aec07f07ce0e3404096d88217008c32588d90cce01fc04280b10a7a1acc37685c105720bc2082c96b12de16bc4b34023820a008c45041058046042c08286ed02ba24bc0b5826704d22434174891c82d704140ae873d12d2042c04280b10d7e0f9c1c69815188619b48c9898312ba12bc67e415d8216021405886c500fe19acc0a83f702b9008e04280b10046042c36386c50e763b5c0ae98148047042c03f816b0b8e170c0c4818d0322008c1118c68804705ac08580850162170c0c4818d0b8e1cd433483e70726) (q (ReplayFast.packedGroup 6 0x83c8ac4051a0a253c43b190ab0ed620dc3cf8d0f00a241424a2c20f122a02424a1d0ad277125068d48f21041e38e2465c8cb267d24563b589150ec524fe23680b09277082c90b80929273502443c4937a926545249ad0e5294524ce97085c2926357cc92e40519a220142427c11929f60014427492fad0e522a028c05120a5034e1e0952501a524b6ba987ca92570eec2f441b187de06c2494d49b230d249ea9c8255001a4a7c3cd48fb879a040cae7853511f6108a2afd51f0abe5e141d649258a9610b45df47b7806a1eda05dc0bb2026045c7bc40bb824602ea491d0d704a501f62d5807c9243152c542491fa7c2024a48ec72b2395246e019936492330004bed43c58cd60f12132d15d2652099248bd7af15bd24563cf883721560142489c2392c6e472a488c209041e389a2d8c5550b61243e300825a837b168c0de40078c02001a486c299052e01a4178490b88264e8a484c413257e45c23c0c1152c461e043dd4907809621c22d5c74906be1cfa0b5c08900aa05ac2d5805501120fac8b8816b26524f7a477c60111dd001e1068006920b185c5d94903851e08f2480c1d50a1a5e4247fd4b72c76463247ec449170d1c5ebd7871691f70ffca2648f980d200aa47bc1232a22099247ac61d2f2523ce2478b8291e32cb455084b3166923be286949091db18045c648eba80a4d0a474c45f09ba1a9c24248e788be1ce2471c599193e1682470c02f29d5237eacb91f491bb555caee48db89ca2e3246cc1392bd9235e0fa971901610a261e585552efe19420ddc5410365014610785f70b4608bc1fa93cd0cca42fc845915127720acc2f081bb269201441ab82888e131b6c87e853b07591b8e3848ad70dc62c1246ad4d92e3d234e29a85c29107220c5938b688bc7544c89194b88b9700dca7544fd8de61a54058436f893e172a0e8c38106962d920e7d84321ae57da0a2c20b11a5005611785fd07e21b8400a9185040e551cadf86070ed61d8c0e881cf0f3e20dc85582571156178c9dc836f0cc613f42a781450511234e90b9496919f2f3437c8b649197555ca1f48a195ae2a7c583441988322282464cb330e162c5a43ccbd110f22324391871117bd232643c8bd116ea1c245b848c796b22e8c3858ba6918b11a4233950d0b85230e10d85c68dff2e8c5d386ff1749230648d96ca917f2d6438e8ba48297322c0a54823840e208a13fc11504fd22f610d8482831315a40c4418d8ad20632085d7af021522ee0889374881309a4204483fa1be20fa06dc06501b51c3638c870c91071c6c44141b38cda06ca45cc2c5214d22ce18e94169163147cbb3400f8112003a457d64d2419190e27f89c685ab190c16a451d84161472456c3cb305522ae2fe980291533e3487f48a78c36189c36b48a585260a8c0f748a396fe5da45d140ed971e2d5c38580ec883b10742ea440b9f5a102a204c699081218ca450cb23139122464488ebd1f6e04e47bd48918f5a3a6c09d8e9288df2f244488bca88db11b4237483f907e439c0d7488d8e32223244fc31d2a01227658487030e2a2c2a44dc83f191e46c23d9c89b0f662a243918a5e8f671c943d9489b94f629e43908a5c912b2f345e5870516c910ce34c8b0e81b710cc06d48918dfe2f32069c0d30055223e4ca8a5b14c1223638f872516ed21ee43d95ea9113222452f8a3d048a294a444c8890492091c5194889946209445274887b06e221c5e7872116d1221e38d87190e262d9a386c7250e1a2dea441c7010e322daa440cb09172a2bd243fc36b03151d063368bf68a331464970874090fb2dc42b68b6e90f70dac1b385ee90f32f4487c8bc90e162d92345c68b10f215f453f4879951215e4540444f9322288c2278a2a90375d8cbfa90f710361c4c5bc42af88260aba3b7c76f014921de366863290eb04846ad487386d65022438d27924ae4a22434c00d25110c7e18f92fe90cf532c049485fab5a4fe242dc69b0b851dee08c84610ef520c63b490cd0f121d8c3f4811f02820fcc4188bee90a31e1c3c2877d21564252427c00b26b921260a091c8908f0dc4887483b8282554a41ac1d5308120c69be97ec9047082c78248198522205e32686808e2f1c5c69e461582462034867928e882b576432486f71641103e20a840f0c29205652a8e809027143c65147c7ab2210d423384a88f87118408c944e8f7f139c7af427f87de015413f47b38e3e298225ac221269a006c25a47ad828244ba3adc0550eb51ea6058846925be149429b92288f4b036421d47978b16203a3add67525d909fe09c827e8ea714e4974473d86ee470a39cc11f2f451cceaec968f08ee18742a14717af5e075469846f183d20622376c081101d1adeae686d50a6a1ad6c0284228d63089c32346ab8ce21aa65e483f717451a6e9d580b082bf05840af8ad48d2710b44fd468b947a28e42bb8a3e8d0b1bbc27984d48cbb0a2c14b81ef2d75196e01993bf0735192614d911b21d1191e29c85c48c8b08942e246418416357a31fc11d1e3d18e60c885668c1f0474791460d823e3d1a304c4672a19179e1128a468bab0064a5645d3832257e22d9c405086916c6874818b0bd1165e10f91c08af70ef478e456f8406024a2a2c2030472151490544f989f23b722a6c5070f59151628185ec84770dac11d453d88d202c2298d6612395146ea28813709ad) (ReplayFast.packedGroup 6 0x1d603a8e8b016e07ac73f85fb03aa03a44df850f81c2351203ac0b7130a25fc1fa850f130e08bc2fd90c100ea258ca50812b0032551425a496392c611ac9b68d6292c7357c1b882052dc6554a287c1eb070a261c4b185fb03aa01d46d9850f15f9261e6ae807581c25ebc03a928092ff173405b897512fe261678788271ad125fe4bf90c13016358a4bfd0c11e111dbe025876f2af1257e025895e86c70d8c6fc497787b202e2394c3c32f02005c973436384e60d8c39480b888b713bc22d496f87924894022802925ce149c1ff8969886e25961508561258d257eb5192809263396c9428e6c91d725fc72948ab8f4a203a394c7291bc1215e59e8acb04a22ce2394c72911565b9c1ed94ef10ad22ae39483db1155232e27a96f4915753bc6fb89731bf51ca66f0803d0b9a25b4394477982821de2394c2b91156395472985fb02825f2427287771016232c27a8e5b06ee19c4370872891972af41db8154915743044b98e6690a71a74b5b436386c602e23edc3d52e191de609c8e0a86db13c4a73436384e6378442983db06c653bc3bc96e72a4260ccbae836c8ef3214c1b183db29de572c1fc84db0ef217f44bb4779930a08bc3bc8e531cb65f2446587771c121e7c1dc895e8ef308bc85787770ee61e7c3ed954d22e2578c78e436d8aa609821b1c85306da08bc1fa83db0b9a54844b495cb0a921de44758e7706c639a4be4939d115523ae2d182090bee1784419883922c21e848a581951c9d1de611783f51c62168c2fb85e1130e20e43d08779240e4ee4b6e8e2486db08bc42983db0b9a24c4475846509e2572c4b7836d1cee0ddc2778b571676259484f436d845e08241b68e431cb658349c7496f9c5225bc71848eb930a23ac72b89731cd123ae104836d1ca6390c28988ea86db17dc10485a3045e0154857834d13f2549c3b8836d06ee1b7c8b0914b1c6e393c36496b2930b38a44b98e2c9263214c1ed95cd0a5e141c29095cb126226142fe85f71ced26161ed8985188e31141864985ab9608bc10488eb29de394c736837713f124c636a822f186638a46188e3100aa168c2fb9527100e5c02475d3a52f91214e2e689851bc637ac2fd81d511d6040ca908de50a92214a475cdeb03aa17ec2e68de70a9624c46f2850f11d60ae46f4493187ae24c24c4c8070da9258e0ea85fb0412258c00097e4930b260c4c2898892db5b9ca9083d12a4a25b24c4cdfd0bf637c40ea8df72a4215246fa88538072214a4c3ce311c0a168c9cf4985930617340818df692c7075411785fb0412258a4c1d0c11bf92606278984c92ff399c9328e68904f012c94080e10062074c989457fa5020384bc1407580ea1dca1b7c57f280654b2139cef9012f09cc6f7836f012d0c2e2789221061661321b7ce7d079e572c05b89512a96209c1fc8227269e14b41b74827904e17f42fb8fe6904f3bfc117882725021dc48b08f031de625e67c19692904f36446c18f8306e6209cb4941bd8bee06f204bcdef1cfa025ca77897892fb4884c268655220a134a04bc979016e0f5477a83f7012e469c4a8c97d1ab5025e23280971ab63bdc019934b301625bc0e68ef112a23bfa4bed80b1de125e677b89731df525a61ea94ef0351134e4b484d292ef39b472d8973acea45424b7c5f70b4608bc02a94ab22a109ce77c8efd12e625bc6f785cd12ea39f46ad81d904e64d2a4bac04300520f24973952508360364a77843692e73bf473e8971a1823bda4b7c0b71bdd25b61b182fc82075484ae795d309fe040cbd84963afca095400689630f3517e62fc925292d75f84014804325ce06eebc281ba92d33d8c26848218a1e0754410839c92cf08bc9328dfe882f14b420b48c1991630ea0d6c321118206b24b2c28f16a1258e3c6890092c33c7c9618ee8881f103c432484f827259721e6c139109d0bfe1e992b282070f3401f952505fe5634067828f0ac2040a17fc2ff2d19034e06995e692bf38e4117954c85ff4b3414782fe92bb054411a918c92b7369c2868d9292b3352c1178da881a75cd406990e12e2121a60f58916832721a40c9424b8406092cae8810f2481255e0b28d688b5b16b4058495581c23c02481c90326610a1eaa580b102fa08643a58286828b0dc40a24943a97204e44a1466382223562330d50124b602c41b093048bcb49f40b7432b8cc2198c2f2411b8236368c6c481131af5046e08d832b1b05254e37785e892a314b498348ad85d6431c155c2ab016109e60be8143042e09e490a43cb879660cc45691da851345cc1e5801707525cec144494f82724da49ca48fd974623f44f4477fab3610b453b4741854257ea2efc0e11bdd0f1633683c4895312a43a092388237048408d8eda8a37186c89043e58716118404385a307ca1dfc18d88330fb2152c9f8933d0bbe002c21586df0a351df63b2877d2bfe4fe243ac4792d61194643a8d5e8b2f60cc34d41d783ae4a5a0d9c3cb21d614848b6865105120bac0d9427984f218ca1a0c69901610606b93821f0b2e0b6c0ff80250302060c11e8b51053e0a341b396770d9a0d042e4494da71e458c9dc494b8bee5d3c117882f0f42481a1a6c5f7069923de0ea850d2bbd01460288ec482070f3402e968d28ca040a1f1d17b07c623da245c6a70ed61da441690cd0916487223dc47b27912526105820f1e411b063608bbc928f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x606a87818091ab082447b4709808a1c22458d6df1ad520ee1f5938c8fcb139c3f2472987921ca206dc21b161d02fe05f80da8fe322c42e247e58bfa585a13bc04504ed003e1fa800e883b100c20e4615925a49ea309c037279a083c28586371a2a345c4a245e19cde259c72b43e58be60f9223ecf3b08f743047a9442f9ac643046b4436f85de1b4a0e7c0550096358a0b0d1330de61a5425140598a6601141e4802925ce4894218853b0845005602c81cf06de37bc21780150fca058423d847d1dea104c30a96a109ee609c779447d806a11f420989090c2a3ea4c1385e088fb184c7d9447b9f6e104c07a954722b218dc3b485071f86433423e41619bde01640e7836f085e1f9401a801507ea058423d8efe8fcb00547ce8f9708be137401b841312123e643f28fa12d4213dc07a94cf0246609c7ca47e5806e32c46598944802b0fd47cd8fb5198e332c7e687e52a8e0054c0589730ec63f546c48fc1304e42ac3f496e72a4232bc05893b9085610142a984db08ba1eb425b843725fe1b7c33786750a311f967cd8035124d10be6f7836f039e01647788ef9085e14ac3ed83d9081a1fc42e28615043e3bca217c059039e37bc77c85cd085e137e0d480b8885f3bc42178efb1dfe02242d18d5b0fca3bda217d5cd085e184c7e3442f8a0e4f321b7cdef1de25e2477e41cf80b20dbc217883b017223544a8894d07b60fe426d84df29b6330465e8fbf045e17f417581cf11323e9c89e8963843e17124a6cfb501ea602c31b8d89129a3f024a8cf9b1f2e03d4b0f86371b023e644a6d6a12dce12fc05848d591aa00d40b08863124f331466489451fa123567cb8cb319623e8401b89449077384c41d8e13085e385c01c836308260dbc0de8e21117b0f6c1fc84db082630b461782eb113202c489e845d0b861a744fa442f86de25dc02c836f117a10bcbec8ef91dfe00d4b9e8f02885f5f641ea8f9b1f4a10bc7d048bd86de01641b189772fb2388c1ea8e21085f17d435083f9174a0bbc36994a30a5e0e9a1b7c05906de10bc77888212f123ee4431c0f52ce520867e793351f69137e20997f905e63b6a23dc41308f510be1b7805901725734283842f279a5e2466a8cd12f763f7a217d5cd0a0e3c3cbe788fb085d0dbe02c83631c26387c1b78e17082600e41cc87cb0fae54b470c882109be34ba410ce1f1c2e00e4a9085490bf620821b7ce1f1c2608bc2fd836f1077602c697436f9c3e0f5cae685071076536c711867106de23ec70c483b9c3e388495992651c3111f6b50936d0b86136c23e447b871200d42d182130a2611ea413caf12cae2b9a40ed13d0b891fc6103822f07aa0fd4aa388590ec6303c60990ab122a42fc8a88dcf009236e43ed83c12e560ffc46a47b58c26416236ec5a31ad51a7e6e38c0d18162512309d7a922a118466698ccf128a3f7a0b0ccbf197625147dd405980b2254204bc69d2cf901660b08479012e0f6c02c8ef118e231b44a28eff07b23bd4a778efb002a572c78145e181ea18dc7e180151f9510be9e68fa082c305842178f0f301635a2217c16108f2025c21797891ab910be01797af26950b5ea0e8efe82c33bc40b08efd08f2025c1fa822f0bf6075499a80f527ce0ae4058846b112105867788efd08f2025c01a83f52b9a141c11785fb03aa03d449340c184e60d8c03a80b7027a058416b882705ae4b0c0938d611abe0dc4102842f026e050436e8d67018213c49108c6b309910be11783f5129a554c6b585fd085d058605b816081b3036421b416182c20b5c413812b1ab2358409c894d096a35aa16bcd5d12be3c1a0b0c2d7104e058222bc0310096074c98a41619abe3564117820506e2044c0b0951b09de10be110932f1add0b5e07182d712be3fac4af89851ecd0b5e6c989851ae504f609e846b085e0f548b6840d00865fec283978d0ad2553c15c845705ae3c8222bc0a51e9a35ac9eb8455a6da3cea217c043027a5e34aa4954f05723c14117820307ea0dc47888f0d0bee20ea09ec3d522da010cbfd85212f1a0ab42b480432a9e04f47908f0505af463c6af413d881a141c09e820502c20294775416186e208bc1fa8139130a554c07085f71ad504f6071898519523db4655834d24724db47b440e381c23572052c371045e0fd42d185f7041a0d3412b95530f361e643ce8141027204fc09e91610f7242ac3f587f30b7e029484596670bc21a8c34f86e900a6218c43287b5103a1fc416b854f0c22184c217956b01c6115c22a82b102c20c3a03ac07512c63a2c4b1954b016e262c9a781271179262e2fd954b0a1e262c746820d1d01261e4b1954b016e261c6a98eb901c250cc76a85f7041a262e10c80e91399261ea1980b70b9a258c4ba954b008208640f880e90a1e261c0ec80730eae1f5c57149879a9e352c6aa854b041a272a4b1c97f016e258c4c3895f1ad1261eaa58db1202a03844c295c91ef926161b88139022626124b1c0b712fe5724aa586612a96258c117895f1abe261c6b5496387ea08bc2fd857f1aee357c4b18d6a930f17ec106920723f2434a4c2d209277125fe2e680b712fe25d4117898525021ddc3cf89872a964074a19974d20bd261eaa594331ea60d3478f4985aa96369c6dd9433069a37524bfc0b70b9a25d42fd822f07ea552c860857f286657246de8d791b42258e10681392eb1) (ReplayFast.packedGroup 6 0x29bc2fe8ee709e63bba0a2c01d013e02942758413072a11e421085cd030204d41a38a6b07ee299209fc21f2e4e54841e8805d2dce0f149b684050fe2151c0fd976b2ab101460a095b52742029a01dd0cd25aa123200ec03b016e007201dc03b049635aa00ec03b014a092c04f805108f20d8c4a18d6b1dd611ac09f8f11007a05f400e8145231250c41b382b902b505161178f211292051431b85fd1e7632bc27a8f5a827f081c31b845480a300ec7a2803b039637fa01dc5cd013e014404681bd08f201d4060954b00760294028809f037a11e403a8569027e092c0469611018104fe2fb85a3045e0fd41b8820d069a481caa9879b0f32050409f916121561fac2dd9693216242fc188908b0a12014c374919f0a9d06f602880b7037a092c6b241bd80a202942d1824b07ea13ac209894b12ce06f405b83e91ab9014605285f70b4608bc1fa809f00a211e41b1803730724f341078665028a45f431b84070ed61444188908b0f3e4d24343819510a9014605285f7045e092c1fa85cd013e109c1b18037041e18dc20380510d3d109e0528395084217dc275841306572ed41fb8b7e80a3014418885492a41072eb6880a58396029412580b71ac1072e21380a503960ae479541cb814a109c04f832b06c6072c27281412f921dd43c488472bc63c5a213c32b014a3ca21c3c3db07f10cae0528df50afe3cac05884711dc204e49dc877d0ee1072e052809f039611e41b18c791e5e31f49e68915128a083c3328507005a55dc04981cd023a460478b41cb814a3ca4052824b1ac23cbc1958df4827b0f6cae540a58396029405b81cb0086566409e435b80865664bf0896b25ce14d41ad40a5839602dc052435b8c62108a052c1cb014a04f612585cd1ad22fc486083871ac502960e5824b0a6604f46b281cb07aa45b402197fb081a141c2b484eb04960fd46b585a3014a259c1ad438792ea25aa0e5c387020a109c04f81cb12ee092c217410587ae04148ed4427813e072c4bb85cd020602e21c3c1cb0b9a027c4bb8387084e260c6fb4427813e137a1c3c09f0b9a072c4bb8a5314ae06a41c390c122a23c3c3b88035040e1d9404a863f022206047744387845e0fd47848f391e6e081c2fd88348397027c52995cd0daa00fc1eb8659081a0e1c082842706c611e4bc28905084618c41ff84032dce11ec0e585e1013e0d8c275822f07ea168c2fb894b12ce121c02a90c12a4e38f470686df02fa085c0ef82db286211f426c44879c72382416d943102fa085c0ef967708fb383c068447b94a61b54ae68659013e109c1b1847908460ffcb7383870a0e14ccbec8dff013e0d8c6fb91510ee2458485885b7041238d20e5c3d7020a00fc8e681ca884f294c1c384272b9a141c9e68c97193226247a24427ab9a141c9e686d50cb211e421183ff2dce11f412585331e7645443b88765084d0e1e52995cd0a0e092c2e6809f03520e1c1b193cd1e7645443b8876508f614cc213d5470a290e1e52985cd03525734283822f09d61ed41c388eb090e10b46fb438794a6573428385cd03521ed41fa85690a66109c2d18df722a20e1c3b88e2d22c24ec2213c4eb0496109c72b842d090d1ed62bf93cd0f6a416480490c10a6641ea3d0c2eb115e2264bdd96208aff047c27581412f924e8c24387750f124df2243c3f502822374be44457897e4db2203c833107220dc3b287a1286e4fa4049432b841e17dc11783f52aa21dac3b1883721560cac1889151122a1524a908cf4871f04e424393a12771092e1c7824b07ea027c117961f10b209ca1c7c95f0497092c77a809f148e092c13984790b9a2954021838f2b32602c2038ef0871f027c523824b04e611e42e6838f0a66101e02c8970871f092c7788457231e5b7a125c3f501c2092c2bf92810ee61dd48b3878926b200b41c7897f269e101c794954b024e3c5c4c28ee0880f038420383fd1e2e0494770497f81c2115c1258f06871f4a043bb879f045e15fc125838f12fe3cbc79485f72a96481c78b497f8496038403584eb01d23cbc2fb898c871f038422b857f0496291c1fa8ff7149e3fcc4a58407071d25864f189f28aff092c5238df4849703841258a592f1a15fc22b8f0f12c225fc7a14a598496291c2bf92810ee6459c9ac802d2b3237f2125ca55049614cc4bf857f1e86258694080e10eea1e242bf83f5080e0ff44b0424b94aa010c0708a47149e15fc94084570ee21dcc3ba8f0f22c2459c3c497fb00e6141c7888f0b049642c252ac06b14a7027c05c4a4f813e11e4060497192e23bf2523c06b013e290e04680b8947f0ddc51c485981ea21624f1c3f713c528f61e48431139928e607084eb23ad28c69029452945741c4522905093f3024c4fad0a52b1d085608e82150d4645da4ebc3c9074e123c9b649d58ce22afa0ddc3c925ce06ec1d549cfa1be56941d346ad9fb25b7c3568fc692df14cc02283c912de4b9cc19880691ef11cc23a88f6939b49d491249cb81d226324e3c115129d263e21089e2931b27a41fb8a049317265c1fb899a870f0e2c044838692cf045409c926b090d25462a58a6680b314cc02c896e929b4b049474903807a0d8610d950124b605f49a98361120520aeba786a710551f0611785a30bee422c2dd82b304ae503c3e0940a925b14b4974492785d60bcc06d43118b460c4247bd50d0b89)) (q (ReplayFast.packedGroup 6 0x4794b5680e102f63d2c7738601027226aa082c04305120f24bf092e72b96437c08284ef0c060ed46b38d692b3e05044ea41059ea235bc27281412b3e03844d4406d9e5613940a080b71ac2012c0709363268a1dcc3ba810f22ce1e240ba83711e2e54cc78381d300d902160d88085013e041405c41b1810a028404f8f2f1bea083c15c8a6d1e52024c275928b0ec63ccc27986ef03623c9c05c83d307a223b4796408586c202146ff8f4d06da294c7a2979f0da90db60428f4d06c2027c1b18ae11e750d8e1b180b8810b0d8404f808505c602e2042c09f01720d8401f86d507ae106cae58363086a0edc8ed848f070e60d45c180dd06da0f9c107808515c23b9a1b6cdf71e6e3b8c27288ba86c74f8c8ed436181423cbc6fa8f2b041e0d841db8a6d1e5220c404943619bea450c4338ee0869b20c4aa84243afb213cca6d8a051336026c4e48243049a093c4e889b913b6070445c433780860f24bf0983325ce1964bc284230c620e32195c4ef13190c8e301898c8623010cbf082b325cd0b8eae686d50567196435a424b86da2432117d2212e0a26020edd54f030106f6278846523a654f20d6c48f016105963c494f48143076c0b280a11e8a5b346b540a1835a06f4117824b00965b34a5e8ee50eae04e4855939701423cd411685552a0617aa125cd65066e3562117c1ad05e606f60de96cd12363d020decd651ace03442aa83cf07865edc1df41ad835a5b349438f42835b0e542108d651ad213ac209822e82cb076c0b28d6b12360ae47a6416583b605941db82b9049606f46b38f371dce03840d6424b879e572c31441bd92362b846b1416585720edc0ed81bd013e05541258395250e142c6b3814115c2358c14381eb070a059454b424b9ad2246c7a541db816e06f604f81bd0172076c12583d305663d144268f3a8567083cb3994571e69092e1ca84210496083c4218f4309d657d4209928b2afa4e8c7ab85af1e9613cc5da424bada23d120edc395084237fcb818df909d6076c6fd822f1bfa0f6c5be8b7f09e6180c701422f8c020caa0edd36f1bee0f441e995951bfa1f2c22041bd857206f20e5c4f1070d06f604f80b9013e0edc0aa81bd07a6072c6fd8ee72f323cda0e5cae11bee5ed477141bd837a37ec7738f4d2c8a3d2a0dec14103962b846fb83d12b9606f20e5d7b51dd656bc77441bd9bfa37fc0a28e02835b00cc09c9020830305040bd84f506960e044d2417b89ca05044d4414f801e35b20a2c6710a1617fc56190df1581014e216867100a504fe0708d2a8213010cbf083fb25cd03466b1936f1acd03060078e0081533cecbb08f4c814b501c6be401d9e8e003c275801d1dd9022679e8ae11e9d016e0078f4e80b325546b6405387661f743fa8458803b04e43be8787109d00568679550801f027c2e6801d001e09cc046801500a608bc07a8059007a016c3038089043655841b04089807a3f0409f836080b7014c00e809f001e09cc046801500b2295c01e85cd1f6a54247dc90c112da3eca029c09f003a003c139805b1dea00dc07a80530c225fbc77f4053813e00740078273011a016c77a81c70ec642ac85f80530ed620dc3cf822f01ea181c00a824b030a0fd42b48eff0bee4f3433283110566076c3ca950680b7092c00e809f001e09cc0468d5b002a1734ae685330a0e040c9e682e31fbd0146a80925b02fa06b41b0400f80b202dc00e809f002a17340be800f0436540492d976b047a016401e817b00a20d8202cc24b003a356a028c3230b8d003e00e809f002a11e41fa808900a23b6c0978aeb08c2003c2108ef5082601647798217149a03d46f7405987123e0c9ff80a8801f11e40288aeb025e007476d824b1ab6027c00a85cd072a57341eb80590a66003ca8f8e1f12a23862028c24b003a356c04f801508f201442108ef50826016c0528e210c2a3f1a052c01d013e00541258d5b08f201442108ef50826016c0528ef31bde00f4309966327990296209822f08f200741738f83026a0d1c5288a4d03ea0294054cc511c41029611785f710565d3c245845d104a071c08490ab0152386202dc03d045e05f42e6809f2a425b9c17e805b08523bca02dc2e71f0604d41a38a4d14a207d4aac814f2ead014600e809f002a092c6ad803d02fa11e42e695cd0daa016429985070a76149c48284230c62100c015804900b6029402882db03be50c4068967680a3014470a40a5803a0b9c7c180511c42029470c400f88c208bc2e680f50232024c41e87632156003c8a88cd719b23eec7ec8fc70a660bac51e8028814b455470f405188f20fd404480f5217e1dc43bb876522c21e7c41b80930122048c7d780090f82168c936401d814a01441258181028a02940468051003a027c03a889701810516052808d028a01441258181816e3592052c051003a029412585cd013e0d8c4a181811dca356415c8ee709ca0504be489730eea3b8c3c4813f108e3b7a0c0c051013e0d8c052801d0496173404f818105e606f4235936d03961dc43b2942d292e5ae4481882283975f248a88f36837b3d041a3964b2f910516028809f06c600740608127269d0146052824b09d6104c1c7814500a202dc6ac4051803a051411780a504960fd42e6809f03020bcc05b865100a2359a0a2c0a509d6104c1c7822f072a11e421083f5028a04bc5758a6b00a2) (q (ReplayFast.packedGroup 6 0x11740a09345014e4f146b0417ba7a600e427c4173816e3d046b2891b1e5102f60368085016211740b980bd024205ec0d981cf037a51841799407182236e434d932d0b8a1d8c2b741bd816211ac23982f3079206f46468596839f021417980b108ba11cc2358173017a01b4090817b036613aca308d3b187e1a6c2e1869d037a394c99687570fee06dc246802d058506f62e194d9277506ce9a280a31a5505ee058846b08e6054a05ec17300da0b9c04280b108d6518417980bd02f6347472e8dc30d3600bc2e28203146105ee1a3817a817b00fc1ec80bc82e701b4058845d05e606f409081b3048605cc9e181ce84870bcc058845d00da06f40d9812108e6090c9e18f2a848706cc09084eb05ce391c20991f30fee1fec3e787f306e2090c72383d32dce0f44733842b086e0e5c229866f0aee2d62121d32d1ca506ce09084eb02824d1405181b304ba34d2051c14109d64e8c41880a727f21e14000937d014506ce09084eb06aa06cc1e8824286ab0504275825da3e6029c3fb41bd85e602c4235817500d9029e1f990ab0fd2029c25e822d25d505ee9a28d6482eb3d04173834709ca05048e48f292f4237e20b9cd3b2d9a391a05ec0b108d6295c1eb80bd05160a5ca3c928d0de2347a036c08528c20bcc0bd817500da010c0928f1d26de3c6463b869b2fc101b60ba817b02e60bcc03696cd06a905ee04280b108d605d41c9817b0086049478d417b82ea05cc0748085016211ac239847528c20bcc04f84e5037a08a412e97432cda05ec2e2881d03d6365c27b97cb0a0e2d4c41341bd9b46246c809417b816211ac239847528c20bcc114825d2e8659b440e81eb1b2e13dc4dc417594a605ce058846b08e6117417980b7010a054c08481731bf6576c7954173a6de05cc6fb8f272d024e8a0b9c14108425b9c1e88caf085607b498f976f156904260848f1a82a7573436a8535084504267a080851bf23ca45708f3507a632bc7a184f7266a55941128f0a817b518434d95cc810b05ec0de80bd02a602140078f471eb235b42758121041a5b341fe8f3102121e1a093c00f1b9205cc83640bd810a02f40938175001e2344042817b024e02f40ba8371001e01640a78eed07c204e49049394824f05ec0a980bd010a003c235812706c213c44c0830b00b203a41b381631ada0f8492f877322ce48bca5e8f552fb23cc21b3d22109e219bc39784d129de08bc1e4914e86c305ec042800f037a0dc47a781731ad906f60078085017a3c8a0bdc0b702a505d60078f2282a7027c0a980b882e70384272814126c64d9c0ba4153837a05cc042800f1eb2021405e81bd02a603044a4800f0c1e3c8c04987690f120d84277817b07ae53ba1b0c00f11b23bb2125c4eb1e8d06f6179815282f73d74798813d10863d520a9c085001e054c05e8085001e05ec4a4860f01261da47918f4f0f1221220bdc0850181054e2728f4e817b02f4042800f02a605cc7a383e11dda13ac09c8461022a21440b880b700b105ce042800f1e8e0f847ac8e011dda083c1e6415385e64b0c04280bd02a505b627284eb20d9054e0078f471eb238047a7820f069902f605e812b016e021404f817302f6119427889812442054c36486cf0d7a134c1ff910502da010c4ba97e10496493a0bdc173017a02dc074800f010a016404f815502b605ec7ae89ab0c063d620bdc00f09ea05ec7a74173a58602f20b6c46509e2134c0de9319229d037606e816d014105be7c990812f6a412a05ec085001e3d64042800f017a05bc1bb8c9b193a0f847768e011eba04e40889449041e498c3b18d6d229a3d3c09e89891eaa210c798416f817a02140078c9b193a0f847768e0102720444a2492630ec61da46b6914d0f123d3c0b78173131211344208f3082b704e40a08f8e817b04a4235809f23120b6caa280bd0572056c1b386e486730e0433791270dde13cca6d84d709aa1014be285e8866f13bc2758dca86475feca30924e86232b8480d427f95c238e2121c1412b2a1e14a8b41db841e083469941cfa80e36ba0b4c11f02d2067c81341b183621de49e081b39c8e4dbc72141b19c162b847044169813e224448f8f7682131fe435383750b79034630088d4814326a45568169144d021604280d101425cec05b80e9066e04244588d6b1e8a3cec27583ef138e0bcc7754109813e010c19b890d021243ac8b68659120a06c2084c10901c206cc27784eb1e92107c79a41b387aa263430081b30c063d5a0d9c3d509e606cc0f597af137106ce1ea898d048618040878f43093a0ce2084c09f008624340e78bf31ac60424875916d0cb206c6bc2838c82130fbc6b283d51ad20bcc6ac827f26e649dc1688011000a1dc4900878d020b24046ae40a181a202140508f2f020a3ca427580b701d2358407081091e4e0fbc4e382f31dc1042607084eb0212536c1918f3282130f3cbee898c820b0ae4068c085014201b405b810501a2325c7a68d6b1e8a4d149b7810f02423cec79081b3093a0422068c105010a028403680b701d206c406880e103b643ac159c2b322d9076e1ea81db1e963d0430084eb1319076e2728ae1131a180479c40d181a235920d8c105010a0284188806c820b0214050806d016e03a4021809f076e05540828f4d1162076a082c10503625ab4070836106db13bc19143619ea22b8479f41b189ea) (ReplayFast.packedGroup 6 0x59b405b80e900f650f43f8407b8b8e02dc2e280b128c25f2c05185e9014a010432e846c80ef021402d80b1014211942108055013e01dc03d80dd11320bac058846501d6431a06ec07b016e03a444c82eb016251842e385c3045214a489e8339051619fc65080a3103501eeb3694db09e61bbc4a983390b161d1a03bc0b701d24d3c0588465084201ecbe58077014617a486380a58ca613fc2a140a38982028a03bc0b7269e07ac07480b108ca171c1148339069601dc08d8a8701c207644d8407b816e59b4a6d84f30dde0ce41ee85e902821d1c2ac86bf00f61a02050c08500b602c402a80a1014a026c09882292cda171427b978f0b0e0fe204dc09b0161029602d8085014202dc07480b1013e026421080a509ee5e3c2d883f90b1616cc40740a5813e021402d80a1016e03a404c842100aa0554058966d01ba02943058477080a038c4c88a250886288a071c0550211029604f808500b6028405b80e9013259b406e80b108ba05d405283f90e62604a06ec05b016e015406e40a5813e021402d80a1016e03a404c842100aa055409c40998162119c036978f0b6210d404c8307092a1e5c1fc4099816e171c2e18099029d0286042805b016201540508421014a04c4114966d0b8a02dc2e384f72f965e3c0de80e9025902960508421013e01540aa808500b602c49a780b70e6603a40f585c50b8608a41778477226a029406ec11b1ec25b340b940a582f61cdcaba80808143021402d80b10142026e24c809b0b8d0286042805b0107015425a407783d603a44ca8a33290e038a02dc085013e016c03b8083014202e2051c4c9101d028644c81528107027c02a815500ee016c575812f010a1adc07480a5132202c4070813f08ba35940518d668103058c4c880dd143d01de04f808500b601540978aeb014205a404080b907b601dc04185c3216e192c14581e50b3a154419640838a3e14a433f807b85160cb203bc3db070e518405882eb11320be425f85e90aa2020c07585c50b4222d403d807703c654bc44782f110ee0d2a075d461225a5c9c89e4083a8c2170c89e829905160a5409280eb06fa0d2c447408194a606ac042809f00aa02840b497cb00b62bac09780810b8a06c41fc88b501061ecc3458f568363021402d80550142027c0b497cb010217140d580b105f212fcc2385e92dce158c10f88a68357021404f8055014205a4be5805b0b8602e4040c42103560fe465780811642203c26480b0835702c417c84bf0bd25b9c321416989e606aca6d84f30dde050436386bf01721bbc2798caf2f720ce431687470d020a4443097ea828317a42e187450e7e161c16488168143016c210809f014213dc0a0816903570e1c05c4169810a016c27b83f9013e01540aa8aeb025e5f2c0b48caf0102020c0de817b889e1a2c5ea4169813e01540aa8aeb025e03a4052844e8283021402d80a109ee0fe42e18243070e05ea050c09f014202e209cc44f021304e40a08ee6814302140b486b30d3a02840d8809f00aa055402d842115d604bc1c383db07a61cdc39d872d0bde4adc08481ab0b42078ca97844f027205043bc88912bea3e120d5c52d0b820a1417b410980b63c74084845f0621042602a805b15d63c7408480a304fd05a604f8169017105ee074809f00aa055402d842115d604bc2c8858702ea113c2f683df02720504448822d0ede35f20bac0850a5a027c02a8155084216442278139028222440bd8f8482d302142e180a10a0e171c101805b07a605a40ba8108814306c402a805b0842021412180a101621accb478477080a5b9cbdc872d103e06aa050c09f00aa0554575812f01d20294227899114461cdcaba844d0141029609c81410ef202947c24243810a170c46182428363609c042416980aa06c41a6957d02d1090e02a805b0e6602c20e7c7db093647920decb210c92502202dc05b14a506cea3080b1121a516cbc7414fa8c202c44868802825b59ec1fc405b80b6049e1eb86d5035a0fe202dc2b908f20214a308055001e027c0aa8127025a053c0368381069602c4234978f00b60e1c183848f0b860bd42c2826905320a2c14a886f01d61bdc554844f15662ac440d82fb0dcd016e233843508d25f2c02d85c3092212540d5c6ed07f1016e02d8b2080db4b7c36284f500d9053ea3083d32dce0f44a908caf2eba572c2ac97cb070202c41839239281a206c7998e031dde5ed47a84127abc60212092c26704d20a2c14a8383068501b625386c10955016e37b978f0536446a02ac08500aa053c021812500da0edc02d835b0822003c0938f4f26de3cf2093c00f20460dc4093414f80da016c1db82f3001e053c0d596cd1e6106ae00781b3206d02f67a384131e61016e05b8055817a104403681cf0486030400780590356003c30681bd00aa4dac02d41ab80da02f412180c1010a0974014975d03550976042800f0fb610347a393a31e9d06ae1e49833005206ec00b83c326da11cc9d581ab27760a84bc285608487537c05e41cf817a10440e74089801e02220e7c0bd00da003c0d48088837b003c79e41b3923641b205ec06d076e0bcc0078f31001e3d1c700890b1e9d01b6042809f28c202c4239846b017a01b405b8043014e0eb4973890d0d35029ea6c88d3084501b605e806d016211ac1798173016e029c79596cd1acd029e09084eb0162)))) (q (q (ReplayFast.packedGroup 6 0x1e7c0fd8007043a3eaa04dc04b1f320764300928904121d7c3cf875104aa4cac0eb40698086243410c91b702fa48048d382330d3204042198321233a06d444288a50a4e14ec93a806908121004202840a8133007403c8d5a811303d497a4085807a01b41e4808305665f82041ca5300f300f403682e280cf15541e783bf0bd24b1c96d403d807a007477a403d810602c422e803d016e019c03c8085003a356c4838ef080f3431c11085c70ca602dca1e80b128c201b400e8d891f9e00cc45694ff0a3e3f347cd92ff07e61eb42584067810600f486382210b8e194c34e8507016e02c422e806d003a15a401180670826038c1578397014a043c3e885e9013a433400b848509b613741fc83dd0b5a12046c54067ab52362201ec09f0172020c00e8079007a019c1e988632a1200747098e190072242445e8e1c80cf007404d403d80f2104c041806d003a027c2b4803d00ce02247098e1905824aea044c01d10c5019e058845d28c20f44b738067195e101426d84bf211a10dc27b975d05220a74c1381e9249200b41a39438807b086cb90803c80f3020c036801d1c3601e42b4809880f300740368cc7013e00f44108f9a807b02c4a30821b02fa230c01e97d12a02171447b8d2505de194cc1380c10a4a11b4a868155236210240de8079017d020e041808901b2037407180b100da0074081804b006649e43e587d510e21d8478792d7039a4cb40758f988207104c00e8d8d1b1e360428993c904121f4c3e5882d253a36449968d870aaa0f3c96383bf12a6444a075c555079e5a842f4859f05f21cc427b40e381620074020821902fa48048d3810108660c848ce81b5039a141c2ae8d5a81bb01b400e8ef881b3020c036801d01b2104c2408d5a81b336249438fd08113294c041c0b7003a022404c841301b2020c06e83d310c6104c00e8e131c32144c9e48209257a1f4c70e882d083e4a7471140dd9c3e22a44a340d9803a218c71040c183be24da041c089003a00f40be809901360f6c1e98863082601b400e8e190106007470c83ef1c3a1e940b593908137218c70f409980da007470d8fcf01ea0f4ca2b8fc0811301b400e8089013211043ea876d038e37ba04cc01d1dfd022670d8fd101ea210a042c227269e53f42e3810f0a0e1a741574083883e388c27486a10c062e945c6893516fd01deb348ef480db00740078f0105720224035806d0106010c04f807705120ab41ea95cb036501de00e808900d603a4041806d076e01dc03583c93066572c03380850516334466d81ef0c0a45d2044c06d0106010c00e8089016e0f54bfd8bf917f60cfc8b64089810601b400e80b717f22fec6c580e9076e3b6c042875b1b0d021602183c92fc24b9cae590df08364c74acf8b830a020362041c06d010a026c041806b0112027c0748099018102160418089003a027c06083b71db60554042913100d603a41e795cb134e2adc78186032dbd030600e8efc811301b404480bd81360edc25a40898106007477a803301124a1c3564089803a01b4041806b01d215a414381eb070a22a40ec9287116226ea041c01d1ab602dc036c06d001e0074780406d80da294a03bc01d010a3b6a036c127003a027c1db8edb00da02241c381cb07a6136c0418077003a030476d408980da0edc04482b9003a3b6c04f8155017a3ee47db8891003a1d6c7d983d12b962adc3028fbe817b007476d80bd018303d40e3933b28ae1d8c7e194c31f5102f6a30801d2dce5484bae855901ea063c91b4089803a387c15c801d076e3b6c04f81551c3a1eb404483d101050226ae58ab70c0a388a036c3b7003a3b6c04f806d07b6072c1e9813d070e055404180891f763edc4488fb31f7e02c42168603060e124c3e38aba8113027c0aa801d01ea515c7e18fc71f961eb43018ab6810b007477d875b1ded020e00e8e1d0eb6386203bcfb711221eac7d9406d80da007477a801d01ea3bf44218efe80db00746f7405b899224aa02ac1bd082a08942e3401d80aa003c02d801d021e01dc02c806d1e8e3bb41f08d6d09d6253a036c2b9003a01b4095805500b601dc007805901d2027c0aa81811e9d01de05b806d803a0154097806d2e76015402d807700da003c02c80e9013e05540ad80890792269a03bc08500aa0074097805b00da0f641eb810329de0222036c055003a04bc15c805b00aa003c0608eed1e625ed47a7401d810a01b49a8805b00aa003c8a080770106016400e80c08107015402d800f228201dc036808511f603047a38eed033e3cf203bc00f00b601dc02c80e900aa0ae404f815502b6264203bc06d00b6015400783d729de030489f805b00aa003c04f815502b62882036c05b001e01b405b80771e8e3cc4b668d6c80ef0214041806d80b60214007807700da092c042805b00aa01dc036800f01823d1c7768acf1e6101b6232806d09e225f203bc05500b60214007809f02aa056c03b80bd016201b4007815b092203040b7913f09de289a05ec06d001e056c27e80c102de44fc5148a2f0e0228b203bcaeb084202f4511405b80aa021404f805b016201dc021978d01464d4404d8131014208a4b3694c125ce06f42e340a3808602dc058946108ca0284a6092e717625eea050c401014d01ee96f86c509ea572c1cf84aa80ef021402d80b128c2015405084651132108403b81310452) (ReplayFast.packedGroup 6 0x477c038415989620104116818107da17dc2e6821902fa469c05b91b5021e0b440ac827b0a0e06d4137832103e2013c01980710eb21d5c3ae91610f721f343eb878907322f9c18783e10362013c07096288363090421f81b0861f043c106974f061e0dc413941f192b20834205837103e109ee05b838f009e196a0acc219008208b48da91a702fa06142fb85cd070e101c13d91b1036a16242c98595173a2c7c5d18b4b0bb608340ac8ba70dfa0d9213dc2d1021e09bc19083e706e208340f8c30f235e096a0c0c5f70b46152c0c0923b0c7a1f7c116875103e209ec213850707ea0104a60821902fa469c8bf91b5036a0c8496c44278a96168c2fb81810c7a48ec3ef87510fb245842c0823f216109ee2a585f7290a142c11f858083e317dc2a5818124761f7c3a8827b081d06062a58569075e17dc0248001009e49bc0c081f1016e10420f8c001001a075428687931201060602082f10bee173410c817d03e200ac0c080b707a60fdc2058bc7130e13ac119418184322c7410680b707a610bc213916d08060602287c7fd088110ee21a843b0c3a0a443404509aae656949bd44f981d2271226fc209285d136622f89192871135608a9283000a50e2269c80117dd134632c97b289931a740de4007800e143a25ec0072d8112e6003881481e3001c07844b7800e319225ac00718b512c60038de0893b001c6aa4491800e3a520a3c007028d12360038e908917001c6294487800e3a22242c0071cf512060038e7c88fb001c740447b800e315222cc0071d6d11560038e8488a7001c6a7444f800e3b12219c0071aa110be0038d4a884f001c5f6441f800e3aa220ac0071d4d10460038d48881f001c73f440b800e351a204c0071d49101e0038e9a87fb001c76743fb800e3b421fac0071d050fce0038e8a87df001c74743e9800e3ad21f3c0071d650f860038e9887bf001c74f43d3800e35321e6c0071d8d0f160038ea0876b001c76943b3800e3b321cbc0071d910e4e0038e9c871f001c6a2438d800e354a1c3c0071d7d0df60038ea286eb001c74b4367800e3ac21b0c0071d550d5e0038eac86ab001c75d434d800e3aba1a1c00718b10cfe0038c5e8673001c631432d800e319a18bc1d50bf6096a0bdc3f102f50c46a648b1a85f71b14a7942f5823a20320b7d3fb0ed21e240b742dd82b61d9a161c45d27850b06043809507d610b426e845f0ec61da43f4959d219a20ec25b85a50b4e4a3c8d5848906ae103ca0942bb914623f4ac884ad229e035c5d189e9156e0aec2288b8d09862e9c1ab82c10c6a186c32c8655172e1bfc5d286e910ca212c7b78673173a15a48a294588583564425f914f053256441ff866d062d0ace21d9709086a5644148861d0cfe228a157c4fd17850a26144847900d60a1446d42ad8b9a0ddc37084e7119d0a2600394ef1d1106f610781bc850b08cc14283f8850f001c74642858bfa001c27a8e9084ff083cb54425d8a164f2a129c42d10124572113c377044d092e33c85a08487001c7434233800e359405a8e86844f139c3018b6484272dac8998b6883eb01d4139410388f2040a0f4c4cf06ca46fa0e1c2f311324324640414f920a1504b7f81c3029d0796028934e83bf117c3d841d7948a395a0e5c5fd22c9063e2d1818e837b024c852945483671bacbdc41b1963e0fdc59641ab8422045cba2419f9b1236441408d8283271f6ca6c972a831f17d49264181828627320bdc4e5027650b43b187690fd21e2425c937d108105ce01a817282eb048cbfb4173842614344fa809482df13ac8f3416b8416514a0b4c0e1294d058e1fe91cf24f1056e0e9803122ce1e3c0c9415384a6173c12d414f82fa085cbc28c7480d3476c29980452e4648040348699079260cc9738401139904fe0fd820104560b7416d923c8273476c1d483a70036186447a81fb0402593c23b4131841a243a096d4610d35049e6ec928b1b890496a2181c681a30dc435380d08237154497f4109871249fa081c6d907020d2c79280eb8d42180c5b940e3abc634ca06ed5af1bad0366bd78956819314ac03640c183ea486a05fc58b0b2217a487495a70b85027e06488c70e1e026e3838b5a813300bc01b8d60810b0fdc40740838c0a231a03cc5e921d25712036cb210c92062a025c61d2d1500f62aa8728803b569486f93ba801f07ac4774007801e0074780806d003a00f403c80070132020c358978d1e1e363401881d300960214bfe8fc48133001ca308079007a01b42b480990106010c35891db03d60884863943d0b8e5ef49588523010a0bbc0de97b90c661cac3968401080a5272042d1db008602849734007810600f48ed8085013e01e4021890d0182001c1ea948d2ff645b4a3093090a5e100494a400781b200f40418085013e01e400380c10136012c05f8f0e8183001c041803d23b60214021806d003a03047e240d9800e00f48ed80790106010c036801d1b1a03061ea97fb22da14bcc00409ba3b614cc0344007803a3bfc04f803d00f2021404191db0ad201a404c804b003a026c00380bfab464a22003c0990c02076400e806d00f2020c042809f007a476c2b480690136001c0f580bf1f4a13a443483f715e502fe03c801d083e21a47ce83f709ba2bca003c3ef009615a46cb8f9b00621434104860123f642cca9c87590ebe05e411691610f1a)) (q (ReplayFast.packedGroup 6 0xd0ebd38766867f0c1c46243358d3a172a198d2790faa1db48fa4321816e12c2188d04d20d25fc472e430f8be62492170c2392bde24a2157c38b07d64e9a156c27b051302cc1c7427b8cc634aa129c5fb131909066b191491ab1073e6e686e11bb106266ba8f1d2292368208ac07b022a0f24bf483f90182275a0c3c3ff030d045603d83c9296e5fa406081152775061e21b978512c904562e186552759030664585230a5643844b285610c5e463414d869b02ad01ee0589461031201ec1e494b707f2101406084770d2a472a060c3c9296e101423483072eba60c203dc18928c202c46ad811508d2119c06092df00f64ea40878bf5180e452460840c1839e02c4064978f0b8a140c0609316822b06246ad8051030e34b469c8d371a7604548a44187831202c42d982532d1e5ee434a923d030e17142e380c90e5a1caca634187840606246b880b12d1e11746ad8d6704a65ee436f82410002002c04a876321521fa4b248d7909ca061a129c7db0a8248f2120d7b90dbe094c1208db7229235ea120c4e12aa21d8c3b487e90f1202746bc813b26fa12ea0c4c0b108ba356c02883b70312005c024806300c202acacc85ef0bda1b7c88d85c5075a080c206827b04a6370c275824084a7239c1298db684f734dc69d825389ca02720c4c273025a14e42958253052e51e4bae8c1703d652dc0c44273876e02c413980a1075909ce058801b0472511c9094253825a0e8c1784241a9a2370a11ed7bb29b6170c1e486bf0f4108a621682ae8443472c23884cd0a6108765b18a7307020cc45db421391321aba0f8c5c70406525c3b387cf0a9a170a013c807004e4dec08784c883cb11c40a6868483871194278966a82370bcc366811b00f106d622b94b6833f554486795b082f34cd4b58942d26aa1da428390cd0b8a170c101869d02f236046c58225033d05e6a1687690f121dac3cf803702f211fca7441798866372c6db80630c0a1cf20b1d19b20050566916812480ab559402a85c481cf0ddc1c181ca81a717f4b9740bd84ee06ea051c3c900c601140699224813b0fac129407586d2062a028c0b30081010e48693a8808301d402184870902010405183f5008202c422e9461287a08840f885c727a200cc34e848d09da60ea021c48100a20fd405b80430d625664207948703d60e3c07480e127ae06d44d9405180a201d605e8242808301041f7405180820fbc24084ad00ea01440f840758242045423e80b128c208a4b3685c70b8a122c242978f0ca613fc97f405188be4f52020c2210b9a01040f8848100ea0bcc04e8221016e01441ca97af03d617342e285c70ca60294ac1802305c24b3c11e82a1051e039c07089c3137a17444df409d80ea08842e285290a3e11eca1e92ff016101d603a82210b8e0274c138481091a17f41bb8b17066a22cca2f409d8442431c283805100ea07c46408179218a08840288483013a07c40b18374813b01d4a1e81f1044202dc1208483013a0f7c19f845906ae0dc40e9815903ca171c35f86b30385079624883df0766055409d8a8f301a2a6a0acc3df08b20dc41c083fb0bfa2c5a04ec22100ea173415c932f02aa0e04a6485c72db6009400d8183013a126424f936d0c7205641a58311162e174458a4159878a10242fe88f080eb088410e824102b2120c139932f07020d2c2e38483265e084c2fe82b90d3a5b6c00d809d093e01d410281e484e71164102835682b308842e6804102b10906af18242843b01440f880b108ba1204a6b848484273c94102836683cb0ab478e415987c208141ba4051816e01441e9978d071a17ec2058159043a102a028c0b700a207942b485fb0426101c0fa80e904320d52109c5fb044202dcae8840f2172084c12084548427010c2b492e703ea084a120c5cd26da125c1ad41e587ea5e341f9404180820792109c0e9072608642274051a69e010411085cd00a107d623c808d03e907c605b838e836b0f2422a416382c610520d8c5f7090209040074181b05e435203ac3670b9a0d3427386e10425003e05b838f011a09cc12180750302003c07085f7016e53da0c0c53307ea0384aa580b703020f3cae58381069603a44ec4181aa960604106847c830317dc019954b03020fa40db92850eb206c478e4181830211520d8d1610f9a58544298398830300cc2fb85a3254e141cb0781b082b301d4119400f82b2060400783c907ae114c1b082090a1a056c414400f82b2003c20f80b7082243540ec961c801f05642b485a9070a02dc0074159811a05641ea827a82b306d42fb8f0f03e25ebc104803107920e5c0ac84a1036d06d60da8411071a580c1ea83d2836b0f5c1ed81f082b306d40ac827b881e580c1fa41f1870e580c78741b5896206d40c083f283c312c40fa83fc836b17dc0ac81b50962010cbfd83d5075e07c4173827b06e22b7c5ac81e124662e741af85db174d09ee17384b100865fec29783d522da17dc2d482730d4e150436d8ba483e317dc0ac81b509620f540f884810bee090605b821d81d208662758007131907c6258835704661164139820900d6038410e84f8836b12c402197fb07aa45b41d784792a9e106c13981b5068612d492782eb1e3a56449c841b586e22b7c5ac980d070213d41444159896206040ac80b70bee14cc1c6837d130e03841fe84eb139506c6027803306e2) (q (ReplayFast.packedGroup 6 0x7ac0a0820708c206246ec837702fe02c20c4c207010e07548c288b7159217642ee87ae82f3042c2e684fd040e17340a0818503d602045638b3503aa073a085c03501c6061410380390466375c6ef810b10ea02543b5879f2f0e356a071c0ef0512038c0bc84f507f21b146ad80ef03e235841e482b9076e198caf1818882ff095c11680f882f300e40a0808101de578c08ac18503d60a2469982072efa2b1a077c11501de35846ad811d0072084401a8185012a1dac3b4879f0f1205e40bf8c1f184637446eb810b2f0e377c0c68d5a82ff05e408a803501de35846ad8211023a02543b487890ed61e7c1b882e7062e305c60c8dcd02fe06360c6823309ea4b7c26882fa831b0474270819f2be21a7442d8d5882f3045401a80ef1ac2356c108811d012a1dac3cf837100720b9c1448179062e305c60c823d05720bcc1c08081026629220bcc11501de35846ad821106e206140f5803905ce307c611810b02f1045614484b100720a245f48beb01de35846ad82e7030a07ac38b820506e2045469d8179847a0e040408ac4822b0a2469e8d410bf61c5c0f584ad022a34dc2a58ac715ae2c04a8f85650b860a3c14d828281df0a2469580ef02f105fe01c8dd7095a13f41c08dd901021b8458d41799ab6084408e88131b9a0ae40a9c0b1058608ca077c0391ab60dc417a876b0f7a1e7c3b1811d0422021c1c493551026141c6eb83f1016211743d7815325aa52ba040c03b007205040778d5b02fe05e40404141828237642fd8dde82ff087c1a541799ab60ae4119811f07c1020607782b9051203bc040821f14be0bcc09941418bfa18146eb40ef9ab600e40778ddf007637642fd8f5109ca087c0e880ef0512350c01d8dd90072377c04081410bf613dc1fb8179245602c41db818d0926198c4444179a8b21f240f58885299a06640d082fd11f9050601d97ca81df00e401d8d5b06ee05e46e88dd709ca181427e80ef028105e66ad8377007200ec2fe84fd01de13bc0a0d1ef16c903be876838115460ccc84c84ef08de0fdc45192c911f9020610f838080f7518c6b0401589da047c00a848880730a2405c80ef051200e405882210171016e17984f329b61bbc8dd80b9028202b405882b90d8e135c44c813300b610e4a59866f010100e66ad838f02f208740bc838f00f635840588d5b28c200ec1448be91a76139401c84f52b964cbc96f83b70f520f74672922b1ab21c5c09d8a950a2e5be4a3e8aed137248e4224864d15e900e6272828917d21174a308d3908261354696847508e6609c699812127a6136401c8d371a6205fca86831e843b01ec6b096d11aca06d636281f082f30e3c03d8d61016211746ad946100765f2c0da821d1ea2376461284e5266a05e46cf83b726760cfc462866306960e0424c8a5c843b0e3c01d8d5b00f65f2c0da8d61016211742778179076e35642f181931b9905e66b08d5b09ee0fe41ee95db075e05e46e241b5851234f469d8d4309ca064e30286aa807706d40c9803b079e08741448d5b017252dcb9a81152eba154c6b0826126da0f7c11941b580765a841e78289036a02e20c9c03b2d420f3c14484b1296e115c144803b079e12c4b9a8553296e2fa4b50821d03264db413184050d2a44f41094263879e5cd42a994b726da101421b82130b0a609c33785188427182c499419385122fa413084f681df0f1405840bf81fe468201dc28907c202fc6ad80b9007613c4279819305320a2c14a861f04da3094bb680ef0cfe0e0c3318377025e223a0c9c0bf07ee087401d82eb055624b405f803b09e60fdc13197bf04261a740c982a1051e42dc7c34193817e00ec27983e1150613c46ad83f709b6079c16680b111320be40c985c508ba35842e5809f1b95084e05f83f7043a00ec175821284c702fc01d82eb09e213cc1fb85a112c65b5c2e1421d854a0a4c14f82a30c4a199cb5e8f870a5a079a01dc3e1017e0fdc01d84f5043a358424d87da843b356c1f2942d04c61da46088dd30f120afc420837729ea374422185fd056608721f2c3b70cc5098e6ad83e5285a1d9c3e787630fd200dc6ad881107323564206826307f50f961fe8dc080770f8405f8d5b007635841f28db9276e36da01dc4db2b321f6c295802d2d5e103411993f900761da21f2c3e507c102fe1f08d5b07f20f546b080bf07ce5b4415c8db687cf0fe41ea8d611ab60ae44268232817f0fe41ea8d611ab60f841f381f10da21b141a5838107d202fc1ff8dd31ba213bc2fe81d0817f1b1436880b1057e02fc24c96e50f6630921ffc1f10d8a1b441fdc3fb07fb178c1f643fb9e4a1a441f6c3b71ab10fa63628c071b72370415f9133039636fa1f3c3d51ac2356c1f396d11b6d0f9e1ea8d6107cb08cc4268d5a87c30a2469543df88ba576a1e9c5fd065503e622e81fb03fa008416880f9015d0f168e58239304e087ca25807f2416008490943b380c6463405684cb078e151c10081fb043e0b921c9d61d24f10e3651d8a35151619342bc8a36870f4aac0924351ada21202062c02f27ee1d9c8b38763215204640ec922f23161dec07280df0016013496283510f0603121bac3ed07c90da61f781b1050d051e02594a3249e5302062c0c5028d0d9e107969522f90d8632586d286b7038478143578a0e4eea1a1c34328590d5630485e6869b08e48e591190d85) (ReplayFast.packedGroup 6 0x359c0948d59021e00146b0828900f635b4af78d2b007259e46b5407b851234ac01c86dd071258f4bd5401980720a240858d3e800b00e46b5800507c20edc6ad8d591abe009c6b39749289100161f083b7004e0a246b38d591ab609eca24876b0ec61da43c890a90f121eeca8982d11ade13d48f291ff0009004600480271ba242c42838309074e36641ea81731b9900261f0840d001204246b04009807235ac004807b2c25002603d8d6d002200241ea814107d60e2c1f08087007204146ea93430fb200643f1410580120f841ea81410022021c6b493430fb20c6c00cc45d23b500260138d670012009c00883af2b2201ec01c8ddb085a041407488b113f90026004807b003217dc30195cb1bbd00660138011075e564403d8019085a03a402c89fc80330f84107801107d600241c580870032141c9e5846307d900661f0820f004e00441d7959100720a2491283ab003200b4a78876317ca3564093822b085a2ca2093d545001100466b18d5b007235ac00481271ac20f241f0807b004e083c1c794b72eba25bc1e58010824f0f842068109a8da038a082c009007217f41fc84f51bb9002614481051a55000e001800927050416071820f0466356c013840d11ce359a049c45f07e2168c0438389006e04249c196910eda1f2c04a85b5073901ee03d814f01c6024cacf91e481270e3cb9683e100f6053c6ad838f024e009c08281530cc6356404987630fd205e413b83c90482359a0bcc027191630244088c1482a70edc0a74105829e356c1f0812700230edc01386631ab2024c3b587630f2242a46b38005ac92004400281051ad1053e20683e1024e356c0a088e71ac905060138d6680f70f84093840d00f504fe0c591ca824f00e4101820f093a466c1038d9a822b5a3c0d9923c821b180c88a410b804e00e46e785e31bb9040e29991db047210048d2813f00360c8a07dd0e12fd1009e01383e081df05f4af782e5262d009e071820f1ab6009c07783d51ac20ae407ccd65023e4aa2077d4db01dd007e086801f232103bea778d6f1aca038c9458d5a804f038c6ad82b901f2047caa8876b0ed220b4866802709e603bc6b786a10bfe0e44907402787f2356c07c95510ed24334275838f004e5b446b083c901f6038c6ad928b1add03ee37781e51ab2329c34e87450e7e0b24340861b2f7103e61c782b9004e038c6ad8dc50c0203e4af48dc5066e372c1bb867116ca43b435440f981c60ae46e288431ac213cc1fb89cf057237142798dcb0ce2136c07186010d5103be07181271ab50346301917c804f35b46ad80e31ad2034433189f90a0e5aa46b08d5901de08cc23284f12326038c5f8802681df356c071941d08c21ce46ae840d061103460718d69283a17dc2d180d101de1dac41685bb0d3a03ec07190d31ac2168c2dc85071aba2fc407c814f061103ee278966481df356caa880930466043c27888cb071e5c3c0f4830281a303bc06840f981c616e48698507244a3582077cd5b01c600e426d84f109e608cc0a083e3020503466ad80e300720ae411996b52aa21dac3b1882d0fae03440de90b12e9e33ac283850b085e256c6b09225079236841ba933d1ab210acb8740d19ab608ccaa8876b0f7a20b4b5a80e31bae03746d486011ac2034428e83710d4e0c54b1c8d9d039a09bc28391d481cf0a3c162833a81c700e46b540db81b637046df85f91b75036e06d8ddf1782375a06dc0db061e376206dc6e10bea08a2040c4dd2fed00e601d838f0072038c144821b2a0202c4c079721068217149668081304e4cbc06d97d10202199c60c88a514ea28ea040c38f01c6496c11a803901f202046ad80ef0526309c61180e7182903be07195010682086cb9080b101de03ec11983550cc103ee04082891a76356c6a184e706ee00e46a086e107e2038ca8082d1016203e43c08d2d2a1e040469983810242298a077c0e304365c843a98d610162020407d8f51021603bc292853725fe48e46b888450465042e2778d5a81f7038c10d87531ac2356c08585c901de138407d410b81c6086cb9087531ac254041688d5b0162149429b923925fe08cc6ac8d712886454c3dd40ef81c6086c2e480ef01f708cc368866081f3038c04092cf2a0102060858d5b010203e415c8233304e03ec2768d9e821703e40408d5b082200e46ce803b1e1e17ec1448d3105720bcc6b880b105d6364c0998371127608b41d98d95115e248200ac6a50416005207dc289010203e469882b905e635c46ac80b108ba08cc44c82eb17fa2ffc10f810b1ac25eec2e4869d0d9a329c31987f7030653a485481ff000a03ea085c08101f2356c1448d3105720bcc6b8815281f30a2469589271ab60ae4119811f01f21d546b040f982a6356a077cd5b0162172422e833481c73574040c03b0102609c04080e301f203bc6d38c03180a00e499a823d1ac1038e07c8035010e038c0778185051200e40f582070466042c43a8d5b012a1d8c3b687e902fe369c6d28da92efa3c742fd83f109c2067c08a88cd2a3a2bcc34e94770fda08b41fb85d711fe05e20bfd827010105e6a8f8b00821702040779827085d03e604080ef0512609c699408187c20e3c0bc80e30216359443a82eb0b9a1edc0408763215202c41798d5902fe5ddc07c417f81c6042c6b288750f6e1d8c854876b0f3e17346ad8081030a))))) (q (q (q (ReplayFast.packedGroup 6 0x564415c80e9090e1154240842d09ca001c4fd4035803a00d415c800f09ea01b201ac0fb001e0fe41eb801d074624341cf803528c20edc8ed846708d22c4c021864d0a7e1a042808291051e030c47c4043857200742d980fb07f20f5c1cf94c6806b007400780fb057251848ed846708d200d41eb83f300b20e8c0214059876e010425880fb25be170cbe586d10932125425c92d303d61a2a01ad1db2b960fe4064848f074d007607d801d00820d8a00ec03501f60f249128527008a4b9c15c800f2b960074c198059263a017419684b706725254bae85ff11f900d607d83c90572003c032916d0069019602c801700ca0eac96492910ab20efa02cd83307820f0cbae8559263900d600780fb05fe02e2007c0fb006a0fbc23c8059096201040fa800f096e0f2a02cc0fb057200d40d48a42806b120401a800107de0ae4040856901c203a40fa84b1005e01641e680ff89ca094a040c03500020fbc15c847901fe02040f040ff806a03a400080fb07aa115407080fb0572121c216976109622794ac8916c806b115407d82b90daa56441eb95cd07de00d42b4951f2682121a01ac0fb2b9a141c1eb806b07de11e41f985330a56103c1428287041206c42d184b1006a4fb207dc48107ea03ec05c80fb09620ae424384e501fe12149c0845507a2178cae5848c81ff11ac07f8287091611ec082850726c1041607f828701f612c49aa83b9097903fe07d84b101fe56bc1f940ff81fe121407d84b1006e0ae4243820f01221d8c3eb874b08aa10b41f5874f0762103c2a4964303c60f6c2ce40ff81f612c415c848702224d5c1f9813d0bc6123207dc0b700820a1c15c848709ca00040748007076e0554242846302764ef44d389a908aa13d41e7848d028a0fca07cc6972441038e5068571142103760c5881a81b713bc0c9409981e20fd2049c62d0c361092045c24515bd02061cb83b52ec20df202cca45255a06da01cc3d529dd00b62d18366804f047c0b7401b817201041b4401983b248bc8ee8130802310343ed40098a264faa000c001071d001679295131e39000614480011a55000e28795b4800300146b2803901c6000cb4f80011ac2026401380950ed2433400495b51b310026071800118ba3582001c0032bde00e40028233000235840718d6d0826009c0498d668003038c00280190466004401c8d6d041e002400083d5074e0ea4283802d271242c2000c5f70b46083c11680870012009c00d805901020c2428390b1104a20bc3b68001012902060138d951b323c3c1c583eb0a96077a02cc5a3010e009c3db81730ec636ecace8dcc80730014b58401b81f64eea008c0050032038c004801107aa0e9c1d48507002e00b405796b1026e023c6ad876b0ed220b43c483f909b605c410790b100b10046002801901c6000c0048039075a4eecb58802d0036023c6ad876b105a083c008824105b6080201cc0b1000a006411980e30006002401380392a2a07ac47a861908ee0b6c10091bd0042006c2a393870a7e02bc97383a90c9a0524a0080ff1ab610f41fb807d023e0e3406d8dcc8033000caf78239000a002401380390512006409c81eb079217b4281920b262e0b6c18c83251ae2222200ccd5b0512009c004800523b617c411c972d23ca0f5427b83a70bda472cb578bd30b121cd409788888007001401c801907c235ac6af86411aca05042fb86a70b46542c2dd80031049000600080031b9a45546dc4019807235ac0028009004e00e414480191ac202041198dd11b52350422f808b075200b40ba84e11ab5022e1448d41024608340138dd108be307461083c91b7e0b0426e800104c9020611c91db230e0354909918d002e01841d483ad28ba17b200cc005051200640408203233651c2040c2890072356c11c918705a2001401380811a7634e469986a729ca0dc409083050ffd02066ad800501f101ee0748b8280330e540138289046637446d48d4108be048c04c8080800b041403d8005004e00e41448d5b0032136c27a84fd06960e0404580dd1a7e35046a18d3303b617dc370872681bb13d40458d6101ba0ff46ef40dd869600e406e81cb1bb903762fb91ee8117009c01c82891a76373c78e8dd11ea202642d185f70429006608280190012128c34e84a5021e0f846b68039037a35aa00ccd5b020a01ec002828908ba11ac6ac80190216022c06e8d330d2234da06ecd5b020a01ec0028d61007202640888949012a1da43c480dd2e8e36a206ecd5b022205ea045c00500f604146ad845d08d6356400c810b07f2022c6b0838900720a241e780dd1a7e350469e81db07e2097206ecd61007202640888949012a1d8c06e817b1bb503761c4963f01b9042e0458d61004e00e41448d3b1b9e374404c81111292025413f87631b9a589cae583cf1b7100666ad807b070200146b0846b1ab200642348027020a1bcc03d834b00720a24085813b024e461c0568aad09ce377c2fb8aae824f11a4233846b260a035495b829d231a10f45568ab3095e2aaa085c027051234ec78e8f511ba2044435181bc820b01ec01c828904720edc494407b804e041427a807b239603ce43f9119234101ee6b680271ace00146b083ed1ab603cc156807a820b00146b0800905122fcc08284ab094a1b3c1db947f028204246b68d5b1ab209ec03d4109a4160c9c98b4105804e) (ReplayFast.packedGroup 6 0x247403d80a723ca02645c482c90e8a1bac145864f21f60fe41d095cd000200d41e4810301d255a433380f30baa4dc4b298633027f100405840f3800608e4bd789af137e09244d84099ab9a000405391e5006a0fe41e4810301d2052421d830903d65ebc02cc9b500b226e203dc003014e47940a4807b0d060a3409f407b82a601ec07980992b9a0004074835b029d054e05394e681e7054c0538149000603cc43c41538006054c0a48275239505be00183c927764b24a5b41538006054c0538149020a239409f4165851e0a6c1c1415d838a22e203dc0a7029257341d3959100f5054e05391e52b9a0004074835b0132053c912982c829f05247a880a723ca573400083c900e61d5c3eb814f00da15245818f3e829f566c831409982923d4401a80a723ca573400097af03b248947f18e730792026209ac4e50efd040eb6f85df23ea1d9c8b380bf2486038477b40a7800602cc05340bf83b2038a053c0a7017e124c05840bf814e04d4097800305b602fc05840a782a6053c27a95cd016210041fb9225014e5364211861f0c9e057408181eb28b23d4a081c0030292040a0aec003244a0524ae6810301d200040f594590d1a0554071c0e11df901b60368a13142e15b4507406d80da038a0aac99d133e16bc4d1414f829e054e1fb83a6829f05240d684f6829b0a2c0f7960082935cec02d41478b8a0ccc2e1414580821da20a0d20b000504f60019447015d04e607a8e16826313bc0bb40c5818a41ea093ca2b20e9048e7d88f1d031e3c92090c15d000504661489376821714f437d401f800611c40a68365003e4422083c6ff020e2eb43838ba8820f1c043898baa820b221c44681050e3a1c545b84105911a2dcc3918bdc81f700bc26940f19106225206dd01f1f9e047472f40c5a0fe291482c40b981c23bea05bd07d1ce23f84bb09060816b138c2778efa814303847e3409d81c213bc27b8a0481335d8483140818102285c4df85751425020604089bd0ae22702040c5730afa2852036c56b0aee2852034c5390a5607aa032d2fb0005016e00180b30021016621f89b680a7270422589b88023000c179812f15d6004405a800101d2177c02d8065133e265c1ea805900a6398a032c00300220bcc575812f016a03a400085df00b6476c6f795e900ca266c27584ef1cc9019600184c12395016e210976f1331016600180b501d201644cd84eb1bdd014e2fd8e5e80230bcc008804380ba0002008c0431db63374029805b1dea3be46368c71005e12b407a80c52e8a3bf43b497d9219a00441ad405b80863be40218edb19ba014c01780f52e8a1d9c3b49167219a48bc77e8ef52fb23c0c008c4e92fae1f0c0088efe8087023402182f3025e017402d800080bb02d4001405b823e13ac03580e101d2262a02cc3f7132d010e179800300a63ca405a80e9000202340978cdd01c2010c4cb8f4907920f5479a8f4324465fc47a2805b1e8d014e0018053016a0002029c053006e59a41cc87d50eda071a029c06b01d20bcc0708037011a33740978841285a265c3b39167036e47b4b4083cf2dd1010e04684ef05e63374097898a808303840b2403d81c2000201ac0b3000500b6001802d047200d40da95e30bde21fc2984035800600b405881c70ece1f3c05a8001011a3f6486a8fd700ce00747e195ef25e23e72016c0030166387200ec9130005006e26e809c801f083cbf3400d8bee00b2003c1d30725000e00e8481001e001c000800d0006006c1eb86d52b9a0fe432c84f30cf6036c246401b800e006c000400f801a0fca003c00d07e60384001800f091a13cc03580e909d608644f3800707ea0f2422a9379096201043008286800f001c1ca80f1084227ca007c4ed001a1bf4001806b000e03a40708671131a17fc143804105e65f2c258812f19ba2682006c00d0002003c00dc3f5016e0d44258400f80065f641ec848d050e003c190400d80061204245847b000e01ac07080e9001a11549bc804f0962010414382eb00360fd48f297d907aa051ca71848c80371204be99278801b01ac074801b090203842458007079e27c494c8017037602644c74003801a007401a84b10082000c243828703620fbc05b800124f259c43ea84550ec227c402495790901000e01a84b100820074003800d01e2121c1f982870006110408787d1016e433400088e908fa54cc9ed840e806b003400e848708be576c240401d800e090a006c00704860fd400e803d006a0004003804112ee0fcc0ec84b123b61d4c050840f040e4c0c97e800d08aa0d5c851403d806a0004243803d08aa013cacd87e10ec2010c25880692512103a021c287090e00f422a803511be000201ec287006a00f41f9848101d2180410c403f8c0227a201ac00705c5007624383f5003606a436a9591007e0f5c003801d07de1154143842d07b2157c5c283f2803b0fbc26e845f00361b5400395cd0cb2108c2018401035206c42588087003a043c08c8455090a0c6c0838805026e20ea00ec1b10962021c2d1801b0daa10340d482af08a9003e9458480800f003c07d800723ca14cc15c803d090e1154240840f27ae0004acf86d4800f007422a804307e600d407d95cd09ea136c15c8001009e121c240848d07d6001c029404381f600d4ae68001003a0ae402184b1090e1154bb08480808703ecae682b92982)) (q (ReplayFast.packedGroup 6 0x37ea051c0110b120f5402e800103a6005c02e807b8002038407489b280b300d42998df0806300d4008852b0a660f5400b805d000201640188e311c560384ae580e906da38d2018c07b00b200d46fc8003002e017400081d304120044283803501c2028c086803107aa572c05381dd29de24c2053c3d52b96082401a80110a56029c301977a814f0f54ae580110a0e017400081d3014600d42978521002e096c1bb8c4f189a0c32051c0310f361e743c695a080f7016401a80110a5637fa02cc05900ba00040178035002214ac29980170a0e22c403d901920065bbc04a81d3014501ee02e80110a56005c45880e90a660f54ae5807b014e40341e9900e814f0174008852b11620004017850703a6081cab140a38ed657943b3407b80060174008852b002e0f5400081dd29de02a202cc0030a660f5400b805d0002004428391f50ece459c02c81dd01c200bcbd2961a80b3017400080110a0e003c29989552f4a3c4a014c1d91ce5005e001805d0002005c0598dee80372ba43268aef00b201ec0518ae6802f004407a801b0052005c1e480a71fbe076405bc06b01d25b7c4e2922b1365029e00b8071800600441e494b72e6a018c1fc80b1097e145c90980c0802f00a404680110a0e029c29c97af002e03d48cb92f500e21d9a053c01b1dfd00a6008852b003614cc7d085072dbe5e9200dc0110a0e003c014801b1f462554bd2401b80523bc4001801b07aa07748fa876722ce074c9218ef6803700a48fa876722ce03d400885072f5e490c00d807182b63e6200dc0110a0e006c78780e32f4900a6299802923ea1d9c8b385a9005e023404c8071020652fc7e240998006011464583c9296e54fc05e4071800647d43b391670b5203d4017808d0c02436c0ec822d00e2012405882e102fa04f2014c0110a0e003c07a8fe125ea3f2400dc003079252dc30090db045a463428b80b0802f3f1470f924301ea4bba008c003002e02cc00d95cd01d200442068309074e4eec0f583f70052014c04c843b00b201ec051c44315d90266001805b26f6488428487a70d92222a029cb5300a500a6008840d0612005cae680d88023004415c80030022573407480170166006c00080a7079200a49dd816f0146537414e8885021602c41db8099091e02e405b85df0e2e26ca05cd7af017226ca05bc001016e038427280f2816f5ebc76d8a1d022e3bf47808ef31de20ef416b40a780060044ae680e9002e02cc00d8001014e02dc79b8ef7016e139479c80e1131a17ec79e40b7805e02dc05f81b70eae1f5c3ac876529e205ac2bd80c4817f3f5cb2a8fda816f4a1477e96551e01029e07480010bbe37bc0448e55026a399a044d1ed0eae1f5c01c8e5301fe396201cd59b148a39aa008c0032b9a03a400b80b300360004008814d0072177c6f78167245e029c3ae898d0fea17eca204039800602cc008814d002e5734000802f00721a3408f80891ded00e600195cd000200bc0598011029a005c00d8039014e04fc0ec8efc814f13940b684eb062100e600195cd000200bc0598011029a03a400b801b0072011491283090abe0fdcac880bf01c2280c4c68a010ad6029c05b40bf805e04fc0ec80bf1e721a4c7eb403980065734000802f016600440a6801700725ebc09f414d802e006c1e48029030e4eea01cd5cd0002038400b81eb01d200e41fb80f381b226e201cc0172b9a000407081eb01d203644d940178006006c1ea97fb074e005c07980af00725f64ae594dd2f0a52dc47186750d6904fe07a80950ece459c9218fc3129a3f0208fc11f2df64a1479a403980060f541d397fb002e03cc057803929ba573409f814d01d223cc058414dae6e0edc08c413f807204061ea80fb89ee0fe201cc003016600e400840f380060f5400d80ad01f6572c079953d05d65dda079c3d501f60e9c08080f323ca123c8e640f387aa03ecae583a700362f6c079410180060f5407d94b72eba0f2a07dc00307aa0e9c299801b2b9a5e1402d91e509ee03ec5ed81c9296e05bcba0829103ce168207dc59d0b32070433c81e681e716742cc82cd2e6d029e053937901f6415a053c0f30621026624b80b080f711342238ae480db100491c8422803700d405391e50292573400083f90792026400d810100da01ec074810300a626d203dc0012b2203a408189b7138211144dc406d827e040400d8099014e01ec1fc83c9006a47940a495cd000207ac44288a522de0114184840d029e58640a6931d020601cc036875902ce1a34971414d852e05320a7c3f9228a05743a480b1092a5e1209fc003014e0fe41e491e50a89040600180a723ca5734080820323360362080c0a707f20f248f295cd0002040402781d91e7104060e6801b0132029c03d83f9079200d48f281492b9a00040808717008a0c24bb9840d02a6107409f815f187a16ac0a781679cbe387c7338e5509d603843bf415f85de1c2419995c2827f1c5c1848749027e53620a9c003003600d41db82e0829f2bec28198210006064496585d28203000401780910ece459c081806e81e74a14827401b8006029c03d83f9079200d48f281492b9a00042e280b125be170c363820308ba01940f58239239617b436f872f0a064c5c84e80d5020209cc02497af11124c040b3815f1c32386c00d8e1c8133000c03d8099123a170a04cc00300f6) (q (ReplayFast.packedGroup 6 0x22fc392871916b904b60e282cd01cd049e1fb88788237010c08d80e100860044210976f01d2258208dc4eb09ca397208ad5af2ddd035e15c805a80d705f410b80a301ae07e4a18815f05b210c40ab404780d6011a074c06b01d1039e03581ee81bb01ac0f3405780d607aa000c0570001036637e80dc819b16a44bc40c980c612a2062d5bd067502de08d80b081330b24073406580ca05ca04ac011045d02263958352803f007c899405d806a1d0a01dc05d0075021605681fc8103040c68d407b80c60f1a038c14106320572034c05d000200d40349019000e37c2034ce210412384a02cd6df0bbe083c421805381c23bd201cc9d913de1c2c4f540318f1247a200dc3cf0189005e019919728c61d8c3b387d722ce56da008c05d0002014c00b801b0062016401a80392f5e01c403987570fae1d7c3a8879f029201a400885072b3639a403d8e2c80a7005c00d805d0062016401a8053000200e4bd7807100e61d7c3a8879f00d200442838e291cae01ee104860104aa4cac2c0401b8036005e02e8059006a014c000801700e2052403480e90111006e02e8059006a014c0008039002e052400d8c3f18624f5c61c401b8022005c0a4805300ba00c400080392f5e148c06480b10b66518429a81eb025a48e408a801b07ee01ea038c017007b017401e4053802e017400080e1002200c401c81030792047c09a84ff02925d74029803f00d201c4939808080a7196494884d1275900e602e8001002e038401c84eb139601a4008853900b21804022c0351bfd00fe02e80e880730174074803100ba00e40428053114a011432e8017000201a401a80e1002214e42938059012a0fdc1d4803f263a398204ac011010a014c0cd9101008a0fe41e4839f05e622aa029c06900ba000400b80e103b2004429d8031135a26cc1fb839f137e26d412780531f3e26c2042c01700ba000403481d9006a0384917875f0f3e004429c804500b200c4101922b033a5e1c4d983f707920e7c4df801b0bf618043d28e7502f239da01cc035002e017400080e100d248bc3ab87d70ebe1d440ec80110a72016428380391cc218042c08549027a03347288a451cc500e600b805d00020384034922f0eae1f5c00885390a4e011402c8039188a311c98e817325ce075c73a4039802e017400080e100d248bc3ab87d70ebe1d443ac916103b2004428386010b02160c2a48671027a021404a80cd00ba000400b80e1245e1d5c3eb804f2476004428381d90ebe1d4430085830ce21d648b08059007239e46258c49100e4dec34e86c91c8216fa04ac0110a72149c29d80590a0e05bc72d8c39263a48e4251869d0d9225042df408580b2017400084f509e23d44acd8e5a80d300d40188dfd00b3016402e800103b200440348539002e01740008031013200bc7a986891e7101a6018805900ba036202cc059024e005c02e8001005e00c4008806923d61d643b294f11ea501a629185351922324c98d4059824e11e4018801700ba000400880e900b20214206839f074a106c03496df23d61d744d980b70fea22940f581a52456440410389490416116c29389d30cba27acaa182b105aa27b2034c0e9000201a491a4085802e01740748127000202340188011010a01a404a86d126f603844d983c907ee141400d409580ba0044034801701d2000404a80e1027d025627a8094827f0d2c1c089b0812b4fbc36296f0810b016400b805d000200bc04289492cfe0252042c13f00b2017400096df01d2049c0188011010a13d436484a308ce058c0408819086d058ea6391010035021609f805900ba0004b6f80e90062004486f808102c6011404283a882c70004b6f80e903d626dc9cc89b4810300c4008808111ea10d421b8063079204d415080d7015e13fc0568560810300c4008804525ce1e940cd8503010104fe02c805d00025b7c093802f2442043c9798072812b56b404a4127824e0f2408f8063002e017400080e1027d049e093801700ba0004017816302ea217c79a4175805e47ecb2a87590eca4fe40b58f471e3605d40584163802e017400080311e864de479c412780b2005c02e800100625b7c09380630792047c09fc05d01d200c4008805b192a26cc17481ea824f00bc8f587590eae1d943eb93f920a2049cbb0906b05e629043db80950406058a02cc05d000247d43b3916723d6005a018c0110a5614cc00b805d0002141c02c80e12f4a3c4402e80010022141c02c800f0062005c07097a526f214cc784813f1e25000e131800281df03bc001417983ca000a0bbc34d000505d61e2800282c7058c00141098212000a0b9c2e1000505c64ae800282df2304001416d91ae000a0b3c5e50005057e13c800282bb4c5c001414b8296000a0adc23b0005054e43d800282a314c400140cd819a000a0a7d5ef000505369098002827f21b4001413dafd2000a09ad7350005047ea5b8002821b344c00141039916000a080cce5000503fe652800281e7463400140e3a322000a062c1dd0005030690a8002817f466c00140bda396000a05cd1a1000502be0578002815702ac001406180c2000a02fc05f000502ce1188002815b08e400140a9846a000a02bc0570005029e0a88002814702b4001406380c6000a02cc03108f2016c01884790202000c1ea805901465cd4bec801700ba000401a8df727ae) (ReplayFast.packedGroup 6 0x37bc07080170022392c05680b1076e0ae422e84691c0e391c09d84e5277a390c03380f31c921d0408c80ef03b200dc06e892f070a26ea024c2b900223cac0268049008600bc008801700a6021c8fa8f2e810f013402480110086005c3b587690f3e1e24043811d01c25d84b28813701863dfc7bb820f032a08b407940c3a3123c5a043d4bb0085014e088969b2a2501360088ef480930edc01a801100a604e476d804901ae3eda024c043002e00447dd91970ece459c3b187d721521dac3cf8fbf197e32ecacd84631f665a9c7dc81d9245e18048c5825504b6037c0728049001601341a4874d026e03f43e280f705da0de2029c0350022010c074805301860edc8a18087133613c427a8f50810f0edc06180430022014c01a808705720194a538ff4810f00d400883b72286030c021805301d2005c0438465207a032c81f408789b60edc06184a7010e1b24066c2b91ea1021e0218011006a450c00b90172e8a1da43c482b9010d030e1db80c2819717dc4cf40c3806a00448a184e50086004402980e901863cca064c0b101aa461a061c4f51335021e0088ef50086004477091e91e5502060218033036e4a143ac87cd01f237ea03dc0110086005cb6f89551dea01d6066802c8077005c1079658806f032c5e24029802237d2011c67f01ba031200bd5e30572008c00b8081018600a433e864d0b8500a6064804301020e0400b80510022008c082803703b200a40f89044806f03241fc80170022010c49e81010102008c01b8381020a3d44061834b007602bc43f80870bde01ec2a3816c807701d401d4087a9ba145c251403b814600ec04340c9806e02041fb834b0702010c074804301c22762061c0370102005c011828d0316030c1fb88c300860e042e190df10363c9402b97af0989030e0218081051a062c148803706960e0400b80231186170c1db815721be015c40d8f512f5e021e56a8ad909662a4a040c02309ea020439f85ab27fa042c1bd83b702320542040c4f507f2010c0118017002202042e1864d0162150c23384ff0d020a4421b807b1279020627a8c3d0072231405840178046170c00b86670a3e044a01bc023002200d40218def03e23e9c07a88c30b860edc7cb85071db60b740d54023860e1b2c362801107f20e040118037002e049c0808301015e0ae44394037860e1b141fc80390cce55cc2c5818680470c1c1fc80390d961b1405880230b8200dc33397cb0b1651ea01bc0230b821b1405884651ea2126424a846b08ce0c1c021838107f200d401c80110d96005c080893d020648e49a3855b077615640b0803700ae039c1698291018500de01b949d19e5008e05884650d8a0c1c1c083f900221b2c2e28087002e020401140878b225f2a040c3070d961b141808879006a1b14365830101021b2c36286b914d2313c058947f08d64c9a040c6c51ea202c40518467092a2a748468418807707040734017810e0fe401a95cb29de0e0401c82bf09fa00ec00883070162206c2e385c30926123c7a882030a52147c40180c9002e313cbb08080810f021c01c811709ea1b1461e8187830e098208bc3f7070200e40088087006a061c08b810504c234340f88c4e822f021c01c8187022e0a4c13041878a3e4d1a08bc03b00720ae497b80b1054a188c24a8bc51691021e3358087022700e413040878b0e163c31686270aa615442e282b90b864b7c37982030572004401d80b1076e0c1c1c08435093200d443c8f511e4a005c01b811d0226384201bca710146222200bce231f7e3fa400b8fca805b035c0168fd9006e03d4b2183bc806f061c0168fd9076e3b6c78e81170cc23e7415a8fd700765a849788fc2805b00dc1db802c806f03d40c38037010e3f6cb4b8fd70086465c006876308ba589cb508fc2830f13c477d40cd838e1dac41680f50bee585434e85a328c610343b183892c7a061c76d84f52b8e3c0c0668ef2831b010c06b81c70ec61f5c0c68fd31f9a006c0c7d59b1f81063602180d7038e1d8cae583cf1df606263eb959b1ded061e01b8087071200341f8938a830b37bc07a81848093076486d918b045a0124057401787e2005a0c2d4631bdd060eb748f41079e566cb40417fadd621020bad4972ce61d8c836962f20a505b60fd8201043e05b20aed2ab038d00e60ba82b9051600e402183f9006a187c008815d0d0227fc2c883cf02fe061c0c18184830f09ac1348267040607e40d780ab008e0bc20c2ccfb186e5d8467b41838066060c61f92851871060e01994970ece459c0db8c8282ff32f46668c2d19860fac0bcc0f5002d05760088175007200d40218179051618ac14a826b04d205fc1bd86c902ba01f20bfc011007200d40218179052a09ac134815d25a105e61458299178a18ac30f82950c621bdc33f838310f205e466d8f51189a2d2407084e5081a28144ed817b849e518a01cc04318de00440ba84f5052a13c431586f702f200cc1458299178a0e0c30f867f2eba038401c8f51250a34641fb811e80730fdc01c417985160a645e282950706187c33f8cbd1a1603841bb89e113ba1c1c4ef4175802200d46148c6f19125b4463d41738c0647c20b1cf991f2e3e6cb388f9c82930bbc1b040cf819e0b3c5e2413d827a2e420a0c05b023504fe9218fb2825b1634096408b90ae04fc0458b58827f091c1248ad2827b)))) (q (q (ReplayFast.packedGroup 6 0x640028037025200c4005801d0066043c00b942d0ece1da47ad8eef22ce1e248f480471ea2006c23284f1001a3d7201bc00b0086007400c8005021e0d2c01b942d0ed21e24a5d91b3019900de018800b0086007400c8033006a035c01b804909de0f3c49840378016007401a8381002e00f401b8dfe807b007470140378c0605cc0e840318016007400b8037070200f401a80311cde035c7398173044e399a018c00b0086007401e8019000a043c018403d8016010c00c8005021e00f401fc0e1068500f60058043003a0064002810f002e0384917803503021d740208e76806f010c00c8005021e004400b812b006e076402c8073030200ec3ac4037800a04ac0058043003a00640878dfd006350b43b480411ead00760218019003a00d40058005021e004401b96a7007a060401f81290d9251bc6fe8ee9081a50b49bd876900623d2a01fc00b0086006401e801d030200dcb53803f06e23c7a01fc0190016010c002810f007e50b43b48789007a0ae401b96a7003a06048d98f4a807f010c00c803d003a060401b96a7006a37f201ec0372d4e010c00e803500320014087801700761d649178f52806f002c0218035003200cc002810f002e00dc01d8759036e3cea01dc765285a37fa01bc00b00860064002810f006e00ec01e942d0ed21e2415c8f371e320dc48d9403d807600d46fb403b8016010c002810f003200d401981b7250a1d643b2942d01ae37ea01bc00b008600140878019006a00cc3648037036e4a143ac87650f9a50b41cc96b71bf500de36480050252002c021810f003200d47718df72972083c3b481c30f1247a479b401d807a002a00cc01d000a004400c812b1be900660058043003a00140878011002e00dc01a8e4b0696038400880d71c6e393c723801902621a8c724878b0f0a202c3eb87e52b36393400d8e42806f002c02180e1003a00140878011002e00b401a80d71c6e391c1b891b300321e1472487d72d4e566c721402d80223cba00ec011002e00747974023841e0ada00ec04323ea1da43c4876722ce00bc0058005021e00440db94bb23da3c9c79996a71e59002e0088ef5007e004c00595af00ea3c0400d8efc8017002c009c0351bdd002e0218033000a043c047802d03121d8a002c3b7008603a4011800b006a005c033806300ca00ec03680051dda038477785f5065500160368017006a002c03380630076019402180e90046007401b8111000a085c15c801312aa083c4c94013a9721d8c08885a300263d442fa80e1133d001601b806d003a52e43b487890ed620b40888017006a002c03380630076019402180e900460c2c1c08005069626541ad971512a901b600b80350016019c031806d007702b40a7803a80db00dc00e802300ea3c02032c067001600d4b53806509ea008c00e80370086083cc1c94630ed61d9c206882d0f9e12ac86a869d28aa3d52033c0230016007401b80350086083cc1c876b0ece1da441691670f12019c27a946300ca103491084ab0d3a51544aa8f012932450482d91e91f01019e00e8023006e010cc1c87690f121d9c3e79167001600cc0238067009e52641cc840d244205dcabc807a80cf5bcca5d8ef6808f0d6ca4c8f3e8077032405740238046011c08f80950075011e01183cf07ee00fc02180172dbe007401b8f5323da0d0c3ac975b2df900fe00b8efe8077010c00b96df01d2008c00e811f132e3254b3f96412a8a3d92011c043006e00cc00b8023009e00ec3ac9202807700dc00e80430066005c3b287cd038e0e642069221250a3d32011c0171e75002e01b801d0086005c011803b079e002c01f92f10142529a01fc00b002e3c42005c043004600ec1fb801d006e11e410791970e9e518c3b5840d105a4884255869d28aa002c7d1818d00a5002e01183f7003a00dc021803b079e083ca31840d094a11ac91091970ece459c3a780332af206dc0058ffd29aa3da201dc01d006e010c00b97af0076525cbe687672a623e3201dc03b003900ae2a9813480470fe401f80370046010c02b801700220e14bd789b315b603847c6402389e213d4029801d006a00e4008804300ce02c41db830700da008c1488293051a02640238f7300fa036433b82cd28fe00ac055808a80fb3c541ad94a680a7014c05e402381ba008c19d406d85420a8c147829b01660482033c01b00ce00dc00e8017006a38fca4b876b106e08ac27a838109e2047c05883b708d2119c28b843701e60a4411692b704fa292c17b8cad02463dd2033c135023e13d427880350022010c02382fd01620c1c2338517086e03cc55181f703e60d12024c4ef09ca572c7a8401d81ae010c01a8def01c200dc00b80e90092019c1db80811bf613944c6899b13ce00748a08b991bee17cc1e78cf280cf13d41fb838106962762024c3b7008603a406b80351bde038401b8011002e02046fd84e5131a01240a780bd00a613d43648a090956024c94d8a011c5e16bc00d8e5680a721fc88c80b88093010c01a8def01c203a400b80d71bf613944c6804909fa5dec03383f7132e014c4f740679336282c029c6e1228101260218037006a03a46f780e101ae37ec272808102de00e400884f50d9212ac0cb807d094e024c327806c806f035c00b80350022012472580371c9a17dc0218def01c2391c27280e9131900de02180350092) (ReplayFast.packedGroup 6 0xccc18e80848033222419e83290109005e33482a701ba0d7c444400d80160034193803500021bf408480ad017a009401080810061003601a8001010a0b6c00e400980322c6c59b87211669001e2e280b7014a01e2000c043000a1bf406b80fb000a002c02486cd0d7600040048017006a004406b86fd07ee001c03980b5001a074c0b18377023601a45b28aa315fe0272034c00503a617f412681751ff100361fb800b15e65b1c57c95750e0e2bd2003c00507ee0044bd7800d0c0a17f47878fe120e6001c821400d801a002a024c005006a0044004800100161bf4bba806d009201a41fb836f0c96049c19981650fde15844bd8afb1e1e4f6c1038e6e80d3001437e804900da002c025800101ae01a44b4811e8093001403686fd0022002cbba800900020dbc325859b0092049c1e781650acd012600280010012035c03e86fd0022002cbba807506de192c2cd804900da1bf42b3816500fd0126031804900ff02d4076407d800a1bf4008800b2eea0dbc325859b00da012c148828f0ace10dc08f407b800a00d40978aeb14f901d6002800b0dfa0fdc0a485a080e700e41e780732d41005e37e866b0cce040c00b81270b3e5ebc03a88a080931bf4024406d800a002c37e851a80d301d448b4049a26e427c057401f800a0122004c00500161bf401a868f2eee13ec00f80010012012619e8aeb1111002637e800b22120a6c89980e30cd20a7414a828d00420302000c00b0dfa0024899910901c60a6c14680dd0001002603682cb059a073402180570092002437e82930516049c00586bb0d9a0fe4039806900f617f415d407b806a0044005869d00f63f2481695f51cb101ee093803500f637bc1bb8b5901362d7a03dc011008601ec9bc8fbc80f705649214069800a1bf4149828b024e002c35d86cd07f201cc01a8011008601a48028e63206e4bc48294073800a00ac08f8a8d0c6501a609385fd118d0026002803500220734039822d00d2406400485fd04aa1e6c3b2916100f640d4a4b8e6080f7025c0054009800a00d480c801100161a7483a90051cc640dc301800880d300d4021806900f6180c03e8def21ba3e8a03ec03500224a2c7268e330a26137a03dc0431fca39d4806837727f6081c4914069806a00442fe806900f60ddc12c879b0eca4fec71880071c9501ee01a8def01a63e82034c0350022002c34e85a300d237bc07a827101a101a60028011006a17f4005869d06ee4a2c12c879b22c259f4034891080e7001400586fd0096012403682cd024e0a3c021805700e621e41b7861b0ace047c0f680f280e7001437e801100165dd4093859880db010c06e81bf0382002c0fd83270401012637e82c502ca0374021400b8dfa012400b81650702002c1628aa30c76010c03680dc80e304dc05c404980fa00d40388043002201fc0398e4b0066002c0e680491cae013cb64407380f60ddc039407f80f60ddc075807080fb01c40218a3f00f7010c02480350022002c0e68def01ea465c3b39167027e01c4021803502ba37ba038c0050086012401a800b039a01c46f780f5261a3f02024c04300161bf4031807b103601940ad818b00920412032c4fd01c6019203dc12d21c604d2038c00b0dfa0ddc03890e3000a010c1bb8073006a004409e8b5902e617f483a807b040602fc80c407380161bf40388c8f0b8501c608283f723de2d743898b5a80cf0a6c14680e6808f0a6c14680dc80170014005804710361bf403382f909ed019e0058105008f035c023404987ee130c08f4047808e1bf4af08380808f011c37e83810092053401080708093012430185fd1eb1012600286fd0df2002c27b80b508dd011e023804900160fdc08340498dfa131c43f40478dfa44dc163800b008e019c03986fd06ba01f438c87030e2a01245ef407d814611445a3824717b901ce0518073168a091c5e54073814601cc5a182470d5101ce389846f0e26197c37e9137057a0b1c03382a906ba028c1c082e7169e2d0412f823f03722cb418c8b5503160d3cabd84cf0f46031c5dd406780ce282450387131409019e0338a1b0e3e2862033c7190e2a285a023c6fd06ba002c023804980fe02c2005c6fd00e6002c1648049213e0d6405780210401002e37e80d700e601f4033800a80fb446405c942880e7035c03386fd00e621fc0054073859244da036c17d042e0302005c0730015019e00286fd00ce43b40364067800a0fdc01a86fd010e170c27b808b00920be403e80670e361c3c5d6408ba6220a6c14680a9014e05c433f80af018a00849b88236810f001437e973f00db13dc17c807d00da019a040c15b00fe02ba03ec00b07ee019c5d28705174d01ee0029051206a39844498fd080eb010c01a80110c0a17f478790431ce24bc483040738e1a03c2036c71b04a21c3c586406787ee47bc5ae870116bd01960c582eb0de901261648382808f22744404041800a02d437e84f71e3a3edc352841316d24abc5b0403d800a2cac78e403b800a004437e8ecb06960dcc7d58413030900de00286170c421b4a018c005021e0b7a00ec00515d5006658c88c8802f0a4c14f83828017002c078871d0e222f82006cb0715e61c44371400b81e22dd43818b72800b010c002803701d204ac0058019021e005c070800d09de52ec4c687870c0600ea006c005006e04ac00e8e030086)) (q (ReplayFast.packedGroup 6 0x1e7c3c4805f005e007411680f30072000408e80e100d1004601a8007004e00f4031800300b2008c8fa820f00821dac1e7801b005620b43cf8135023e014c01f85570bee5154007805f005a00bc34e8507003e0734116824b0b4203cc03280cf0072019c02e80e102a9001e0018007006a00fc3f38058800f000c0038011006a013c06b80492d4a47d2008c00701ae011a003c035000e0fac00881791bdd0046bea8007800600d446f8058800700640018051002e001a006c0110019002600491ee804700240114039807201aa002c0052dd101b60048a3880d300240b340678022001405d40658072052a031c0050219018601c95d480bf0024aa0405d800a04ca000c0011e49016e0028fd280b300140088e4480af00140008e6480ab0004002907880a700140089036809b00040028fd4809700447db4049800a3972023c0051f99011600880011f7d01060028011206500fe00280111f6900f60088005000240e201dc0051e6900de0028f46806700447de403180223ee2017c00904ad00b6004825a805300447d94027800a004481240258002001482a4021800a3f0200fc011000a3fca00ec0050002401a005c0051cbd001e0288dee8007000400280110032002c00f810d000e40e48128fb5000640cc8f687590eca05ac00e40038002004401c800520720f3c01594db023e02c4010840500061a5423b4007802200140468007004a0004002816901c204347a48039000a609cbe88f0f1fda04741a1402580020014070810d02d224b47fd9007079e00acb5094db0042136c80091251ed5008601c80b125fe11cc2948212803f0e1c004801114723bd2005c00b26f20044005815d1de9002e0088005075e007c7da80d7038e5a74005401f803200040088005005e06dc3ac876502d6007c80998272071007e0008005005e06dc3ac87cd0eca525ca16839b040631cc28394d31e9100660028019005a05fc0224019808a0014b778efe802b001408d8dee801b001472281811cc10026002805b000a002402180e90022108400c8033002a15a401a801f001a0084b75820f01221d8c3b387d722ce0384b68818323d609444f4402180120384074817b13ed007e002811a801b006400496d1002a0024021800d06e203840028f1b082e529c785401db04e404a00cc0090022006400683711e5e0044c138f168033002402180150032007400d83cf026a152400f8005041e00bc048876b106e004402d8027026e03cc1168f312f2a3caa00fc005003a00541e7801b0086007c00890370bee53e200ec019041e010c01780910ece459c00f8011003a01ba00fc04301c2002200ec04f1e4d006601a8028802b00d40048015002f00140a04015800a005c0088f29008600bc00c8009002a4fe200cc01700223cb200bc0050012005c00c96d11e85006601a8dfd002f00d40048043001a0dc400c8017304e37ca00cc005008600d400480110032045402c8342803300140048043006a003401f9827068d005e6ff85df030100563b3916723d90036000800d006a380a006c005000200540028001001a00249db8f48802b016c7a8400d80020044799400b800a063c7e64009800a013401a8011000f01dc0c2400180020024046803b0012000406b800700163c74006847f0029003637e8001000e035c005838100220102005c007001a1da486680090016000434e965b05023bca003c00501ae00040218009000e3c747e6811d028a05aa003c00501ae002c00086fd05de1b5c325912d0702229c0038017003244cc09388e280331bf406b8052800f0014000800b0012010c003808d0d3a3f3c80f80db041605ac3b587690f7a202c3c483130fca1efc168807120e5005e002800901ae002c00086fd05de1b5c325912d0702006c1e791330b422d7c0e581cd1fa6408c28e820b013e2c62006c009008600bc008808d232e4fe40928138800f00142b4800b0dfa0004453804303b20e041778605225a1b5c3258007001a049c5b68ad710fa424c8a282230162018c0404007800a000437e800b00860024017808d0d3a0d2c1b980d71e3a00f47d5845f000e53a2006c0010dfa18141c08b588013001401a81411bdd001e00283468003000410b8005000e000400586fd0012195c0064009800a005c00480070002002c37e941f0286053c1b08019003a10a403d401d800a035c0d1401980161bf489980e32211005e00280070002002c37e8653001b050c3694009800a001c03686fd001600dc0258001065e0ccc008803902ca2a8c004800d02be2cc2006d41f035e21ac057400980160c741998001014646d2003c0010016227c0008225000e14b42e24007800e0004112800b0dfa02c400b81a711360014005845d001a010c01c869d0012049c43c84db0106017407a88e106ee3484839846d039641a200bc64500010036021803900161bf4334913322120194033893f238d001e0028001044a002c37e86470162171401c946108da015441f84f702a624e2000c007017a0002003c001015a0014334800d006a00e400880010086002c37e80190162020402f8061003a57141468017067a001c097401d8bda1b34058803905e6217427f85510b8a051c02b801e8033001400680350086002c37e808900320dfc0239409003a0be43d9401d800a0ca407f812e80330004005800d0032) (q (ReplayFast.packedGroup 3 0x160008003000a001c00d80351bde47d410787670f9e002c00483310089002e00092790065001e01a8007000a00040018def29c200c2003c0050006008c0094005800a00d400b400580da000601a8001000616a4002800b1bde03840064005802200040018023041e0014a314001800200d40018007001e00846f7801b041e002402d400f801e001c01d400f8036000401a8003006e005c10780098006168c2fb83cf026a155c08f91f5001e5fcc3b585070d3a1e7c016802f039a08b412580f300c20dac1ae80090e89000601a800700c6000c012804d00ae0f3c015801b23ea083c09a811f00aa1dac3b485570bee) (ReplayFast.packedGroup 1 0x2180d7006a005400280010006083c036967300520004036800323ea1d8c3eb959b0095)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34373 : (runProg 6 (evenMask 217) (s34373,get4 s34373 0) p34373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h80 h85 h102 h103 h104 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,Z7552,(R u1 Z3 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5036,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u121 Z2096 121),Z5985,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u24 Z2872 24),(R (R Z6915 u10 10) u74 74),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u72 Z185 72),Z4104,Z7848,(R u72 Z185 72)⟩,⟨(R Z1356 u74 74),Z5180,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2345,(R (R Z6197 u10 10) u74 74),Z2345,Z2345⟩,⟨(R Z3102 u108 108),(R (R Z7042 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z654,Z4424,Z654,Z654⟩,⟨Z1513,(R Z5408 u120 120),Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z6556,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,(R (R (R Z7200 u10 10) u74 74) u80 80),Z3266,Z3266⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4704,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5760 u36 36),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2670 u36 36),(R Z6779 u80 80),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3449,Z7368,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,Z7720,(R u65 Z26 65)⟩,⟨(R u85 Z1131 85),(R Z5063 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6023,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2935 121),(R Z6943 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4180,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1390 91),(R Z5218 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R (R Z6230 u10 10) u74 74),Z2374,Z2374⟩,⟨Z3172,(R Z7077 u80 80),Z3172,Z3172⟩⟩,⟨⟨Z687,Z4504,Z687,Z687⟩,⟨Z1532,(R Z5472 u36 36),Z1532,Z1532⟩,⟨Z2570,Z6660,Z2570,Z2570⟩,⟨Z3282,(R (R Z7245 u10 10) u74 74),Z3282,Z3282⟩⟩,⟨⟨Z921,Z4918,Z921,Z921⟩,⟨Z1753,(R Z5782 u36 36),Z1753,Z1753⟩,⟨(R Z2699 u120 120),Z6830,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3551,(R Z7408 u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,Z7763,(R u65 Z67 65)⟩,⟨(R u24 Z1203 24),Z5086,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2226 44),Z6086,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2952 57),Z6990,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4276 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R Z5299 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,(R Z6312 u80 80),Z2411,Z2411⟩,⟨Z3196,Z7134,Z3196,Z3196⟩⟩,⟨⟨Z733,(R Z4572 u36 36),Z733,Z733⟩,⟨Z1548,(R Z5568 u120 120),Z1548,Z1548⟩,⟨Z2590,Z6729,Z2590,Z2590⟩,⟨(R Z3312 u120 120),(R (R Z7278 u10 10) u74 74),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u91 Z967 91),Z4949,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),(R Z5832 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2797,Z6855,Z2797,Z2797⟩,⟨Z3614,(R Z7455 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7792,(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5145,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6150,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7024,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4336,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 Z1487 85),(R Z5379 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2439,Z6362,Z2439,Z2439⟩,⟨Z3219,(R (R Z7178 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z781,Z4640,Z781,Z781⟩,⟨(R u91 Z1590 91),Z5718,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R (R Z6754 u10 10) u74 74),Z2642,Z2642⟩,⟨Z3359,(R Z7297 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z1030,Z5011,Z1030,Z1030⟩,⟨(R u37 Z1880 37),(R Z5871 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2829,(R (R Z6884 u10 10) u74 74),Z2829,Z2829⟩,⟨Z3651,(R Z7484 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,Z7558,(R u1 Z7 1)⟩,⟨(R u24 Z1108 24),Z5040,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u121 Z2109 121),Z5996,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),Z6923,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4128,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1377 27),(R Z5187 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R (R Z6210 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3110 57),(R (R Z7048 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4444,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1517,Z5415,Z1517,Z1517⟩,⟨Z2547,Z6564,Z2547,Z2547⟩,⟨Z3270,(R (R Z7206 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z896,(R Z4720 u120 120),Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5765 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2677,(R Z6787 u80 80),Z2677,Z2677⟩,⟨Z3472,Z7385,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3813,Z7737,(R u65 Z33 65)⟩,⟨Z1141,(R Z5069 u120 120),Z1141,Z1141⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6034 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2940 121),Z6950,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z326,Z4212,Z326,Z326⟩,⟨Z1394,Z5247,Z1394,Z1394⟩,⟨(R Z2380 u102 102),Z6238,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3179,Z7085,Z3179,Z3179⟩⟩,⟨⟨Z707,Z4524,Z707,Z707⟩,⟨Z1536,(R Z5484 u120 120),Z1536,Z1536⟩,⟨Z2578,Z6712,Z2578,Z2578⟩,⟨Z3289,(R (R Z7251 u10 10) u74 74),Z3289,Z3289⟩⟩,⟨⟨Z927,Z4930,Z927,Z927⟩,⟨(R Z1760 u102 102),(R Z5786 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2753,Z6837,Z2753,Z2753⟩,⟨Z3569,(R Z7435 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7767,Z88⟩,⟨(R u24 Z1210 24),Z5091,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2233 44),Z6094,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2956 57),Z6997,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4292,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z5326,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R Z6327 u80 80),Z2420,Z2420⟩,⟨Z3200,Z7141,Z3200,Z3200⟩⟩,⟨⟨Z761,(R Z4588 u36 36),Z761,Z761⟩,⟨(R u27 Z1558 27),Z5587,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z6734,Z2594,Z2594⟩,⟨(R Z3316 u120 120),(R (R Z7282 u10 10) u74 74),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u91 Z980 91),Z4959,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 Z1845 104),(R Z5847 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2804 u102 102) u117 117),Z6872,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3620,(R Z7459 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z7833,Z139⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5156 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),Z6168,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7028,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z4356 u120 120),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1501,Z5387,Z1501,Z1501⟩,⟨(R u44 Z2447 44),Z6398,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3234,(R (R Z7184 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z789,Z4656,Z789,Z789⟩,⟨(R u91 Z1597 91),Z5736,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R (R Z6760 u10 10) u74 74),Z2647,Z2647⟩,⟨Z3376,Z7311,Z3376,Z3376⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5017 u36 36) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),Z5954,(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),Z6896,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,⟨Z3666,(R Z7488 u80 80),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7566,(R u1 Z15 1)⟩,⟨Z1112,Z5044,Z1112,Z1112⟩,⟨(R u44 Z2119 44),Z6010,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2926 57),Z6931,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4148,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z5194,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R (R Z6218 u10 10) u74 74),Z2358,Z2358⟩,⟨(R u121 Z3137 121),(R (R Z7052 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z673,Z4460,Z673,Z673⟩,⟨Z1522,Z5432,Z1522,Z1522⟩,⟨Z2558,Z6579,Z2558,Z2558⟩,⟨Z3274,(R (R Z7212 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨Z905,Z4904,Z905,Z905⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5772 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2687,(R Z6792 u80 80),Z2687,Z2687⟩,⟨Z3495,Z7396,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7754,(R u1 Z38 1)⟩,⟨(R u85 Z1186 85),Z5074,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4240 u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1398 27),Z5266,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R Z6293 u80 80),Z2389,Z2389⟩,⟨Z3184,Z7094,Z3184,Z3184⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4540 u120 120),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1540,Z5493,Z1540,Z1540⟩,⟨Z2582,Z6717,Z2582,Z2582⟩,⟨Z3296,(R (R Z7255 u10 10) u74 74),Z3296,Z3296⟩⟩,⟨⟨Z932,Z4941,Z932,Z932⟩,⟨(R Z1786 u36 36),Z5793,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2766,Z6844,Z2766,Z2766⟩,⟨Z3577,(R Z7442 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,Z7784,(R u1 Z99 1)⟩,⟨(R u24 Z1219 24),Z5106,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u44 Z2242 44),(R (R Z6101 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),Z7003,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1447,(R Z5359 u120 120),Z1447,Z1447⟩,⟨(R Z2429 u103 103),(R Z6334 u80 80),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3204,Z7162,Z3204,Z3204⟩⟩,⟨⟨Z770,Z4604,Z770,Z770⟩,⟨(R u27 Z1565 27),(R (R Z5668 u36 36) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z6742,Z2621,Z2621⟩,⟨Z3326,(R (R Z7286 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u24 Z1000 24),Z4972,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 Z1851 104),Z5851,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2811,Z6876,Z2811,Z2811⟩,⟨Z3637,(R Z7476 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4056,Z7837,(R (R Z164 u8 8) u36 36)⟩,⟨Z1329,Z5165,Z1329,Z1329⟩,⟨(R u101 Z2317 101),(R (R (R Z6175 u10 10) u74 74) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3069 44),Z7032,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4372,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1505,Z5397,Z1505,Z1505⟩,⟨(R u104 Z2463 104),Z6510,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3246,(R (R (R Z7188 u10 10) u74 74) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z799 u8 8),Z4672,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u24 Z1620 24),(R Z5747 u120 120),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2652,(R Z6764 u80 80),Z2652,Z2652⟩,⟨Z3384,Z7343,Z3384,Z3384⟩⟩,⟨⟨(R Z1041 u88 88),Z5021,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1972 37),(R (R Z5962 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z6903 u10 10) u74 74),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,⟨Z3719,Z7522,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7696,(R u65 Z21 65)⟩,⟨(R u85 Z1127 85),(R Z5052 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2142 u10 10),Z6016,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2931 121),(R Z6937 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z285 72),Z4164,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1385 91),(R Z5204 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,(R (R Z6224 u10 10) u74 74),Z2365,Z2365⟩,⟨(R u121 Z3150 121),(R Z7071 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,(R Z4476 u36 36),Z680,Z680⟩,⟨Z1528,Z5461,Z1528,Z1528⟩,⟨Z2564,Z6598,Z2564,Z2564⟩,⟨Z3278,(R (R Z7239 u10 10) u74 74),Z3278,Z3278⟩⟩,⟨⟨Z910,Z4912,Z910,Z910⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5776 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2694 u120 120),Z6801,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3545,(R Z7402 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z7758,(R u1 Z45 1)⟩,⟨(R u85 Z1190 85),Z5082,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2220 u108 108),Z6066,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z6983,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4256,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1403 27),(R Z5276 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R Z6308 u80 80),Z2404,Z2404⟩,⟨Z3192,Z7124,Z3192,Z3192⟩⟩,⟨⟨Z726,(R Z4556 u36 36),Z726,Z726⟩,⟨Z1544,(R Z5532 u36 36),Z1544,Z1544⟩,⟨Z2586,Z6725,Z2586,Z2586⟩,⟨Z3303,(R (R Z7261 u10 10) u74 74),Z3303,Z3303⟩⟩,⟨⟨(R u27 Z941 27),Z4945,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,Z5805,Z1791,Z1791⟩,⟨(R Z2776 u38 38),Z6851,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3599,(R Z7449 u80 80),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7788,(R u65 Z116 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5127,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6126,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7007,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4320,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1475 85),Z5372,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2434 u103 103),(R Z6340 u80 80),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3208,Z7171,Z3208,Z3208⟩⟩,⟨⟨(R Z774 u80 80),Z4624,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1580 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,(R (R Z6748 u10 10) u74 74),Z2632,Z2632⟩,⟨Z3352,(R (R Z7290 u10 10) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z1008 24),(R Z5002 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,(R Z5857 u120 120),Z1860,Z1860⟩,⟨Z2821,Z6880,Z2821,Z2821⟩,⟨Z3644,(R Z7480 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z175,Z4088,Z7842,Z175⟩,⟨Z1348,(R Z5174 u120 120),Z1348,Z1348⟩,⟨Z2329,(R (R Z6193 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3096,Z7036,Z3096,Z3096⟩⟩,⟨⟨Z642,Z4404,Z642,Z642⟩,⟨Z1509,Z5402,Z1509,Z1509⟩,⟨(R u57 Z2490 57),Z6536,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R (R (R Z7196 u10 10) u74 74) u80 80),Z3262,Z3262⟩⟩,⟨⟨Z830,Z4688,Z830,Z830⟩,⟨Z1629,Z5751,Z1629,Z1629⟩,⟨Z2660,Z6770,Z2660,Z2660⟩,⟨Z3390,Z7356,Z3390,Z3390⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5026,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R Z5970 u80 80),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,⟨Z2864,(R (R Z6911 u10 10) u74 74),Z2864,Z2864⟩,⟨Z3743,Z7529,Z3743,Z3743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,Z7554,(R u1 Z4 1)⟩,⟨Z1095,Z5037,Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z5986,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u24 Z2874 24),(R (R Z6916 u10 10) u74 74),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4108 u120 120),Z7849,(R u72 Z186 72)⟩,⟨(R Z1357 u74 74),Z5181,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2348,(R (R Z6198 u10 10) u74 74),Z2348,Z2348⟩,⟨(R Z3103 u108 108),(R (R Z7043 u10 10) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z660,Z4428,Z660,Z660⟩,⟨Z1514,Z5409,Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z6558,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R (R (R Z7201 u10 10) u74 74) u80 80),Z3267,Z3267⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4708,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5761 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2673 u36 36),(R Z6782 u80 80),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3463,Z7369,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,Z7721,(R u65 Z27 65)⟩,⟨Z1138,Z5064,Z1138,Z1138⟩,⟨(R (R Z2166 u74 74) u108 108),Z6024,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2937 121),(R Z6945 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4184,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1391 91),Z5221,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),(R (R Z6231 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3173,(R Z7078 u80 80),Z3173,Z3173⟩⟩,⟨⟨Z691,Z4512,Z691,Z691⟩,⟨Z1533,Z5474,Z1533,Z1533⟩,⟨Z2573,Z6662,Z2573,Z2573⟩,⟨Z3283,(R (R Z7246 u10 10) u74 74),Z3283,Z3283⟩⟩,⟨⟨Z922,Z4919,Z922,Z922⟩,⟨Z1754,(R (R Z5783 u36 36) u120 120),Z1754,Z1754⟩,⟨(R u37 Z2703 37),Z6833,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,(R Z7409 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,Z7764,(R u65 Z68 65)⟩,⟨(R u24 Z1205 24),Z5087,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u44 Z2227 44),Z6088,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),Z6992,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4280,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1424 91),(R Z5307 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,(R Z6314 u80 80),Z2414,Z2414⟩,⟨Z3197,Z7136,Z3197,Z3197⟩⟩,⟨⟨Z739,(R (R Z4576 u36 36) u120 120),Z739,Z739⟩,⟨Z1549,Z5569,Z1549,Z1549⟩,⟨Z2591,Z6730,Z2591,Z2591⟩,⟨Z3313,(R (R Z7279 u10 10) u74 74),Z3313,Z3313⟩⟩,⟨⟨(R u91 Z970 91),Z4951,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u103 103),(R Z5834 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),Z6869,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨Z3615,(R Z7456 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,Z7793,(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5147,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2291 37),Z6154,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7025,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u44 Z584 44),Z4344,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u85 Z1493 85),(R Z5381 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2441 44),Z6364,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3220,(R (R Z7179 u10 10) u74 74),Z3220,Z3220⟩⟩,⟨⟨Z783,Z4644,Z783,Z783⟩,⟨(R u91 Z1591 91),(R Z5728 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R (R Z6755 u10 10) u74 74),Z2644,Z2644⟩,⟨Z3372,(R Z7303 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z1031,(R Z5012 u36 36),Z1031,Z1031⟩,⟨(R u37 Z1885 37),Z5872,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2830,Z6887,Z2830,Z2830⟩,⟨Z3661,(R Z7485 u80 80),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7559,(R u1 Z9 1)⟩,⟨(R u24 Z1109 24),Z5041,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2112,Z6005,Z2112,Z2112⟩,⟨(R u57 Z2916 57),Z6927,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4136,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1378 91),(R Z5188 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),(R (R Z6213 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7049 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4448,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨Z2553,Z6566,Z2553,Z2553⟩,⟨Z3271,(R (R Z7209 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5767 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2681,(R Z6788 u80 80),Z2681,Z2681⟩,⟨Z3473,Z7387,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3814,Z7738,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1147 u88 88),Z5070,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,(R (R Z6036 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z6953,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4216 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1395 27),Z5260,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2381 u102 102),Z6240,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3180,Z7086,Z3180,Z3180⟩⟩,⟨⟨Z717,Z4528,Z717,Z717⟩,⟨Z1537,Z5487,Z1537,Z1537⟩,⟨Z2579,(R (R Z6714 u10 10) u74 74),Z2579,Z2579⟩,⟨Z3291,(R (R Z7252 u10 10) u74 74),Z3291,Z3291⟩⟩,⟨⟨Z929,(R Z4933 u120 120),Z929,Z929⟩,⟨(R Z1761 u102 102),(R Z5787 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,Z6839,Z2755,Z2755⟩,⟨Z3570,(R Z7438 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,Z7768,(R u1 Z89 1)⟩,⟨(R u24 Z1212 24),(R Z5092 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2235 44),Z6096,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),Z6998,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4296,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),(R Z5330 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R Z6328 u80 80),Z2421,Z2421⟩,⟨Z3201,Z7144,Z3201,Z3201⟩⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨(R u27 Z1559 27),(R (R Z5613 u36 36) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2600,Z6737,Z2600,Z2600⟩,⟨Z3317,(R (R Z7283 u10 10) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z982 91),Z4961,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1847,(R Z5848 u120 120),Z1847,Z1847⟩,⟨(R (R Z2805 u102 102) u120 120),Z6873,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3632,(R Z7460 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3890,Z7834,Z141⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5158,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6169 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7029,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4360,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1502,Z5388,Z1502,Z1502⟩,⟨(R u44 Z2448 44),Z6400,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3239,(R (R Z7185 u10 10) u74 74),Z3239,Z3239⟩⟩,⟨⟨Z793,(R Z4660 u120 120),Z793,Z793⟩,⟨(R u91 Z1598 91),Z5737,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,(R (R Z6761 u10 10) u74 74),Z2648,Z2648⟩,⟨Z3378,Z7314,Z3378,Z3378⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5018 u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1969 37),Z5956,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2854 u117 117) u120 120),Z6897,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,⟨Z3668,Z7512,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,Z7691,(R u1 Z16 1)⟩,⟨Z1114,(R Z5047 u120 120),Z1114,Z1114⟩,⟨(R u44 Z2128 44),Z6011,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2927 57),(R Z6932 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4152 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z5197,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2359,(R (R Z6220 u10 10) u74 74),Z2359,Z2359⟩,⟨(R u121 Z3138 121),Z7058,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z674,Z4464,Z674,Z674⟩,⟨Z1524,Z5443,Z1524,Z1524⟩,⟨Z2560,Z6580,Z2560,Z2560⟩,⟨Z3275,(R (R Z7213 u10 10) u74 74),Z3275,Z3275⟩⟩,⟨⟨Z906,Z4906,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5773 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2688,Z6795,Z2688,Z2688⟩,⟨Z3496,Z7397,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,Z7755,(R u1 Z39 1)⟩,⟨(R u85 Z1187 85),Z5077,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2211,Z6048,Z2211,Z2211⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4248,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1399 27),Z5267,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R Z6295 u80 80),Z2392,Z2392⟩,⟨Z3186,Z7118,Z3186,Z3186⟩⟩,⟨⟨(R Z721 u80 80),Z4544,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1541,(R Z5503 u120 120),Z1541,Z1541⟩,⟨Z2583,Z6720,Z2583,Z2583⟩,⟨Z3297,(R (R Z7256 u10 10) u74 74),Z3297,Z3297⟩⟩,⟨⟨Z933,(R Z4942 u36 36),Z933,Z933⟩,⟨(R Z1787 u36 36),Z5796,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,Z6845,Z2768,Z2768⟩,⟨Z3589,(R Z7444 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,Z7785,(R u1 Z100 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5111 u120 120),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6102 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2977 121),Z7004,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1469 u21 21),(R Z5363 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2430 u103 103),(R Z6335 u80 80),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3205,Z7163,Z3205,Z3205⟩⟩,⟨⟨(R Z771 u80 80),(R Z4608 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1566 27),(R Z5671 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,Z6744,Z2623,Z2623⟩,⟨Z3339,(R (R Z7287 u10 10) u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4981 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,Z5852,Z1854,Z1854⟩,⟨Z2813,Z6877,Z2813,Z2813⟩,⟨Z3639,(R Z7477 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4064,Z7838,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R Z5168 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2320 101),(R (R Z6177 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3074,Z7033,Z3074,Z3074⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨Z1506,(R Z5399 u120 120),Z1506,Z1506⟩,⟨(R u104 Z2469 104),Z6512,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3258,(R (R (R Z7191 u10 10) u74 74) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u24 Z1621 24),(R Z5748 u120 120),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2654,Z6765,Z2654,Z2654⟩,⟨Z3385,Z7349,Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1069 85),Z5022,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1973 37),(R (R Z5964 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2860,(R (R Z6906 u10 10) u74 74),Z2860,Z2860⟩,⟨Z3727,Z7525,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7699,(R u65 Z22 65)⟩,⟨(R u85 Z1128 85),Z5054,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2148,Z6018,Z2148,Z2148⟩,⟨(R u121 Z2932 121),(R Z6940 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4168,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1387 91),Z5211,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,(R (R Z6226 u10 10) u74 74),Z2367,Z2367⟩,⟨(R Z3155 u117 117),(R Z7072 u80 80),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z681,Z4488,Z681,Z681⟩,⟨Z1529,Z5463,Z1529,Z1529⟩,⟨Z2565,Z6600,Z2565,Z2565⟩,⟨Z3279,(R (R Z7242 u10 10) u74 74),Z3279,Z3279⟩⟩,⟨⟨Z913,Z4914,Z913,Z913⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5778 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2695 u120 120),Z6803,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3546,(R Z7405 u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7759,(R u65 Z62 65)⟩,⟨Z1194,Z5083,Z1194,Z1194⟩,⟨(R Z2221 u108 108),Z6068,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),Z6986,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4264,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1404 27),(R Z5288 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2405,(R Z6309 u80 80),Z2405,Z2405⟩,⟨Z3193,Z7131,Z3193,Z3193⟩⟩,⟨⟨Z728,(R Z4560 u36 36),Z728,Z728⟩,⟨Z1545,(R Z5544 u36 36),Z1545,Z1545⟩,⟨Z2587,Z6726,Z2587,Z2587⟩,⟨Z3306,(R (R Z7262 u10 10) u74 74),Z3306,Z3306⟩⟩,⟨⟨(R u27 Z945 27),Z4946,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R Z5819 u120 120),Z1799,Z1799⟩,⟨(R Z2777 u38 38),Z6852,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3602,(R Z7450 u80 80),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7789,(R u65 Z117 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5140,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6128,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7008,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4324,Z560,Z560⟩,⟨(R u85 Z1481 85),(R Z5376 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2435,(R Z6346 u80 80),Z2435,Z2435⟩,⟨Z3209,(R (R (R Z7173 u10 10) u74 74) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z775 u80 80),Z4628,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1584 91),(R Z5714 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2636,(R (R (R Z6749 u10 10) u74 74) u80 80),Z2636,Z2636⟩,⟨Z3353,(R (R Z7291 u10 10) u74 74),Z3353,Z3353⟩⟩,⟨⟨Z1013,Z5005,Z1013,Z1013⟩,⟨(R u104 Z1863 104),(R Z5863 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2824,Z6881,Z2824,Z2824⟩,⟨Z3645,(R Z7481 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4092,Z7843,(R u72 Z179 72)⟩,⟨Z1351,Z5175,Z1351,Z1351⟩,⟨Z2339,(R (R Z6194 u10 10) u74 74),Z2339,Z2339⟩,⟨(R Z3099 u108 108),(R (R Z7037 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z643,(R Z4408 u120 120),Z643,Z643⟩,⟨Z1510,Z5403,Z1510,Z1510⟩,⟨(R u57 Z2493 57),Z6550,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3263,(R (R (R Z7197 u10 10) u74 74) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z859 65),Z4692,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5752,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2662,Z6773,Z2662,Z2662⟩,⟨Z3441,Z7357,Z3441,Z3441⟩⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5029,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z2064,(R Z5972 u80 80),Z2064,Z2064⟩,⟨(R u24 Z2866 24),(R (R Z6912 u10 10) u74 74),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3745,Z7533,Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7555,(R u1 Z5 1)⟩,⟨(R u24 Z1106 24),(R Z5038 u120 120),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u121 Z2102 121),Z5988,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u24 Z2877 24),Z6918,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z191,Z4112,Z7850,Z191⟩,⟨(R Z1358 u74 74),(R Z5183 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2350 u38 38),(R (R Z6200 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3105,(R (R Z7044 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u69 69),(R Z4432 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1515,(R Z5412 u120 120),Z1515,Z1515⟩,⟨(R Z2537 u117 117),Z6560,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3268,(R (R Z7204 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z883,(R Z4712 u120 120),Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5763 u36 36),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2675,(R Z6783 u80 80),Z2675,Z2675⟩,⟨Z3469,Z7383,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,Z7735,(R u65 Z31 65)⟩,⟨Z1139,Z5065,Z1139,Z1139⟩,⟨(R (R Z2167 u74 74) u108 108),Z6026,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2938 121),Z6948,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4188,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1392 91),Z5224,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2377 u102 102),(R Z6233 u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3174,(R Z7081 u80 80),Z3174,Z3174⟩⟩,⟨⟨Z705,(R Z4516 u36 36),Z705,Z705⟩,⟨Z1534,Z5478,Z1534,Z1534⟩,⟨Z2574,Z6698,Z2574,Z2574⟩,⟨Z3284,(R (R Z7247 u10 10) u74 74),Z3284,Z3284⟩⟩,⟨⟨Z924,Z4926,Z924,Z924⟩,⟨Z1758,(R (R Z5784 u36 36) u120 120),Z1758,Z1758⟩,⟨(R u37 Z2706 37),Z6834,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3564,(R Z7410 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z7765,(R u65 Z71 65)⟩,⟨(R u24 Z1206 24),Z5089,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2229 44),Z6090,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2954 57),Z6995,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4284,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1425 91),Z5316,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,(R Z6325 u80 80),Z2415,Z2415⟩,⟨Z3198,Z7139,Z3198,Z3198⟩⟩,⟨⟨Z742,(R Z4580 u36 36),Z742,Z742⟩,⟨Z1550,Z5570,Z1550,Z1550⟩,⟨Z2592,(R (R Z6731 u10 10) u74 74),Z2592,Z2592⟩,⟨(R Z3314 u120 120),(R (R Z7280 u10 10) u74 74),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u91 Z971 91),(R Z4956 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1815,Z5841,Z1815,Z1815⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),Z6870,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨Z3616,(R Z7457 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7795,(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5148 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),Z6158,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7026,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4348,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1496,Z5382,Z1496,Z1496⟩,⟨(R u44 Z2442 44),Z6381,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3232,(R (R Z7182 u10 10) u74 74),Z3232,Z3232⟩⟩,⟨⟨Z784,Z4648,Z784,Z784⟩,⟨(R u91 Z1592 91),(R Z5734 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,(R (R Z6758 u10 10) u74 74),Z2645,Z2645⟩,⟨Z3373,(R Z7304 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z1035,(R Z5013 u36 36),Z1035,Z1035⟩,⟨(R (R u37 Z1888 37) u38 38),Z5890,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2831,Z6891,Z2831,Z2831⟩,⟨Z3663,(R Z7486 u80 80),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,Z7564,(R u1 Z10 1)⟩,⟨(R u24 Z1110 24),Z5042,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2117,Z6007,Z2117,Z2117⟩,⟨(R u57 Z2923 57),Z6928,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z247,Z4140,Z247,Z247⟩,⟨(R u91 Z1379 91),Z5191,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R (R Z6214 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7050 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4452,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨Z2554,Z6568,Z2554,Z2554⟩,⟨Z3272,(R (R Z7210 u10 10) u74 74),Z3272,Z3272⟩⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5770 u36 36) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2682,(R Z6789 u80 80),Z2682,Z2682⟩,⟨Z3489,Z7388,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z7739,Z35⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨(R u44 Z2175 44),(R Z6042 u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),Z6954,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4224,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1396 27),Z5261,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,Z6269,Z2382,Z2382⟩,⟨Z3181,Z7089,Z3181,Z3181⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4532,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1538,(R Z5490 u120 120),Z1538,Z1538⟩,⟨Z2580,Z6715,Z2580,Z2580⟩,⟨Z3293,(R (R Z7253 u10 10) u74 74),Z3293,Z3293⟩⟩,⟨⟨Z930,Z4937,Z930,Z930⟩,⟨(R Z1763 u102 102),(R Z5788 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2758,Z6842,Z2758,Z2758⟩,⟨Z3572,(R Z7440 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,Z7782,(R u1 Z91 1)⟩,⟨(R u24 Z1214 24),Z5093,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2236 44),Z6098,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),Z6999,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4299 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),(R Z5336 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,(R Z6330 u80 80),Z2424,Z2424⟩,⟨Z3202,Z7158,Z3202,Z3202⟩⟩,⟨⟨Z765,Z4596,Z765,Z765⟩,⟨(R u27 Z1560 27),(R Z5616 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,Z6738,Z2616,Z2616⟩,⟨Z3321,(R (R Z7284 u10 10) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z989,(R Z4962 u120 120),Z989,Z989⟩,⟨Z1848,(R Z5849 u120 120),Z1848,Z1848⟩,⟨Z2806,Z6874,Z2806,Z2806⟩,⟨Z3633,(R Z7474 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3891,Z7835,(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5159,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7030,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4364,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1503,Z5390,Z1503,Z1503⟩,⟨Z2451,Z6494,Z2451,Z2451⟩,⟨Z3240,(R (R Z7186 u10 10) u74 74),Z3240,Z3240⟩⟩,⟨⟨Z796,Z4664,Z796,Z796⟩,⟨Z1606,(R Z5739 u120 120),Z1606,Z1606⟩,⟨Z2649,(R (R Z6762 u10 10) u74 74),Z2649,Z2649⟩,⟨Z3380,Z7317,Z3380,Z3380⟩⟩,⟨⟨Z1039,(R Z5019 u36 36),Z1039,Z1039⟩,⟨(R u37 Z1970 37),Z5960,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R Z6901 u10 10) u74 74),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨Z3670,Z7516,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7693,(R u1 Z18 1)⟩,⟨Z1115,Z5048,Z1115,Z1115⟩,⟨(R u44 Z2129 44),Z6012,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2929 57),(R Z6935 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z272 u38 38),Z4156,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1383 91),Z5201,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,(R (R Z6221 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u121 Z3143 121),Z7062,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z675,Z4468,Z675,Z675⟩,⟨Z1526,Z5459,Z1526,Z1526⟩,⟨Z2562,Z6585,Z2562,Z2562⟩,⟨Z3276,(R (R Z7214 u10 10) u74 74),Z3276,Z3276⟩⟩,⟨⟨Z908,Z4910,Z908,Z908⟩,⟨Z1712,(R Z5774 u36 36),Z1712,Z1712⟩,⟨Z2689,Z6797,Z2689,Z2689⟩,⟨Z3508,(R Z7400 u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7756,(R u1 Z41 1)⟩,⟨(R u85 Z1188 85),Z5079,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2217 u108 108),Z6060,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z6958,Z2946,Z2946⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4252,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1401 27),(R Z5268 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z6296 u80 80),Z2401,Z2401⟩,⟨Z3187,Z7119,Z3187,Z3187⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4548,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1542,(R Z5505 u120 120),Z1542,Z1542⟩,⟨Z2584,Z6721,Z2584,Z2584⟩,⟨Z3300,(R (R Z7259 u10 10) u74 74),Z3300,Z3300⟩⟩,⟨⟨Z934,Z4943,Z934,Z934⟩,⟨(R Z1788 u36 36),(R Z5798 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2771,Z6847,Z2771,Z2771⟩,⟨Z3591,(R Z7447 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,Z7786,(R u1 Z101 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5115,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6104 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7005,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4312,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1470,Z5366,Z1470,Z1470⟩,⟨(R Z2432 u103 103),(R Z6336 u80 80),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3206,Z7167,Z3206,Z3206⟩⟩,⟨⟨(R Z772 u80 80),Z4612,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1571 27),(R Z5689 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,Z6745,Z2626,Z2626⟩,⟨Z3341,(R (R Z7288 u10 10) u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u24 Z1002 24),Z4984,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 Z1856 104),(R Z5853 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2815,Z6878,Z2815,Z2815⟩,⟨Z3641,(R Z7478 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4080,Z7840,(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1331 u10 10),Z5171,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2322 101),(R (R Z6189 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,Z7034,Z3089,Z3089⟩⟩,⟨⟨Z639,(R Z4384 u36 36),Z639,Z639⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨(R u104 Z2475 104),Z6533,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3259,(R (R (R Z7192 u10 10) u74 74) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z802 u8 8),(R Z4680 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1622,(R Z5749 u120 120),Z1622,Z1622⟩,⟨Z2656,Z6768,Z2656,Z2656⟩,⟨Z3386,Z7350,Z3386,Z3386⟩⟩,⟨⟨(R u85 Z1070 85),Z5023,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1974 37),Z5966,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2861,(R (R Z6907 u10 10) u74 74),Z2861,Z2861⟩,⟨Z3729,Z7526,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7701,(R u65 Z23 65)⟩,⟨(R u85 Z1129 85),Z5057,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2160,Z6021,Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R Z6941 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4172,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1388 91),Z5214,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R (R Z6228 u10 10) u74 74),Z2368,Z2368⟩,⟨Z3158,(R Z7073 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z685,Z4496,Z685,Z685⟩,⟨Z1530,(R Z5468 u36 36),Z1530,Z1530⟩,⟨Z2567,Z6654,Z2567,Z2567⟩,⟨Z3280,(R (R Z7243 u10 10) u74 74),Z3280,Z3280⟩⟩,⟨⟨Z916,Z4915,Z916,Z916⟩,⟨(R Z1737 u38 38),(R (R Z5779 u36 36) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u120 120),Z6804,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3547,(R Z7406 u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7760,(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),(R Z5084 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨(R u57 Z2950 57),Z6988,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4268,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),(R Z5294 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R Z6310 u80 80),Z2406,Z2406⟩,⟨Z3194,Z7132,Z3194,Z3194⟩⟩,⟨⟨Z729,(R Z4564 u36 36),Z729,Z729⟩,⟨Z1546,(R (R Z5547 u36 36) u120 120),Z1546,Z1546⟩,⟨Z2588,Z6727,Z2588,Z2588⟩,⟨Z3309,(R (R Z7263 u10 10) u74 74),Z3309,Z3309⟩⟩,⟨⟨(R u27 Z954 27),Z4947,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z5820,Z1811,Z1811⟩,⟨(R Z2778 u38 38),Z6853,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3603,(R Z7451 u80 80),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7790,(R u65 Z118 65)⟩,⟨Z1254,Z5141,Z1254,Z1254⟩,⟨Z2276,Z6146,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7022,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u85 Z1482 85),(R Z5377 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2436 44),Z6357,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3210,(R (R Z7174 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z778,Z4632,Z778,Z778⟩,⟨(R u91 Z1585 91),(R Z5715 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,(R (R Z6750 u10 10) u74 74),Z2639,Z2639⟩,⟨Z3355,(R (R Z7292 u10 10) u74 74),Z3355,Z3355⟩⟩,⟨⟨Z1018,(R Z5008 u120 120),Z1018,Z1018⟩,⟨(R Z1868 u108 108),(R Z5869 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2826,Z6882,Z2826,Z2826⟩,⟨Z3647,(R Z7482 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z181,Z4096,Z7844,Z181⟩,⟨(R Z1354 u74 74),Z5177,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2341,(R (R Z6195 u10 10) u74 74),Z2341,Z2341⟩,⟨Z3100,(R (R (R Z7038 u10 10) u74 74) u80 80),Z3100,Z3100⟩⟩,⟨⟨Z644,Z4412,Z644,Z644⟩,⟨Z1511,(R Z5404 u120 120),Z1511,Z1511⟩,⟨(R u57 Z2499 57),Z6552,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3264,(R (R (R Z7198 u10 10) u74 74) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4696 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1654 u88 88),(R Z5754 u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2665,Z6774,Z2665,Z2665⟩,⟨Z3443,Z7358,Z3443,Z3443⟩⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5032 u120 120),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u57 Z2067 57),Z5974,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u24 Z2868 24),(R (R Z6913 u10 10) u74 74),(R u24 Z2868 24),(R u24 Z2868 24)⟩,⟨Z3746,Z7534,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,Z7556,(R u1 Z6 1)⟩,⟨(R u24 Z1107 24),Z5039,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u121 Z2106 121),Z5994,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2880 u40 40),Z6922,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4116,Z7852,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1368 27),Z5184,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2351 u38 38),(R (R Z6209 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7047 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4440,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1516,(R Z5414 u120 120),Z1516,Z1516⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨Z3269,(R (R Z7205 u10 10) u74 74),Z3269,Z3269⟩⟩,⟨⟨Z894,(R Z4716 u120 120),Z894,Z894⟩,⟨Z1659,(R (R Z5764 u36 36) u120 120),Z1659,Z1659⟩,⟨Z2676,(R Z6784 u80 80),Z2676,Z2676⟩,⟨Z3470,Z7384,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,Z7736,(R u65 Z32 65)⟩,⟨Z1140,Z5066,Z1140,Z1140⟩,⟨(R Z2168 u74 74),Z6028,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2939 121),Z6949,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4192,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1393 91),(R Z5231 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u102 102),Z6237,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3178,Z7084,Z3178,Z3178⟩⟩,⟨⟨Z706,Z4520,Z706,Z706⟩,⟨Z1535,Z5481,Z1535,Z1535⟩,⟨Z2577,Z6700,Z2577,Z2577⟩,⟨Z3288,(R (R Z7248 u10 10) u74 74),Z3288,Z3288⟩⟩,⟨⟨Z925,(R Z4927 u36 36),Z925,Z925⟩,⟨(R Z1759 u102 102),(R (R Z5785 u36 36) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u37 Z2708 37),Z6835,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3568,(R Z7434 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3858,Z7766,(R Z87 u74 74)⟩,⟨(R u24 Z1208 24),Z5090,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2230 44),Z6092,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),Z6996,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4288,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1426 91),(R Z5323 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,(R Z6326 u80 80),Z2418,Z2418⟩,⟨Z3199,Z7140,Z3199,Z3199⟩⟩,⟨⟨Z749,(R Z4584 u36 36),Z749,Z749⟩,⟨(R u27 Z1554 27),Z5584,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2593,(R Z6733 u80 80),Z2593,Z2593⟩,⟨(R Z3315 u120 120),(R (R Z7281 u10 10) u74 74),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u91 Z977 91),Z4957,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1817 u103 103),(R Z5843 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),Z6871,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨Z3619,(R Z7458 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,Z7796,(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5152 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z6166,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7027,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4352,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨Z2445,Z6390,Z2445,Z2445⟩,⟨Z3233,(R (R Z7183 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z787,Z4652,Z787,Z787⟩,⟨(R u91 Z1596 91),Z5735,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R (R Z6759 u10 10) u74 74),Z2646,Z2646⟩,⟨Z3375,Z7310,Z3375,Z3375⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5014 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1898 101),(R Z5894 u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z6892,Z2850,Z2850⟩,⟨Z3665,(R Z7487 u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,Z7565,(R u1 Z11 1)⟩,⟨(R u24 Z1111 24),(R Z5043 u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2118 44),Z6009,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2924 57),Z6929,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4144,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1380 91),Z5193,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R (R Z6217 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u121 Z3132 121),(R (R Z7051 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,(R Z4456 u120 120),Z671,Z671⟩,⟨Z1521,Z5431,Z1521,Z1521⟩,⟨Z2557,Z6577,Z2557,Z2557⟩,⟨Z3273,(R (R Z7211 u10 10) u74 74),Z3273,Z3273⟩⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5771 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2683,(R Z6790 u80 80),Z2683,Z2683⟩,⟨Z3491,Z7390,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,Z7740,(R u1 Z36 1)⟩,⟨(R u24 Z1158 24),Z5072,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2196,(R Z6044 u80 80),Z2196,Z2196⟩,⟨(R u121 Z2943 121),Z6955,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4228,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1397 27),(R Z5264 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2388,Z6274,Z2388,Z2388⟩,⟨Z3182,Z7090,Z3182,Z3182⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4536,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1539,Z5491,Z1539,Z1539⟩,⟨Z2581,(R Z6716 u80 80),Z2581,Z2581⟩,⟨Z3294,(R (R Z7254 u10 10) u74 74),Z3294,Z3294⟩⟩,⟨⟨Z931,Z4938,Z931,Z931⟩,⟨Z1765,Z5789,Z1765,Z1765⟩,⟨Z2764,Z6843,Z2764,Z2764⟩,⟨Z3575,(R Z7441 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,Z7783,(R u1 Z92 1)⟩,⟨(R u24 Z1216 24),Z5104,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2239 44),Z6100,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),Z7000,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4300 u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R Z5348 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R Z6333 u80 80),Z2427,Z2427⟩,⟨Z3203,Z7159,Z3203,Z3203⟩⟩,⟨⟨Z766,Z4600,Z766,Z766⟩,⟨(R u27 Z1564 27),(R Z5634 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2618,Z6739,Z2618,Z2618⟩,⟨Z3322,(R (R Z7285 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u24 Z990 24),Z4963,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u104 Z1850 104),Z5850,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2810,Z6875,Z2810,Z2810⟩,⟨Z3635,(R Z7475 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4052,Z7836,(R (R Z163 u8 8) u36 36)⟩,⟨Z1307,(R Z5161 u120 120),Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,Z7031,Z3052,Z3052⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4368,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1504,Z5394,Z1504,Z1504⟩,⟨(R u44 Z2454 44),Z6496,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3245,(R (R Z7187 u10 10) u74 74),Z3245,Z3245⟩⟩,⟨⟨(R Z798 u8 8),Z4668,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u24 Z1615 24),(R Z5743 u120 120),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2651,(R (R Z6763 u10 10) u74 74),Z2651,Z2651⟩,⟨Z3382,Z7319,Z3382,Z3382⟩⟩,⟨⟨(R Z1040 u88 88),(R Z5020 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1971 37),(R (R Z5961 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z6902 u10 10) u74 74) u80 80),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨Z3713,Z7519,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7694,(R u65 Z19 65)⟩,⟨(R u85 Z1126 85),(R Z5051 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2131 44),Z6014,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2930 121),(R Z6936 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u72 Z284 72),Z4160,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1384 91),Z5202,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,(R (R Z6222 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u121 Z3144 121),(R Z7068 u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z679,Z4472,Z679,Z679⟩,⟨Z1527,(R Z5460 u120 120),Z1527,Z1527⟩,⟨Z2563,Z6587,Z2563,Z2563⟩,⟨Z3277,(R (R Z7238 u10 10) u74 74),Z3277,Z3277⟩⟩,⟨⟨Z909,(R Z4911 u36 36),Z909,Z909⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5775 u36 36) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2693,Z6800,Z2693,Z2693⟩,⟨Z3512,(R Z7401 u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7757,(R u1 Z42 1)⟩,⟨(R u85 Z1189 85),Z5081,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2219 u108 108),Z6062,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z6982,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4255,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1402 27),(R (R Z5273 u36 36) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,(R Z6305 u80 80),Z2403,Z2403⟩,⟨Z3188,Z7122,Z3188,Z3188⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1543,Z5507,Z1543,Z1543⟩,⟨Z2585,Z6722,Z2585,Z2585⟩,⟨Z3302,(R (R Z7260 u10 10) u74 74),Z3302,Z3302⟩⟩,⟨⟨Z935,Z4944,Z935,Z935⟩,⟨(R Z1789 u36 36),Z5799,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2774 u38 38),Z6850,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,(R Z7448 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7787,(R u65 Z115 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5116,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6106,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7006,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4316,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1473 u21 21),(R Z5369 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2433 u103 103),(R Z6338 u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3207,Z7169,Z3207,Z3207⟩⟩,⟨⟨(R Z773 u80 80),Z4616,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1572 27),(R Z5710 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2630,Z6747,Z2630,Z2630⟩,⟨Z3351,(R (R Z7289 u10 10) u74 74),Z3351,Z3351⟩⟩,⟨⟨Z1005,Z4995,Z1005,Z1005⟩,⟨(R u104 Z1857 104),Z5854,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2819,Z6879,Z2819,Z2819⟩,⟨Z3642,(R Z7479 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4084 u36 36),Z7841,(R u72 Z173 72)⟩,⟨Z1344,Z5172,Z1344,Z1344⟩,⟨Z2325,(R (R Z6190 u10 10) u74 74),Z2325,Z2325⟩,⟨Z3093,Z7035,Z3093,Z3093⟩⟩,⟨⟨Z640,Z4400,Z640,Z640⟩,⟨Z1508,Z5401,Z1508,Z1508⟩,⟨(R (R Z2484 u80 80) u108 108),Z6534,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3260,(R (R (R Z7193 u10 10) u74 74) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z803 u8 8),Z4684,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u24 Z1626 24),Z5750,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2658,Z6769,Z2658,Z2658⟩,⟨Z3388,Z7353,Z3388,Z3388⟩⟩,⟨⟨(R u85 Z1079 85),(R Z5025 u120 120),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5969 u80 80),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u24 Z2863 24),(R (R Z6908 u10 10) u74 74),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3742,Z7528,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,Z7719,(R u65 Z25 65)⟩,⟨(R u85 Z1130 85),Z5062,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2164 u108 108),Z6022,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2934 121),(R Z6942 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z300,(R Z4176 u120 120),Z300,Z300⟩,⟨(R u91 Z1389 91),Z5215,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,(R (R Z6229 u10 10) u74 74),Z2371,Z2371⟩,⟨Z3167,(R Z7076 u80 80),Z3167,Z3167⟩⟩,⟨⟨Z686,(R Z4500 u120 120),Z686,Z686⟩,⟨Z1531,(R (R Z5469 u36 36) u120 120),Z1531,Z1531⟩,⟨Z2568,Z6658,Z2568,Z2568⟩,⟨Z3281,(R (R Z7244 u10 10) u74 74),Z3281,Z3281⟩⟩,⟨⟨Z920,(R Z4917 u120 120),Z920,Z920⟩,⟨Z1752,(R Z5780 u36 36),Z1752,Z1752⟩,⟨(R Z2698 u120 120),Z6805,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3550,(R Z7407 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,Z7761,(R u65 Z65 65)⟩,⟨(R u24 Z1202 24),Z5085,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2224 44),Z6082,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2951 57),Z6989,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4272,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1422 91),Z5295,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2409,(R Z6311 u80 80),Z2409,Z2409⟩,⟨Z3195,Z7133,Z3195,Z3195⟩⟩,⟨⟨Z732,(R Z4568 u36 36),Z732,Z732⟩,⟨Z1547,(R Z5550 u36 36),Z1547,Z1547⟩,⟨Z2589,Z6728,Z2589,Z2589⟩,⟨(R Z3311 u120 120),(R (R Z7264 u10 10) u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u91 Z964 91),(R Z4948 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),(R Z5828 u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2779 u38 38),Z6854,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,(R Z7452 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,Z7791,(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5144 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),Z6148,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7023,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4332 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1483,(R (R Z5378 u36 36) u120 120),Z1483,Z1483⟩,⟨Z2438,Z6358,Z2438,Z2438⟩,⟨Z3211,(R (R Z7177 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z780,(R Z4636 u120 120),Z780,Z780⟩,⟨(R u91 Z1586 91),(R Z5716 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R (R Z6753 u10 10) u74 74),Z2641,Z2641⟩,⟨Z3357,(R Z7293 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z1029,Z5009,Z1029,Z1029⟩,⟨(R u37 Z1879 37),(R Z5870 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2827,Z6883,Z2827,Z2827⟩,⟨Z3649,(R Z7483 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4100,Z7846,(R u72 Z184 72)⟩,⟨Z1355,(R Z5179 u120 120),Z1355,Z1355⟩,⟨Z2342,(R (R Z6196 u10 10) u74 74),Z2342,Z2342⟩,⟨(R Z3101 u108 108),(R (R Z7039 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z648,Z4420,Z648,Z648⟩,⟨Z1512,Z5405,Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6554,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,(R (R (R Z7199 u10 10) u74 74) u80 80),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z866 65),Z4700,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1655 u80 80),(R (R Z5757 u36 36) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2668 u36 36),Z6778,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3446,Z7359,Z3446,Z3446⟩⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5033,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u121 Z2093 121),Z5976,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2870,(R (R Z6914 u10 10) u74 74),Z2870,Z2870⟩,⟨Z3747,Z7538,Z3747,Z3747⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34373 ok34373)
