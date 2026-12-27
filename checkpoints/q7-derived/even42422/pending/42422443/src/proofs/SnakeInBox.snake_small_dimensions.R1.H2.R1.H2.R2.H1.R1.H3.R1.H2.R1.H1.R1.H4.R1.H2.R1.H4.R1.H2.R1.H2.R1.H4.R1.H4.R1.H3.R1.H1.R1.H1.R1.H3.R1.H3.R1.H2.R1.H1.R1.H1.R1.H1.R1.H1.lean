import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770504547611443392) (lf 901200) (lf 57349)) (node (lf 10699552943005363372067) (lf 963877535526600768) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341871) (lf 1008916278968844328) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418583777316) (lf 9127460872) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 110512261111941) (lf 3326257) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824421) (lf 136349911810076) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679555) (lf 1117024661869101120) (lf 1679555) (lf 1679555)) (node (lf 8255299691) (lf 129751768203276) (lf 8255299691) (lf 8255299691))) (node (node (lf 2214797335) (lf 3342697) (lf 2214797335) (lf 2214797335)) (node (lf 11879702695) (lf 16107864148) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553853078) (lf 9529876494) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 90170288537626) (lf 1728691) (lf 1728691))) (node (node (lf 120957017759898) (lf 878294296514854936) (lf 120957017759898) (lf 120957017759898)) (node (lf 2023591) (lf 7084324429206577840156) (lf 2023591) (lf 2023591)) (node (lf 52232909938719) (lf 15838576691) (lf 52232909938719) (lf 52232909938719)) (node (lf 68726792364093) (lf 792723701753053220) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204359) (lf 3260685) (lf 17180917870) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1008922877850550356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221944865) (lf 1080962878158569516) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273252903) (lf 8707863076682223829000) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552966797) (lf 3326269) (lf 112711552966797) (lf 112711552966797)) (node (lf 6789194545579406164104) (lf 16107503656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6376005711) (lf 136355549610104) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091627) (lf 9445723834631716569100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635278472) (lf 3391859) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1369129474381430824) (lf 139653412798566) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6376104027) (lf 10738393120) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 891797393983979546) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 878300894658461736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622837) (lf 963880281889751068) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 140746079264848) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 999889283538616356) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 127550731649104) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 131956697751652) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231119024) (lf 9298167914032467279916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621361843598311524) (lf 693631313797922828) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 33538393350181) (lf 16107552814) (lf 33538393350181) (lf 33538393350181)) (node (lf 184724396580942) (lf 1135043461646352504) (lf 184724396580942) (lf 184724396580942)) (node (lf 61030076833839) (lf 90169483231246) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466419) (lf 7822194189957278826520) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 12013928496) (lf 16846119067) (lf 16846119067)) (node (lf 8121131113) (lf 792721500716531744) (lf 8121131113) (lf 8121131113))) (node (node (lf 7010483411371519295630) (lf 1144021519011135528) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026805) (lf 8264898036627138740254) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 5682236760618164142088) (lf 6510321745) (lf 6510321745)) (node (lf 70927023808609) (lf 127555160834096) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 94568200896536) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1080980470881746996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 96766418878476) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182981059645553180676) (lf 3293533) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 97318390243469) (lf 16107700288) (lf 97318390243469) (lf 97318390243469)) (node (lf 958549) (lf 806232303625043980) (lf 958549) (lf 958549)) (node (lf 1153054011597586608) (lf 8117459183229922230286) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 51131384569883) (lf 13087801408) (lf 51131384569883) (lf 51131384569883)) (node (lf 1098979476296319140) (lf 8412670144302153367576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218701) (lf 16577511494) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833435) (lf 990879885126402080) (lf 8523833435) (lf 8523833435))) (node (node (lf 106113677910173) (lf 954870335466537012) (lf 106113677910173) (lf 106113677910173)) (node (lf 33538661785629) (lf 8264952085320225423400) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 90169080578056) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358904033) (lf 15570108476) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 129757136912476) (lf 155655)) (node (lf 1368227) (lf 131954483134528) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9150593959243499175976) (lf 12953575583) (lf 12953575583)) (node (lf 134706081112293) (lf 129751499767816) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 900812293645844612) (lf 3522869) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104984289447) (lf 16107421726) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794255) (lf 1117009269243183188) (lf 1794255) (lf 1794255)) (node (lf 1941739) (lf 8117459182130410602508) (lf 1941739) (lf 1941739))) (node (node (lf 270361) (lf 3244397) (lf 270361) (lf 270361)) (node (lf 105015240155279) (lf 139652339056726) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120967255) (lf 98415821045774) (lf 8120967255) (lf 8120967255)) (node (lf 8121131109) (lf 8191147086930162090010) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 131954482806808) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 8486276978811053899804) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 1466478) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768221) (lf 1062939679261163556) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597587) (lf 3211535) (lf 1062958370958999622) (lf 1597587)) (node (lf 95119098552483) (lf 1135023667417153620) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862534705) (lf 8265006130714777223212) (lf 70922862534705) (lf 70922862534705)) (node (lf 128108608643271) (lf 639588116927201292) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112161730035853) (lf 3440961) (lf 112161730035853) (lf 112161730035853)) (node (lf 8560118009301034107016) (lf 98967589650476) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449731143) (lf 1080989269122383956) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823917) (lf 8707908114877520871436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 138555109113976) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087635) (lf 98417029005344) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 1062934181703188506) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 864783491928686632) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416524441) (lf 1080981568782778396) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 5682227753418909384712) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 8191345250811324891172) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3293467) (lf 140746079191120) (lf 2617319431)) (node (lf 8412526040113757855876) (lf 131956831969382) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027619828400288) (lf 1117024660526923820) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608659657) (lf 8707556834106585333772) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (node (lf 59927477755949) (lf 123157382692916) (lf 59927477755949) (lf 59927477755949)) (node (lf 102157552558725185994768402) (lf 806229004821676040) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13503584176538450182190) (lf 96766553096206) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 981886983818403986) (lf 3539327) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417811) (lf 900818891721572376) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 990890336124108848) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 990879885126238240) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843072142) (lf 1026927928967725100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504365) (lf 8264916051025648255006) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 8117206978352254140424) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 891809490625151024) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 7305658333200028598407) (lf 3408169) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 123155503644696) (lf 26940786647049) (lf 26940786647049)) (node (lf 15570903238) (lf 8265006138411358617658) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 8560081960708442816524) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 84023517438318590189256710) (lf 3277151) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1062946280693858444) (lf 14228717652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 9395658764) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056437) (lf 1152999578523009038) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 14362894422) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 1080950782456741916) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 2023504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599003) (lf 87968312852512) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454623) (lf 1116999922052169780) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 7084387486198430908456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6913024035) (lf 8707601867903835865096) (lf 6913024035) (lf 6913024035)) (node (lf 141304224751809) (lf 108859033698364) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 129757271130206) (lf 286739)) (node (lf 55528088969251) (lf 116561655914580) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325179) (lf 9372062974519473537064) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611234) (lf 891787500392595464) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 106507) (lf 3473719) (lf 106507) (lf 106507)) (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925339) (lf 1035945575461994582) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 1044912086343876620) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3825475609) (lf 3162479) (lf 3825475609) (lf 3825475609)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 12013748250) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 1062934181703024666) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022421519) (lf 878307490923020316) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543145) (lf 7084360458003596869660) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 17180917879) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 120957285662756) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3326223) (lf 990900777055387718) (lf 872488965)) (node (lf 125906229436579) (lf 1135024766928781398) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 1026930677746794540) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 8190993956846249820172) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593105863866925062) (lf 3162439) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15772115117) (lf 116559775957036) (lf 15772115117) (lf 15772115117)) (node (lf 7449731087) (lf 9150593984532266614870) (lf 7449731087) (lf 7449731087)) (node (lf 139104127393965) (lf 1152998479011627020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85232590957989897477251082) (lf 3187075) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132504104607917) (lf 6641530511643681980440) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967087323) (lf 11006828580) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 999883787054333978) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 1531963) (lf 9371954881531346681884) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 76974940848136) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153061709118619838) (lf 1062939679395774500) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 4764852231) (lf 3178785) (lf 1062971565232980062) (lf 4764852231)) (node (lf 11745435815) (lf 136355549569144) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 1080966177230372916) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 8117288045344570212364) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5704491033) (lf 3293521) (lf 5704491033) (lf 5704491033)) (node (lf 59926403915789) (lf 116560715481146) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 9127223304) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 108861181181966) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 18143888236557) (lf 10469212171) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466515) (lf 8265006119719660945432) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 974908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360888) (lf 120957017227296) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528793625) (lf 1116999921515298860) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860077) (lf 9150539910550412492830) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838113) (lf 6493947543058389352456) (lf 8657838113) (lf 8657838113)) (node (lf 14167680482238421270592) (lf 8191345257408394657840) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1188963496369373188) (lf 3440943) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31339370061833) (lf 98966515908636) (lf 31339370061833) (lf 31339370061833)) (node (lf 15570903176) (lf 9298167921729048674362) (lf 15570903176) (lf 15570903176)) (node (lf 9150634525732254580904) (lf 990868890009960460) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429659287) (lf 3375461) (lf 14429659287) (lf 14429659287)) (node (lf 34637904994319) (lf 15436677222) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376054855) (lf 891811141905858572) (lf 6376054855) (lf 6376054855)) (node (lf 2056439) (lf 999877189984567310) (lf 2056439) (lf 2056439))) (node (node (lf 6241361933) (lf 15302418532) (lf 6241361933) (lf 6241361933)) (node (lf 2023609) (lf 7084306414808068325404) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 16577691740) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 8707863089876363362336) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454617) (lf 954870335869190202) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 8117360100739585015816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956250849) (lf 127556637229126) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 15570157672) (lf 1106053)) (node (lf 55528088969221) (lf 16107765955) (lf 55528088969221) (lf 55528088969221)) (node (lf 1581121) (lf 900818893063749676) (lf 1581121) (lf 1581121)) (node (lf 1099008067021611172) (lf 1062924286098538504) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1206980094170578948) (lf 3522875) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906480269) (lf 1117015866312949856) (lf 15906480269) (lf 15906480269)) (node (lf 1639370194860933164) (lf 8191345237617185357836) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 828750302635278472) (lf 3309935) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11215908654132681343016) (lf 16107995236) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12691900407449786155032) (lf 1153006175593095194) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980582645) (lf 122056126218266) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030448159) (lf 954870333990141982) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120639529) (lf 9371756723147742019612) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 129754385449040) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606975708) (lf 11006754852) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 1044957166320730192) (lf 2483134469)) (node (lf 125905424130181) (lf 131956429316192) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695665) (lf 9298113870836938735660) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 9445372553860781031436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113260302033030) (lf 3293511) (lf 113260302033030) (lf 113260302033030)) (node (lf 128655344124076) (lf 138550008840236) (lf 128655344124076) (lf 128655344124076)) (node (lf 122059683840142) (lf 1144046261780856928) (lf 122059683840142) (lf 122059683840142)) (node (lf 9298240007368015970476) (lf 87970459942926) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080961229026328744) (lf 900812294651707416) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967070931) (lf 999889283538378788) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 8191093047033168429088) (lf 2089207) (lf 2089207))) (node (node (lf 105014032031887) (lf 1116999921246863400) (lf 105014032031887) (lf 105014032031887)) (node (lf 11585104751532957909018) (lf 9298275991627431346204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338081) (lf 8559919828922833928200) (lf 6510338081) (lf 6510338081)) (node (lf 2105473) (lf 108863462883376) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3326241) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 1144050657881211000) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504854511682) (lf 954873084245606452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 738667308729532428) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981046451145162756) (lf 3178845) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 990890333439754248) (lf 1744981) (lf 1744981)) (node (lf 140753663525096) (lf 127552879132686) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 4093878299) (lf 11543273516) (lf 4093878299) (lf 4093878299)) (node (lf 93091568025198314593337380) (lf 1026930676404617240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733455517) (lf 12013387836) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523849851) (lf 10738319392) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225564) (lf 1135014320159031342) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 6862963506918730334248) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 693629116787933192) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002353) (lf 13288128572) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 92919001325703) (lf 3178801) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347790445215167578120) (lf 116558702215196) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 876611) (lf 1080987068756918336) (lf 876611) (lf 876611)) (node (lf 7449976939) (lf 9395896332) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429708439) (lf 3408231) (lf 14429708439) (lf 14429708439)) (node (lf 61027123585039) (lf 17047289982) (lf 61027123585039) (lf 61027123585039)) (node (lf 122609976533143) (lf 76973196337164) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 87971265249306) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682651) (lf 1966275) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564839) (lf 9297915703657241051164) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 15570108467) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 7305703376888051138596) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008911880453079196) (lf 1135014320964337722) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341807) (lf 9150449844055423057960) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918501) (lf 792708308590264328) (lf 64328745918501) (lf 64328745918501)) (node (lf 9482770506747171700960) (lf 14764703824) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 155653) (lf 9482761497348356702400) (lf 17180917840) (lf 155653)) (node (lf 11208532131) (lf 1008913531800387648) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 1026930677478359080) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132963) (lf 120955406614536) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 110512261243017) (lf 3375413) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 138548935098396) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 1135039060378615872) (lf 1794253) (lf 1794253)) (node (lf 13355992209000642732130) (lf 9396142092) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1677910025) (lf 3391851) (lf 1677910025) (lf 1677910025)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 12013649934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 738675006653104154) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990879889489084556) (lf 878307490654584856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023575) (lf 7822194192156302082076) (lf 2023575) (lf 2023575)) (node (lf 69825364451359) (lf 15839158380) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658419772) (lf 11006345252) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335431) (lf 3293453) (lf 990900775847329862) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 131955623100483) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 70922862567473) (lf 9297969755648862617644) (lf 70922862567473) (lf 70922862567473)) (node (lf 61029808365639) (lf 1062924286232985608) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 94568470126724) (lf 3350935) (lf 94568470126724) (lf 94568470126724)) (node (lf 8560118009301034123428) (lf 136350717116456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449747535) (lf 138554572865660) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 8560289126291302236172) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165808427144) (lf 3539315) (lf 101165808427144) (lf 101165808427144)) (node (lf 1369129474381414440) (lf 16644964472) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241869907) (lf 16577200160) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 990876586591518746) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 837761893560287243) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526441) (lf 1008916278163537948) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 999920075568562268) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 1062939679261327396) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1105927) (lf 3195163) (lf 1153049056546455632) (lf 1105927)) (node (lf 8412490009117514285188) (lf 1117018065000661092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231119008) (lf 9371954890327439704108) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621353597059760168) (lf 8117261023746805940236) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 188435) (lf 3260747) (lf 188435) (lf 188435)) (node (lf 26941055082509) (lf 102266661453876) (lf 26941055082509) (lf 26941055082509)) (node (lf 184724396580942) (lf 1144050660901109880) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324271) (lf 8117306060842591354894) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 434227) (lf 8264916047727113371672) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 11812134960) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 8117360113933724549152) (lf 8658034793) (lf 8658034793))) (node (node (lf 8191075032088930599054) (lf 878297596391964716) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026797) (lf 9297915704756752678942) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838173) (lf 6051171642093026263048) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808577) (lf 129754184122416) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 105563317338136) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 1080987067951611956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 792710505600253964) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2080579607) (lf 3342685) (lf 2080579607) (lf 2080579607)) (node (lf 130304007577765) (lf 136352327729216) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 792710503654096908) (lf 134155184283858) (lf 134155184283858)) (node (lf 958563) (lf 8191246159524894654478) (lf 958563) (lf 958563))) (node (node (lf 2214830093) (lf 1638467) (lf 2214830093) (lf 2214830093)) (node (lf 134152566751396) (lf 1080987066072563736) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103322218653) (lf 655411) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 999887084515360800) (lf 8523833403) (lf 8523833403))) (node (node (lf 123705863954589) (lf 1008913530995081268) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 9150395800859894513704) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668512) (lf 738665111048454152) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358904001) (lf 15838576700) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 14764851292) (lf 286727)) (node (lf 1859747) (lf 1116999922857476160) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 9298167911833444024360) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132901) (lf 9127706632) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7379454317793297612932) (lf 3359031) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 136350046027806) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925327) (lf 1135023667752697940) (lf 1925327) (lf 1925327)) (node (lf 1925347) (lf 9445624755439914237964) (lf 1925347) (lf 1925347))) (node (node (lf 3825410057) (lf 3260781) (lf 3825410057) (lf 3825410057)) (node (lf 11745419407) (lf 125359358771296) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 806232304564568090) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 8707655920994969059354) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 1116999920173121560) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 1080958479038251036) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 2023534) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180253) (lf 90167335944228) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597603) (lf 3244303) (lf 108859033780294) (lf 1597603)) (node (lf 99517145063587) (lf 1144030866671910996) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862469153) (lf 1080969475228434476) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 78074720927756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828892453707908) (lf 3473729) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550791341) (lf 102266124582956) (lf 12550791341) (lf 12550791341)) (node (lf 5302181903) (lf 8412724221582542372950) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091565) (lf 1044912086746726412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607919) (lf 139654620758136) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255168603) (lf 98417297031204) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 84669777969178) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622825) (lf 1080987066340999196) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 990882085357715492) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4764803079) (lf 3326235) (lf 999920070938050652) (lf 4764803079)) (node (lf 3154452519) (lf 1117019164512288870) (lf 3154452519) (lf 3154452519)) (node (lf 581699) (lf 1144046258291195948) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 9445426597056309575692) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (node (lf 59926672416781) (lf 16107601972) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 806232303356608520) (lf 14430150867) (lf 14430150867)) (node (lf 13503516619794991923246) (lf 8191147080333092323342) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 981886983952621714) (lf 3277185) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482931) (lf 8412526029114077249560) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 98418102747184) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283577) (lf 1062937480237908000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1318945) (lf 1035935128222482476) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 1080958479172468766) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313249) (lf 8190993954647226564616) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 990888681219424304) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1122313) (lf 3424553) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 16107372568) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490503816) (lf 1080969476167958586) (lf 13490503816) (lf 13490503816)) (node (lf 9150666052579048063176) (lf 8707655913298387664908) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268893331) (lf 3318163) (lf 10268893331) (lf 10268893331)) (node (lf 1433647) (lf 14362935382) (lf 1433647) (lf 1433647)) (node (lf 16376365269) (lf 12013633548) (lf 16376365269) (lf 16376365269)) (node (lf 2007267) (lf 8191345238716696985614) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 15033171979) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564857) (lf 6346436651858344083484) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 14764703795) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 1153009474127659040) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677893785) (lf 1135014320561684532) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919687708) (lf 7822257249148155150376) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15504023779) (lf 738665113061720072) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 13288210502) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 14899069022) (lf 548883)) (node (lf 29140078370853) (lf 123158725681248) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 1062977070778040484) (lf 990866690986868744) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 122891) (lf 3359035) (lf 122891) (lf 122891)) (node (lf 101716168319113) (lf 102265856147496) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053962173398220994) (lf 131955758268502) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68726792478765) (lf 1062926485121794060) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825410057) (lf 3211631) (lf 3825410057) (lf 3825410057)) (node (lf 26941189365801) (lf 138553498501216) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120868889) (lf 16577151002) (lf 8120868889) (lf 8120868889)) (node (lf 8389566517) (lf 108861986488346) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165847) (lf 131954482839580) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362543129) (lf 900818891990007836) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 17181892736) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527069) (lf 122056797306916) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 73733) (lf 3178773) (lf 999920069864292432) (lf 73733)) (node (lf 99517413531813) (lf 1026943873429831776) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744817) (lf 131954818514988) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108013067185733798) (lf 8559928838321111941132) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9961593105864873598986) (lf 3211591) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15772115119) (lf 123156845821996) (lf 15772115119) (lf 15772115119)) (node (lf 14966972615) (lf 1080990369439334496) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368016167116) (lf 84671925010446) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957988797898440714) (lf 3219847) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132504104607913) (lf 7822122132363240767512) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853203) (lf 16577232932) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 90170691190816) (lf 974951) (lf 974951))) (node (node (lf 122608365609119) (lf 131954482937896) (lf 122608365609119) (lf 122608365609119)) (node (lf 11585104751533025091634) (lf 1080990364875931676) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690051105) (lf 630578719991365640) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099733975230) (lf 1153011673151160356) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764917767) (lf 3211553) (lf 4764917767) (lf 4764917767)) (node (lf 15503532199) (lf 138554572824700) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 9297996781644673400884) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 8191075021639542636556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5704687641) (lf 3342673) (lf 5704687641) (lf 5704687641)) (node (lf 59927477723149) (lf 123157785346106) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 12013600776) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 9530114062) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537319477275) (lf 10469531676) (lf 33537319477275) (lf 33537319477275)) (node (lf 1482805) (lf 954873082366558232) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 2023484) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284664) (lf 122056528871456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 1135014320024813612) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010214945) (lf 84671522357256) (lf 70925010214945) (lf 70925010214945)) (node (lf 14167680482238152835136) (lf 8707854091473201627184) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1188972292462395396) (lf 3457327) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 102265050841116) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 954873085050912832) (lf 745551) (lf 745551)) (node (lf 9150666052579047833768) (lf 1044912086343712780) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671546515) (lf 3391845) (lf 10671546515) (lf 10671546515)) (node (lf 61027123601455) (lf 1966280) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839052823) (lf 999876089398845452) (lf 5839052823) (lf 5839052823)) (node (lf 2023651) (lf 9445732842930482954254) (lf 2023651) (lf 2023651))) (node (node (lf 6241624093) (lf 15436636262) (lf 6241624093) (lf 6241624093)) (node (lf 1564851) (lf 900812294920142876) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 14898937907) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 9445732852826087604256) (lf 16846119099) (lf 16846119099))) (node (node (lf 864779649745649816) (lf 1008913531397734458) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 9371783751342576058408) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8191147077034557440008) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 129755660517446) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 140753058660456) (lf 1204357)) (node (lf 55528894341157) (lf 136352865214584) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 7822230229749414133804) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1152996279988125704) (lf 1892455) (lf 1892455))) (node (node (lf 1206988890263601156) (lf 3195197) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128105521225897) (lf 123156577386536) (lf 128105521225897) (lf 128105521225897)) (node (lf 129757137707148) (lf 1144037464077221984) (lf 129757137707148) (lf 129757137707148)) (node (lf 1639378441399517228) (lf 8560280119092047478796) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 87971199107208) (lf 3342703) (lf 87971199107208) (lf 87971199107208)) (node (lf 11215908654132681343016) (lf 136354743648356) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549304248956272664) (lf 98417028595744) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114405) (lf 129752707727386) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 1116999920575774750) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 7084387479601361141788) (lf 12953526453) (lf 12953526453)) (node (lf 122610245099679) (lf 16576790608) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606910172) (lf 140748495257636) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 303109) (lf 3293461) (lf 1062971565098647632) (lf 303109)) (node (lf 99517413499013) (lf 1117015865977405536) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197695649) (lf 8265105209906579554348) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273498665) (lf 5903651734897633214476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 113261375774854) (lf 3342663) (lf 113261375774854) (lf 113261375774854)) (node (lf 128655344107682) (lf 139649520484396) (lf 128655344107682) (lf 128655344107682)) (node (lf 184724396580942) (lf 9298276029010826690656) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298226494919463764140) (lf 720654011073822734) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102814874558611) (lf 3441021) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 8412471985918548705304) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846151899) (lf 1062947929356861476) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 8560027928508030550048) (lf 2023655) (lf 2023655))) (node (node (lf 122606218076303) (lf 1134999473395925003) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325083) (lf 9372062967922403770396) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329681) (lf 8707493781512778776584) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 11811815472) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208302727) (lf 3457315) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 1144052856904466556) (lf 15503581351) (lf 15503581351)) (node (lf 12027664488512300269574) (lf 1008916279774150708) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388489) (lf 90169349013516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182981059645553180690) (lf 3195229) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 11611185293) (lf 13423345728) (lf 11611185293) (lf 11611185293)) (node (lf 696403) (lf 1062947927477813256) (lf 696403) (lf 696403)) (node (lf 132506990739632) (lf 129751902421006) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 6241361947) (lf 13087637548) (lf 6241361947) (lf 6241361947)) (node (lf 134702591025317) (lf 131954818351128) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103053766813) (lf 13288128563) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615723) (lf 140748226822176) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625756967207516225560) (lf 878304193998700596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221912093) (lf 7084324435803647606824) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474209) (lf 87970057289736) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002337) (lf 655420) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187370119) (lf 3211569) (lf 110511187370119) (lf 110511187370119)) (node (lf 89464347826474012186542088) (lf 123155772080156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876635) (lf 9150593972437638709312) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 120955675049996) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429642887) (lf 3457383) (lf 14429642887) (lf 14429642887)) (node (lf 11142112670088899641358) (lf 117661971955796) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1108007568553951430) (lf 76973800800268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 7305631313796454940698) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230797) (lf 16644595832) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564823) (lf 6420241642551826022428) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 15570722920) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 792723699739787300) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453079192) (lf 1144021520219095098) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 9298023796645367906344) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777378) (lf 9127297032) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9482770506747171700928) (lf 14898937936) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 122060555403356) (lf 286725)) (node (lf 1351843) (lf 1026927930309902400) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 131954818482216) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 122054918258696) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 756688309476966532) (lf 3391797) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402149) (lf 117658348077086) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925325) (lf 1008922878186094676) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 140746884644876) (lf 15906726115) (lf 15906726115))) (node (node (lf 2214797321) (lf 3178861) (lf 2214797321) (lf 2214797321)) (node (lf 11879702671) (lf 123159664394326) (lf 11879702671) (lf 11879702671)) (node (lf 6510272597) (lf 9530433550) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 738675008666370074) (lf 2007157) (lf 2007157))) (node (node (lf 120956816408716) (lf 109961363521547) (lf 120956816408716) (lf 120956816408716)) (node (lf 9076653869361316282518) (lf 7895981168451274506268) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 15838666860) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 891802890870947876) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3326221) (lf 999907975236288582) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 131955624009812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567457) (lf 7084387488397454164012) (lf 70922862567457) (lf 70922862567457)) (node (lf 61029808136231) (lf 5682236762817187397644) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112160656171140) (lf 3375425) (lf 112160656171140) (lf 112160656171140)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465167) (lf 8412679184486756958292) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091621) (lf 8707863078881247084556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269787) (lf 3252619) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 16913399932) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255152219) (lf 1112497970349654048) (lf 8255152219) (lf 8255152219)) (node (lf 16980549813) (lf 999883785980477466) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 837761894164414504) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 1117002669220626460) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1062971569863491678) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 69827243663455) (lf 90167336108068) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1006706695) (lf 3244315) (lf 129749754937424) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1135032463510175844) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231053472) (lf 1080989266438029356) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1621361843598311464) (lf 8191048000041778364428) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 221203) (lf 3293515) (lf 221203) (lf 221203)) (node (lf 59926672416805) (lf 105565196386356) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549364817) (lf 1144052859924365436) (lf 22549364817) (lf 22549364817)) (node (lf 69826438291503) (lf 8191093037137563779086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 483379) (lf 1080958478769815576) (lf 483379) (lf 483379)) (node (lf 53332555816989) (lf 16577331248) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121032761) (lf 8191147090228696973344) (lf 8121032761) (lf 8121032761))) (node (node (lf 8191210140627843104918) (lf 878300894926897196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026781) (lf 6641602572536254922782) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 639585917903945736) (lf 6510321697) (lf 6510321697)) (node (lf 70927023611969) (lf 11812061232) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 13423018008) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 9298167918430513791028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 8117360102938608271372) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5838675991) (lf 3162463) (lf 5838675991) (lf 5838675991)) (node (lf 130304007577741) (lf 138551351017536) (lf 130304007577741) (lf 130304007577741)) (node (lf 14765695186) (lf 806241099718197260) (lf 14765695186) (lf 14765695186)) (node (lf 111830139851395718072385586) (lf 891790798927478798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911069) (lf 1638595) (lf 4093911069) (lf 4093911069)) (node (lf 466983) (lf 9298167903037351002136) (lf 466983) (lf 466983)) (node (lf 139103053717661) (lf 1466448) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 1044923081460154400) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910169) (lf 1026927929504596020) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810909) (lf 9297969753449839362088) (lf 68723570810909) (lf 68723570810909)) (node (lf 140752589652128) (lf 8117306057544056471560) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304224751857) (lf 901180) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 140752253354076) (lf 548871)) (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1080989266169593896) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 140746616209416) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 900812294652502150) (lf 3408183) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716705222821) (lf 139648580960286) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794243) (lf 1144030867007455316) (lf 1794243) (lf 1794243)) (node (lf 2056427) (lf 990868890010124300) (lf 2056427) (lf 2056427))) (node (node (lf 204809) (lf 3309933) (lf 204809) (lf 204809)) (node (lf 12819226767) (lf 126458870415456) (lf 12819226767) (lf 12819226767)) (node (lf 8120885273) (lf 806234503587856410) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 10335256602) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 1135014318682636312) (lf 34636831121435) (lf 34636831121435)) (node (lf 3825639449) (lf 9371720694350722990108) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424395685918) (lf 17180917811) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719085) (lf 108862657576996) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 1153030364848586822) (lf 873787397950718084)) (node (lf 125905424130211) (lf 1008923977362178134) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288241696) (lf 9298023798844391161900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108013067185963206) (lf 7305550241306580729868) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 15772016813) (lf 105564659515436) (lf 15772016813) (lf 15772016813)) (node (lf 7449862223) (lf 8486511197877514797142) (lf 7449862223) (lf 7449862223)) (node (lf 139104127590605) (lf 9445777877827245113356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 85231410240267290920763402) (lf 3449251) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087579) (lf 11006271524) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 8191345245313766752282) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606352326807) (lf 109964250382376) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622809) (lf 9150593952646429409308) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 6493884492663606050824) (lf 6510338141) (lf 6510338141)) (node (lf 141304358756543) (lf 8707863092075386617892) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 9445732885811436437596) (lf 1543626759)) (node (lf 6912548903) (lf 1135033563021803622) (lf 6912548903) (lf 6912548903)) (node (lf 680003) (lf 7084387492795500675124) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 720652910220017676) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 945853788618670227) (lf 3244369) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33538124849165) (lf 138550545711156) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 806234502379896840) (lf 14698586323) (lf 14698586323)) (node (lf 13503584176538449985582) (lf 792711607125147662) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1286173) (lf 3309953) (lf 1286173) (lf 1286173)) (node (lf 1532083) (lf 8264979098121896673304) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 491571) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956185273) (lf 108862389141536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022470681) (lf 131952938606636) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860085) (lf 9371720695450234617886) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838161) (lf 8707502788712033533960) (lf 8657838161) (lf 8657838161)) (node (lf 70926620958785) (lf 1044931877553176624) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 22541666164743) (lf 3457321) (lf 22541666164743) (lf 22541666164743)) (node (lf 57728185999397) (lf 92369446043676) (lf 57728185999397) (lf 57728185999397)) (node (lf 127556839325832) (lf 8412670162993851039802) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063144) (lf 792710507613519884) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10671562903) (lf 3342687) (lf 10671562903) (lf 10671562903)) (node (lf 26941189316623) (lf 15034024032) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 9396215820) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8707854072781503954958) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 15033172035) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515687) (lf 6641584557038233780252) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 14765416540) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816747) (lf 8191345248612301635616) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863938201) (lf 1144021519816441908) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714816837451367415836) (lf 8264979106917989695528) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772475619) (lf 96766150443016) (lf 15772475619) (lf 15772475619)) (node (lf 141304224686273) (lf 120959567364166) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 140752387571806) (lf 548899)) (node (lf 55528357437477) (lf 125357748936804) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 1099005867797004452) (lf 999873890375827464) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 221195) (lf 3391803) (lf 221195) (lf 221195)) (node (lf 128105521160357) (lf 105564391079976) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906611405) (lf 1117010368754810966) (lf 15906611405) (lf 15906611405)) (node (lf 68726792429613) (lf 76973196574732) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520954929289) (lf 3260783) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 139653010145376) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967193) (lf 990890334647713818) (lf 8120967193) (lf 8120967193)) (node (lf 7852564565) (lf 10335420442) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636831121423) (lf 878300893987373086) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120705081) (lf 7822230220953321111580) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862863) (lf 1062958375723958342) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513900345131228) (lf 127554355527716) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 1044956066809086032) (lf 2483101701)) (node (lf 125905692598437) (lf 1035951072684589152) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744801) (lf 1080980470344876076) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108012517094375590) (lf 8707502790911056789516) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81605370723245044522893318) (lf 3227975) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 102266259734690) (lf 125355869110316) (lf 102266259734690) (lf 102266259734690)) (node (lf 13893165199) (lf 1117024664016584800) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167084) (lf 693632413309550606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421711769747) (lf 3375485) (lf 87421711769747) (lf 87421711769747)) (node (lf 864788446912544936) (lf 8264843990133075312664) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 891811143516471332) (lf 16846135515) (lf 16846135515)) (node (lf 974935) (lf 7305649331493499338784) (lf 974935) (lf 974935))) (node (node (lf 87421577519247) (lf 1116985074618007563) (lf 87421577519247) (lf 87421577519247)) (node (lf 94905178124558541550665754) (lf 1117024659453181980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338129) (lf 8117197971152999383048) (lf 6510338129) (lf 6510338129)) (node (lf 1153061708849987774) (lf 11811651632) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 4765048839) (lf 3244321) (lf 4765048839) (lf 4765048839)) (node (lf 11745419427) (lf 139654084452478) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 8265006135112823734324) (lf 1859779) (lf 1859779)) (node (lf 136904835915945) (lf 8707583855704349605900) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5704687645) (lf 3227987) (lf 5704687645) (lf 5704687645)) (node (lf 11879686309) (lf 16107651130) (lf 11879686309) (lf 11879686309)) (node (lf 14698569875) (lf 9127780360) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 120955809267726) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51129505521691) (lf 13087506460) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639461) (lf 963880281621315608) (lf 3825639461) (lf 3825639461)) (node (lf 12839492374438441811996) (lf 120958292295740) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1121531563521933496) (lf 127554087092256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625612834976808796184) (lf 1144021519279570988) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 1080990365010149406) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490653) (lf 693629114774667272) (lf 141302345490653) (lf 141302345490653)) (node (lf 14167680481138641207360) (lf 990888682427482160) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 9740061028098481635332) (lf 3506479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 89462576903014139050622984) (lf 105563585773596) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 876623) (lf 1008916280579457088) (lf 876623) (lf 876623)) (node (lf 9150666052578913616040) (lf 76973196410892) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429642899) (lf 3457381) (lf 14429642899) (lf 14429642899)) (node (lf 61026184060943) (lf 16644636792) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 1044912086343639052) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 1062927584767868942) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569869) (lf 1966091) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466535) (lf 1080956280014962716) (lf 1466535) (lf 1466535)) (node (lf 53332690034775) (lf 14899634270) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 792723698397610020) (lf 2072701) (lf 2072701))) (node (node (lf 1008894837821505688) (lf 131954483085370) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 900825489865179176) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520101) (lf 8560081958509419560968) (lf 59930162520101) (lf 59930162520101)) (node (lf 141303956119745) (lf 13288456262) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 15838593132) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 138551888470140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222010417) (lf 8264952087519248678956) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273482311) (lf 8191345235418162102280) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1206988891270258698) (lf 3277117) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128104984289417) (lf 125355600674856) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 131956697792612) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 8707854071681992327180) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101165808427158) (lf 3482023) (lf 101165808427158) (lf 101165808427158)) (node (lf 1369121227842879528) (lf 16108011622) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1549304248956256280) (lf 10737836064) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712114389) (lf 10335666202) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 1135014319085289502) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622761) (lf 7822284264148849655836) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579599) (lf 140746078945331) (lf 140202699579599) (lf 140202699579599)) (node (lf 1139548161054703836) (lf 891802891542118436) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3326229) (lf 122053173428304) (lf 9463472261)) (node (lf 125906229436549) (lf 1135030264486920288) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 9371909854331165917228) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 693631312455745548) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113261375897743) (lf 3162443) (lf 113261375897743) (lf 113261375897743)) (node (lf 128655344124066) (lf 13423198254) (lf 128655344124066) (lf 128655344124066)) (node (lf 184724396580942) (lf 9372063005305799114848) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007367613317292) (lf 6493992582353198022670) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564880040) (lf 7084324427007554584600) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967070875) (lf 135800692785188) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 738678307201253408) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 1134999473396146216) (lf 122606218043535) (lf 122606218043535)) (node (lf 16845856923) (lf 9372080982320913285148) (lf 16845856923) (lf 16845856923)) (node (lf 53332689952801) (lf 630578722004631560) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841377) (lf 120958090969136) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 85772107743256) (lf 15503515783) (lf 15503515783)) (node (lf 12027736546106338197510) (lf 1035937877538422836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 738667310071709708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182981059645284696068) (lf 3244381) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 15906218149) (lf 123158187999296) (lf 15906218149) (lf 15906218149)) (node (lf 6241820755) (lf 98415418392584) (lf 6241820755) (lf 6241820755)) (node (lf 140753663525040) (lf 9530359822) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 33537051025421) (lf 13087653934) (lf 33537051025421) (lf 33537051025421)) (node (lf 101167217918116) (lf 1117002668952191000) (lf 101167217918116) (lf 101167217918116)) (node (lf 139103322218709) (lf 13289021510) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 891800692518862880) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516209176) (lf 878307492533633076) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 6862999535715749363752) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668572) (lf 720650712538939400) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002305) (lf 14764703804) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92919001325701) (lf 3260721) (lf 92919001325701) (lf 92919001325701)) (node (lf 89464347826477860678582280) (lf 125354795368476) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12175328519692063621130) (lf 9298167925027583557696) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8255283307) (lf 122055186694156) (lf 8255283307) (lf 8255283307))) (node (node (lf 7895918115861830975622) (lf 3228009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11142328850567662002214) (lf 123159530176596) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553951382) (lf 1112477078420455438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 8117288053041151606810) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 16913031292) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023615) (lf 6641602571436743295004) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 15570231400) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 8191147092427720228900) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008911880453062808) (lf 109964250579008) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 9371810772940340330536) (lf 8523341883) (lf 8523341883)) (node (lf 13134568226422340206628) (lf 990866690986704904) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 9482770506747171569856) (lf 15570108496) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 127558113624156) (lf 90119)) (node (lf 15235063971) (lf 1035935129564659776) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 8265105207707556298792) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 127552476479496) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 900803497552822404) (lf 3473717) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318121824393) (lf 123155906297886) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 131955624050772) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 891789697402585100) (lf 16846266603) (lf 16846266603))) (node (node (lf 3825475609) (lf 3195245) (lf 3825475609) (lf 3825475609)) (node (lf 97318524477583) (lf 16107880534) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120885333) (lf 16577052686) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 96767358402586) (lf 8389599349) (lf 8389599349))) (node (node (lf 120957017759884) (lf 1008913529116033048) (lf 120957017759884) (lf 120957017759884)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 16577822828) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768237) (lf 990882084149493796) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1335443) (lf 3162383) (lf 1044943972181082182) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 1117009268907638868) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35737953509409) (lf 9297996777246626889772) (lf 35737953509409) (lf 35737953509409)) (node (lf 108203214755541699262988326) (lf 6493893502061884063756) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112161729912964) (lf 3408193) (lf 112161729912964) (lf 112161729912964)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989319) (lf 1080987070099095636) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823949) (lf 999876090472939532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 32437673631771) (lf 3375481) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 17047617662) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869851) (lf 990890335050367008) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 1044919782925271066) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 864783491727163403) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711688377) (lf 1080980469271134236) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 5239505895649074839560) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 1153011673150914596) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543577607) (lf 3277083) (lf 1153051255569743952) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1144039662764933220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 9298185928430976794668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598295080) (lf 8559982881516640485388) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 679955) (lf 3342667) (lf 679955) (lf 679955)) (node (lf 33538393350157) (lf 13423247412) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107586579) (lf 806221308240166920) (lf 6107586579) (lf 6107586579)) (node (lf 13503584176538450182222) (lf 738668411596603406) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 981886983952629915) (lf 3473791) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417827) (lf 9150359763266782461976) (lf 417827) (lf 417827)) (node (lf 68725718605853) (lf 98418102501424) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943288) (lf 10737909792) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140627843104910) (lf 878307491996762156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311931) (lf 7895981169550786134046) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 78074452492296) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 140749300564016) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 116558433779736) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147913) (lf 1135039059573309492) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 8191147079233580695564) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5838725143) (lf 3211615) (lf 5838725143) (lf 5838725143)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 16376307922) (lf 792710508217499660) (lf 16376307922) (lf 16376307922)) (node (lf 2023669) (lf 999877188910710798) (lf 2023669) (lf 2023669))) (node (node (lf 6241394717) (lf 14228676692) (lf 6241394717) (lf 6241394717)) (node (lf 93696104730989123072213014) (lf 6346391615862070296604) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 974928) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 1062937480238071840) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954585) (lf 131954483036212) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570745373) (lf 9371756729744811786280) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 17180917820) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 127558247841886) (lf 286731)) (node (lf 24741763391523) (lf 1144021520621748288) (lf 24741763391523) (lf 24741763391523)) (node (lf 12819325087) (lf 9298275998224501112872) (lf 12819325087) (lf 12819325087)) (node (lf 134706081079461) (lf 8191246156226359771144) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 900812294652502148) (lf 3424567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318121808009) (lf 94569274638376) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925315) (lf 1008923977697722454) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 999876089399083020) (lf 1941613) (lf 1941613))) (node (node (lf 2214797321) (lf 3342701) (lf 2214797321) (lf 2214797321)) (node (lf 855780697969049742) (lf 16107962464) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120967253) (lf 98416625942554) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 990876586591354906) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 1144021517937393688) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 6862999529118679597084) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 17181335680) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719069) (lf 11006509092) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1089541) (lf 3293455) (lf 8191345269503022563398) (lf 1089541)) (node (lf 99517413499043) (lf 131955758227542) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268019740704) (lf 954873083708735532) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108013067185963174) (lf 8117206980551277395980) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9961593097067773902854) (lf 3547567) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12550774947) (lf 13423181868) (lf 12550774947) (lf 12550774947)) (node (lf 6375989263) (lf 1080987070233313366) (lf 6375989263) (lf 6375989263)) (node (lf 139104127590573) (lf 1062926485256241164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590831888008332066826) (lf 3473785) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030833321) (lf 6346382606463792283672) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255135771) (lf 12013830180) (lf 8255135771) (lf 8255135771)) (node (lf 991351) (lf 9445723842328297963546) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 954870334661230632) (lf 105014166282383) (lf 105014166282383)) (node (lf 9150449853405299277976) (lf 9298167905236374257692) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 630578718649188360) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153061709118619870) (lf 999889284612472868) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1062970465721352284) (lf 2617368583)) (node (lf 6912598055) (lf 136355548954691) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 8264979113515059462196) (lf 811075) (lf 811075)) (node (lf 132506789404873) (lf 87970325725196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3557007385) (lf 3260753) (lf 3557007385) (lf 3557007385)) (node (lf 59927477723173) (lf 105565599039546) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 98415417982984) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538181550126) (lf 9529950222) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214830107) (lf 13087473688) (lf 2214830107) (lf 2214830107)) (node (lf 1466531) (lf 900825488791437336) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 1466428) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284712) (lf 10738073632) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342749209) (lf 131954482970668) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064438813) (lf 8265006123018195828766) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510223393) (lf 639585921259388936) (lf 6510223393) (lf 6510223393)) (node (lf 14167680482238421467232) (lf 1062946276331094064) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 9740061028098481635332) (lf 3359023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112224777) (lf 94568469331996) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556839325832) (lf 9150539925943575281722) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855486620552901755048) (lf 9395732492) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893319) (lf 3514795) (lf 10268893319) (lf 10268893319)) (node (lf 61026184060967) (lf 15302459492) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839151175) (lf 16577036300) (lf 5839151175) (lf 5839151175)) (node (lf 2007219) (lf 8707863079980758712334) (lf 2007219) (lf 2007219))) (node (node (lf 4093878285) (lf 15033983072) (lf 4093878285) (lf 4093878285)) (node (lf 1515671) (lf 6862945485923151052828) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 14764925020) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816731) (lf 9445723845626832846880) (lf 17114816731) (lf 17114816731))) (node (node (lf 123708011454621) (lf 878307492936286266) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899516968988) (lf 9150422822457658785832) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 792708306576998408) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 122059079008326) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 129757942218856) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 126457260564582) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 1044909887320621064) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 128104447385737) (lf 13423149096) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 131956429357152) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399517284) (lf 1152998479011381260) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 101715631349897) (lf 3285391) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416605737) (lf 126459138850916) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549291054145634328) (lf 1062947928685772826) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 7852433461) (lf 120956614574106) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165839) (lf 878307491057238046) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 1080962877084827676) (lf 3825541145) (lf 3825541145)) (node (lf 123710025097375) (lf 135804584968272) (lf 123710025097375) (lf 123710025097375)) (node (lf 1153060609606975724) (lf 129753378816036) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 106501) (lf 3227925) (lf 1153042459476590672) (lf 106501)) (node (lf 125906229469349) (lf 131956428505155) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288670369) (lf 9150539918246993887276) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 639588120282644492) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988614) (lf 3260743) (lf 95668115988614) (lf 95668115988614)) (node (lf 128654538801314) (lf 16107536428) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972559) (lf 1135039062526099552) (lf 14966972559) (lf 14966972559)) (node (lf 8855504637150434525356) (lf 6493974567954688507918) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 3391869) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320616) (lf 6641584554839210524696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853147) (lf 990890335318802468) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 738678305187987488) (lf 2040055) (lf 2040055))) (node (node (lf 122606218076311) (lf 1116985074618228776) (lf 122606218076311) (lf 122606218076311)) (node (lf 11585104750433446281242) (lf 1144046257217454108) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8657838175) (lf 8190984947447971807240) (lf 8657838175) (lf 8657838175)) (node (lf 1148555360443547838) (lf 1062946276330930224) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 9597689991) (lf 9597689991)) (node (lf 15503515811) (lf 1135043458626453624) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 1080969475765305396) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 9445453618654073847820) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10182836931263069306884) (lf 3227993) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879686285) (lf 136351925076026) (lf 11879686285) (lf 11879686285)) (node (lf 8043744303020015894674) (lf 16577003528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314353) (lf 122055320911886) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1946378253) (lf 13087604776) (lf 1946378253) (lf 1946378253)) (node (lf 4094074917) (lf 1008916277895102488) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218715) (lf 135804450734140) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315186360) (lf 129753110380576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10625756950164884652056) (lf 1116999921649516590) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 6641602578033813061672) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025212065) (lf 8191047997842755108872) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002361) (lf 999895881682239536) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1188972293469052932) (lf 3522863) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 89464347826477860678582308) (lf 13423050780) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 647179) (lf 131954818678848) (lf 647179) (lf 647179)) (node (lf 1925227) (lf 108861046964236) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3359079) (lf 10671546503) (lf 10671546503)) (node (lf 61026049777679) (lf 16913072252) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631495) (lf 1044912087350706188) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 720660606801412122) (lf 2056419) (lf 2056419))) (node (node (lf 88521223397517) (lf 1966147) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466519) (lf 9150341751067296202780) (lf 1466519) (lf 1466519)) (node (lf 53332690034719) (lf 16577708126) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727732019293) (lf 96768029491236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8265006124671624773784) (lf 1116999922454822970) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 8265006128515753967656) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 8707655911099364409352) (lf 59930430971941) (lf 59930430971941)) (node (lf 141303419248833) (lf 140750776959046) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 140753327095916) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 139651400097918) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738222010401) (lf 8412526040109193527340) (lf 35738222010401) (lf 35738222010401)) (node (lf 61029942616135) (lf 990866692194926600) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887652997285959254020) (lf 3309885) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128105521160329) (lf 126455112319016) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465223) (lf 131956832010342) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399468076) (lf 990868891218182156) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 101165338640520) (lf 3359091) (lf 101165338640520) (lf 101165338640520)) (node (lf 1369129474381430828) (lf 136354877866086) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1794139) (lf 12013797408) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 140747824168986) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 878296496611885096) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416622745) (lf 1080969474154692636) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 140749501890640) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609204256988) (lf 990882084149657636) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11074084997) (lf 3227927) (lf 1153043558988234832) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 1144037463741677664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194036617376) (lf 1080987067414741036) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738601) (lf 84671790792716) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927837191354310790) (lf 3195211) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 22549241934) (lf 9372081019704308629600) (lf 22549241934) (lf 22549241934)) (node (lf 69826438324327) (lf 738668408241160206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080969475564863656) (lf 900814493674995736) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698569883) (lf 11811577904) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929))) (node (node (lf 122608365592719) (lf 1135014319756378152) (lf 122608365592719) (lf 122608365592719)) (node (lf 1126004372998078618) (lf 7822176178857304195102) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329633) (lf 9445363544462503018504) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 122057602613296) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 86871619387416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 131954818580532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 8191093036038052151308) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182981059645553131524) (lf 3277149) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 15906218125) (lf 125357211287616) (lf 15906218125) (lf 15906218125)) (node (lf 761941) (lf 806222408020246540) (lf 761941) (lf 761941)) (node (lf 140753663492272) (lf 140747018862606) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 51129237069837) (lf 13087703092) (lf 51129237069837) (lf 51129237069837)) (node (lf 134152768102578) (lf 1135017067461705752) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709890928797) (lf 13288529990) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833451) (lf 891800694532128800) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521357631641) (lf 109963242922036) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311901) (lf 7084360464600666636328) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 6493992579054663139336) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358969585) (lf 14898937916) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 110511187370117) (lf 3309873) (lf 110511187370117) (lf 110511187370117)) (node (lf 89464347826477860678565896) (lf 16107405340) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695949) (lf 9371954901322555981888) (lf 1695949) (lf 1695949)) (node (lf 7449960547) (lf 127552744914956) (lf 7449960547) (lf 7449960547))) (node (node (lf 1253401) (lf 3309929) (lf 1253401) (lf 1253401)) (node (lf 11142328850567594819598) (lf 125358553464916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108003719927611542) (lf 806234502782550030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 8707583863400931000346) (lf 1859763) (lf 1859763))) (node (node (lf 87971467575436) (lf 17047249022) (lf 87971467575436) (lf 87971467575436)) (node (lf 1368215) (lf 6862963500321660567580) (lf 1368215) (lf 1368215)) (node (lf 69825364451415) (lf 16577790056) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727329366109) (lf 8707655926492527198244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1335331) (lf 954870336271843392) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 954873083440300072) (lf 4228243487) (lf 4228243487)) (node (lf 13134604255219359170596) (lf 108860778528776) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 9482770506746634698944) (lf 15838576720) (lf 9482770506746634698944) (lf 9482770506746634698944)))))))
set_option maxRecDepth 524288 in
private def p37671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9422051d589961c0a8b9d1730d35248649086e4a3a70bac130831a91df008c121484f91de213a8e8d1a30952127c80051cf922e20528e6c4e51601472e26f854ea393063c8e3c5b920d9471646d88ca920f241c49988caa3870e948e0c43f06f6047a8dfc811106b24cc41a51bd81fe07ea8ddc37b087d46e6410917b03b946de08480d8906f249441b51b5821a01de0198076a367081412251b188aa1a2c24951af83aa46b6420893110a1441e2989106a35705948d351a991a621664518858a1c31cf487051a7884207628d2c2eb031202fa8d1cff509463faa8d0c0c501ad467e1d882baa33b14f40a3519b807e045c149808ea3331bac37b879ca2fb01048be519788aa1c0a8cac2db168d464e10282b4a32316e408781dca31f081411f518782ee461c052489b9266226a8c6cbf107822f928c5c3a5087d46262d88550a30f120c0a25185806601c28c1c491057945c6020820522e1460629e814a913b245c44e50e79146209223bc47708e6439a8bfc057017545f616d80aaa2f7245c42b48db9266236a8bcc1610b8215428bbd161003202e28bac5cf098945ce48588df0aa145c616d823ea2df14c42d2516d8a6217542d2516b8e461e5a8b4c16d0aa145660189158a2cf1734262516580ae02e28b1c53d0289458624b817d0149457e018809aa2bb1314191915b90fe23428acc475226d455e39e87390b514556241847f0e7a1ce42cf5153840a00b28a8c3750dfe18ba8a7c09910362074498893310822044097800900e545360188072a29705448a5513da27a127c2518ff4a297445406290e4908f245c4235149840a0af28a3c5cf1c9d45162e091438b9e3d4289ec4a3094a44f476e51418e3a330289fc26b212944f60319123094611fc2e78f59227706c405c5139840a090a89bd12b013544d634d91338b4e2382898c43508760e12897c481225b0d441a7802ca257417c34d51298db609cc60251278b82173c7b651258b823a62849c03104e6424a891c4a10946404a890c261064521fe475887ea23f06c42d0511d91a6238c25e84730a9d446e88d911d0b6a1704826511da23640dc2d6903ea23716dc2e685c32065446600d9117893202aa843c495210d4456048803702c60262889c1ab035e0e12888c5c90989243601b809f20be1a622d3c8eb1219168e2d384890b45443e24584910b41443607a84fca17f1ce420890be8f671ce43d9510b86960e7c1af510980e2209e4138931101d441e2eb856c918f231c23e51058136440e25e9101904a228c46950a18e6e4282865c0731027249440947578e6e1d5a49fd0cb127d43fe41490fd9266241a83cc73720f143ee1d69078a1f3199487743b5868a049c1da50f7868a0ed287ac36f06d60702879c8a521e3250449f50ef8e6e0eac3a850ed8a5a066c09750eb86f6111a874c1ef0889439e062812ea1cb04bc871d0631035428633490a0a1c3132c27f50df916a249441550dd91ca24c446448939282224a86dc2530c6143663018702a1771cdc1d590baa1af1cdc3308750a1ab1cdc85d50d38746102c1998440a0df09dc1b3906f10cd429e0d08367214e2132444c1731c85202e4058888a1a31ce43b287aea19f056c77c50cd86960e6c392835ea1972504493486d923a21b2864c8a9125724b449550c78e421e621b1c34b06c543163b28796910b0d2c1cd835e838f221449441c383860dec0e350c3903a24cc42950c18e4a1e62456c80b115923ee48e88fa923f1cdc38f83a10ea12036406891f0dc9221649c8884a17f1dc43d9488b901a222c1b3486b925a21aa47bc8a5128223da85ec25b0c6542ee38c8750a1731ce420a87b4a16f0d3439c87710e050d861a58360a16b1d741d9c345076542ce3b287b0a1371a245a3c205056d2d065a3850f1681330e101825e9073245c41c4cc18996139a3cfc53702890d761a5835c8f371e7c374879a96e32dc45ef83cb17d132061ca838f17bd186639b871b213d10be1f9842f06ce41bc45246138e6e426a224c73b04ae17bc31741238c261bac30c411b82460dbc08d444588920dac22248ff8f22200c2b383ab0e3a1d5221ccc8119821efc6614433887210cc1c24809901223fa858c2e70932010405350af87460a9c856c379088142ae1d38756a1530d9c43890a7925a223a230c45108c1429639b90a187561d5a275d0a106f61ed2272c4e50dda13aa851c2e1014d251e4a38873923a21ca850c73909fa1be43d742a984a618ca152c2a506da0aa284fc3ab0ea942761d68756a1370eb43aa509984b617ac31750978e361d3a84ac0390586424e04d9091863a423e40e893310f5423605c80bb0112021c07c841307524162845c82111bf245c46f5089806a09bc03950878d12124a842c20b0e05218e4758862a10714e4381508180a241fe17a90768137024404d507d84d241ee0258072a0f31c643a95077812602c283ac305017541ce011801d053a0222838c939124122c649888b091070d9c441906f9282222a836c10503ad41ae02880b0a0d30a5c04447db882e1d943ed50679262209a832c1150709418e4988840a0c3210c4998828a0bf24344758822a0bb207c42fc92510bd416e2fb86988fb71ce42cc87db0f65416639d82530709415e2088771077d3296129862e96c3143c28a850916c2329482ac0f109f9414e14d82890709) (ReplayFast.packedGroup 6 0x419608b906481fb13e407e52838a424a0a953c6150d754a968738098a5471b4c30586b6a5430bac84d529f881a479a94ec58911d222da842c13d0a7e150484282baa53710f42ec833b067e0c0c49b8115035a49ba94cc7230f314a5e458880ea52b010417080a2a5270a5c0425291818a056c097528f8ee60efa07bc0f301ee00b2946d067015d4a2e273856ea5131de434f528784d200d4942c045021a01ba941c5ad0a9d4a0602e802ca4ff07fc8cf527d806a09a4039527b818a04ba93cc4f1101e22c422d527788fe0292939c04124e549d690e8084a4e70b6c0515271808a41fa937c43d03f549b637c84fea4d70a7419e5269885a22544535267860a02f2932c4b500c60bac05f526391322522930c69b24bf11ec2a8525d803a0ada456c8ad0dc9496e48c86caa4a7418c2939253025d49660b8809ca4af20fc4a25255a0c6149c09992538026216a928c4df0aa9493e293924d818a04ca925c61f08b9492648c88b8a48f00fc1478084a48b00c404c52438a5a2442920c301070948fe02280aea47b0b2c8af5219859643b2908c04500e145660229076a2a7122c15b5151896a018c05f514b9aae43b601b809aa1cb026c0009076a11b014477bc4f108b508061008366929b0bd4835494b83361d1c4a0c009015d24e633c82f50d9924de1438299070924ce028845a926312d403180b8925b0114492c81b20ce41da491c05d08a2454a490c031243123fe24a88fe923b015c8464917812a452a486c0911219244601b90e49207127c90848fd893e12fa47ac2cb22b122be16a923c8e8f025487644eb8e7213aa313c7330c4d0ee61a283b88e5f1cbc3a347a98e621ea23d3c7310f4d0ede1a283b6825b02540964133812a04ca098c09502611166225845888bb112c22e412f812a04ba059c09301650d661a18358816b024c05a40af812602ba22dc44b08b502660488098813b024404e409f8122027a451c4b71ded2266457889890ef22bc43b483f925a20fa450c8a31141219645188649097228c425483d914620f2418c8a31061223e499888e802f24cc00b485d92662172100c91d040123ce48e88f491d724e4490468392721a0a472c939126d235e49c88f2912b24e444a486f928221ba46ac8eb1299227e475889e918b245c4a544c9924a1322074c92501d1230e49288fc9183249446b48b5924a22d242dc93110b520164988804917f24c448848bd92622392372c9230dc91a0e481868289932354264447d918611f2448c8c108f9223e45f847c911b231423e485b917a11f21b3c89106cd20fe4478366900f22341b3420190b60802074c83f01d1005e4038016900b201400b506b8956024c83550fb8e6e43ea86dc73b21b54436269910ca1671ce485950d78756435a85ec73b2179434e3f190d299030e64640509d8e6e427284bc737212d42ae39b90aaa13f1cdc84f50998e764262154c73b0551119622884648f5f1ce43d747b78e721eda3d8c7390f61135e22984d68eab1cdc3aa47518e6e1d423a7c7370e9d1ed639c87b4819b0d4406647538e6e1d4a1afc34b06bd18c639d86308c6b1cec31a462d8e7618b2652c73b194918be39d862e8c671cec319446388a2118a22fc45108bd17c622a85f0a0ab1cf482a44fb8e7a13ea281c73d0a0513f639e84fc8a031cf428046f58dea454284dc2dd213518663308618a47b0c140d280bd09162d1a91dc063096a41d248ac6cd0b162454474c91711d143960488157018a439404f523985aa2d1a91bc2d5048548d611f87291109468e04d881d903a24cc8d152018a6a4802919c7431645454e01f9152a46311fc2448568a45f0c1c1c2491991d62462916c2d5060a081415a8b4709161a341df80bca4571e8c366511f896e14c42eb911e81cb125c90f40b180a2024c2258811105222cc0388073015e02c422d80e507fe092c90c52298ed60aea913c093102220a403880af01fe06240fa521d80b24872912c61b0cdd488e24b922182fa487e16b80a8a4230244908521d80b60e1290dc6790d9948668a68071072e41ba90bc61f0c8121c61b3888f125a21c417e520d8066483290ac49702fa484e01e80a4a42300c4908481991462062908c099104b209445188d3097d483e0bc879ea41b0434038520b8b761302047c29d011b023400c808ea4131e042a8520780964532902c10f0b8a0772838c04b23bd09261b386e520e22232120c249003a0902901c1b5070948062998702a39f002c037429f853e0e12421c9331085215e8e78856a3e30e8c21f4f498e92200a77bc53d037647c2726cef71c9a38f40aa8e709def3bdc0a8816b1e1d3bde7a4815f1ded47fe4088d57926620726aacd551aae0e128fec453092547ee019907aa3f3012c8fbc03323bd47d67ee87791fcd47ce15e9057869a415a8f8c14523df008405c4f2d9e5a3a640b08e449e5b05740ba8f2ca3db1e0434d514f8062453a8f5c2ad092547a6847831ea3cb0c341c251a3902201c277ed1a30952129c8094e51881247940e443bf869a103c1df4e3b9c7605a40a9816d1c8538ee728817502c238ea728ce5102ba3bf28b9c47508e61e048b951e7869a0efa8f2c36f087d13fe39e84fea3c745ec0ea4841908203644988832a3c3108418f51df821e01c28eec2db23b7081415d51d982de05cc7464881914622028ebc1f903ea)) (q (ReplayFast.packedGroup 6 0xbd49ba545987760ef43d8543f9aae419ca1f8098a8af00f49be54558f46162a895d12b013d514e29e81a90b41514683292c8a523149c948544f85be513634482baa897137c94154499142238aa23c84b11c551160d280b8a88700c40229159015e453403883ff01c60c4c1258920a883208c417809b287f0004057543d804e0aeaa1dc4bd2873232ca1bcd57286b00dca19c171013150c6025845aa4ef00f493b917ea6fb12649be542f849a18ec13d542d847e090c32c891e8d7b1ed43d7836b0dd21d4a35ac6b5090a1af23b4c25b0c5d0956016912d04aa0e123b3c7670ed2124aa15c6a70cb61842a14c4010f4d509e24b817d0ad1427e40087ff0e32427a9d6c0390bee4eb2a12c76321ed508e20291e6a843018c25a80baa83f1f6420a90b2a83b1efca0dc3f70859506609b83bea82f129425f93c720ed1ece3b287b2a31314848c4490190962402a0ac03905a2026aa09c4a3097d504647e940fa78e41aaa06c04b2817501c92554098c86202445c522d915e48b2a03d3b711f9501616a8205092214dc29a8b4705760c0c8f3540385c202aaa00c16b276a4f0a9ffc4170f6d4ff62e384baa7bf05dc9ef53fb82f602a29fcc85b120a1a6a851c0412145167e245910f0b3e105c3d853f790da221a9fac1b103f54fce29893b0a7e305e49f7c5370ad14fb646b8868a7d70e2412453e7a7ce44049e153e9a1ce44729f3c03102d602629f2d3bb09794f8e0be9328a7c314dc0a453df835207d29eed28d101d11f623e88df0a994f6e0d281f4a7b31cdc33646858d7a1adc3b38684a7af00dc0ab80c50132206c40f88b1106e4f4a9eac17927994f4e22d93730a16036289dc4b722754f460d881f8a79f1e442ed856d09221aca9e6c1a903f14f2e08680d8a79310f419f53c79062234a9e2c85b11914f0e2e484bc90cb219448753c1919212ea9dfc03526724ef647e93bb9032234a96ac03125a94ee625d93b7916a23329dad10101314ece8e28554a76312dc2d053af8d32241c47e53ad8d32417c04d53ab80624ea647e910101354e9e293888ea55b031495653a5863a02cc9d1d06710f14e862ea856ca73f12cc230539d8042022a92dc53d0391223692d888ca7371dd435d52d189324b429ccc2d7273106f60de80b8a7330c1405380bb090a008c15b53778a764dda9cbc5a711194e5602884ab015d224645a8890a72720c499d5391a2ca104c8bf538f85ea02ca48ec4b500ba118448e845ea0ff12c483f538d892e05ec052538b8ef2172c2aa5389871e1cba9c3c03d26dd4e0e9c180d8a70b15b42b487230ece1c0a9c1c00900e11dc6062934e88231dc420887b0a66748fc999882aa70312dc0dd9164a6ff23943c1537d85ca029a42bc85703ad4dee025803324964a5c8ef53799062238a9bbc68d09254dd60c584b101661b2c48c882ea67f00cc02291df1022203c4219067267d4b3e42192cea6e7141422d537185ae02aa9b7c2d7014d4db645a8844a6d7125435b5369a1ce027a9b3c0f90a014d9633c8698a6c7015c83a429f85160a7a9b0c6d50d714d7e18292cca6bb14c4843535b895a216a917c0b9245e02ea9acc83d11c54b9e10292e6a3cb0c2c8f2522f882648ba9abc4d309fd4d5601b8098a4f341c402584a724f14cde018933720e14d4e07f81d686cf23cc1b35351831e14b448b46e591321b929a7c18f269b14b409752d582c64b548ef524b8952492a901c1b924054d2e8d681d6a69317945895347804609129a2c88b10ce09f28dbc4df236d4d0e8bd882ca683019c1c2533b895e4cea99fc18b08ee02ba99ec0c501b14cee0cb80aea46f081491b533984de41ea99bc811266b355c88a53339026477a998c2b705760944997c40d061d4cae24c932aa65b1264173804101554cae16f80aaa653126417280a8a64f20e441045f18586026a105c20b0be14bc638f92f09223066c4885293807e4a4a992c71f06bd4c8e2789310a64302240119302a63f12bc0cd80b2a63b1dac1df531b836212dc8b2531989e24a0c97e9310a62f14b496b53158bb615b2989c61b08c94c46254861f08b11a1e34386858d0a1c0a97dc49525f54c3e344930da1360814985c2bb081a0c3c1b6825126054c263948362a60f03140ab8746a60b082c30a5303847e090c307835ea6031b5497fc7910d714bf645a88dca5f71adc35d87910dbd4be631786fd09f94bde2a083bd02914bd616c86b6904f49c4413806ea5e7182c24a86d305c60a4435e867504821e4c3c892f187421d4a977c02704854bb69509076a5d70e841af52e9a1be41aa970c2c304d24b82973c2dd04854b9629a853723cd4b8e34482d9056d4b868af92df903e204c8da481d808a207296ec53f0e054b6e24a86b323fb1e4c3c5920123fa1c0a96cc18925af055c93d481d806205c4086881d01314b568ff8098a5a7126401e92d185be029a967c8e70b114b3616c829d0da60ce2965cd57013d4b2649b8084a58f12543c886b2a58b0e74395835ea5871edc3ff52c19036027a95fc80310021d943db52bd88221dc43db50d98c12436295dc47f09161ada47dc8fb06cd4ae6175831ca56f02e402f8384a56b132c27e52b3a3ce1ba437b876b254f4a9c35c5271896249c2865d0cb10554ac6423847ca54f1b4c95352af860a426a956c52d118e212c09752ab873a0d7a954c5270265) (q (ReplayFast.packedGroup 6 0x16ac26288c920ce18dc83b82eb0db21fc43fb8af5066a18fc16a812315dd46162d58fff098a232445881cd1c120ccc01e808900860174a968ff2839b16ac7ff83332a7e3b6c2528045098a232c4648d5720ce41dc17581cd029a46149228e81152e0cd4aa2c26f05c23e5aaa1c04523ed461631b87f70db10736a9f8edb008a3ffc25285ab098a232483380af119a204c8c280ff031218dc0e68f5703e629de21e86d8839b073453b5185808a4612aa0c1e703da02f405c83250032028aa9ec6372a794cd699a88caaa7f18dc199953d8db21fc431b8a9715ea18fc31e8aef15e217ac84c94210c5954ee3d18af891df00644775539905e24643665537804611242305339806a4ce2a9ac4a929e154ce01f9236aa630174230552f8bd618b2a93c74315e90cce1998ffe90af4a5c03a433390ae3d5c1948d831b0e549c704828f050e3e5c76d83331d0200e425284bf1196355c04d9529859a3f8aa1cd439097d0cce6c38d8310ae3d5c194832f2a4e38241438edb094a0a641478333007a48540519009029a05dc7f1835d1e3654a442b8f572a4e382490a952b8b824022a94c5270976232c46d88430aa2493c3ba83b107a2308aa93c8571eae0ccc19482611b06361ca938edb28423fcc24f804b2a5212fc46488cd1162204ca9581f3035606bc82990172a5b492c80e552b81fe01daa94c3292a4e3b6ca108ff3065e0534481925d1d01549e130952580665482a91c357159954862528045097e2a3e9dd807290af0cbc19482611ffe2a3c70488571db6129425f8033008a2334409810500dd453625f93bb2299215e42b8e81240e50847f9520791fa4eec9034857aa42006405d80b708fe12dc0c481050152404403b814d0b7a215aa90c0a708fe02ec02180631fe6547e47e8ac9919a204c8fb4a8f85320a3c7ff8333065e09842e78fe315922ab45598425203e1fac55c83d9151d2b267f18f9706ba0d5c5628ac9084a0f7480f87eb1599547630f846915e141ee025907b252e492aa8dc5af1ffd0a1e02b8299050e444c05b5519a1220272a8bd4371051545624b817b2425544e06481a302892a3e5548a8f2a230e741ae550f82da469aa86c283040608faa85d08b01395426147833eaa0f183c3038702922b02e405d818905d62452a82c4b70171540e25a88d11192246445e858b0b0e062427680bf08ca0bac30d86ce83c7078c49855018c361e8436754818b5e520289ec4bf227a1312a7fc7810cf244aaa7ec24d29f7179c31354f989461302499c4ab12654e662e7810f2989476e16e91da928b25143d4525d860a49740538019003a454c05d525d860a11fc242925d27314ace16b84990d12029c00e82b705760c0c95954f788420c8a9c9d08d00a24e4c45d529d809613c494e845a825f149c0aa812ea9eb05b42d994f38a424822a33c9070d3124ce458906700a224cc05784ed28cd53c6025845ca9df0b2c04d54ed829a0262a75c0b903f6017c0309130a9d3132ca73c0f909f9539630586b49673043c59c52a58aa24a9447154e38a7a13dc06584d6a9c3173c08794cb0989537e0d88930a9bb164c5ab54db806253129a0c0652681440601b8099220223f29f7c17b27dd53669f68600a9af0d5c1608b7c8987173426154d582ba252aa69c8cf097953468818098a99f01149064b3186ae2cc2a66cfe302ca3d5aa65d3bb00ed532603184b508bd110e1d2844289ff03c427f54c791ae24a2a62c045094a530e9f28070a983011445554bf9502143c53d54bd88ba4edc25f54bb893e173c25e54b98cce0a92a5bc4ab126552d617a831ca967129425e54af821a52baa58c19b247d52be1308076a95b0104a55c2db014d52a60b794a7859a027aa52c49702fa02a2a51c599082f105c3da539f9d823b6c2fb8ed89e9313fc9cf84fc989b080c246803f00b600b2616cacb15c20f0456a4c2587b60f841e78c4c96ff2dfc60a8b7d07822e0260acb7f078a0f2c60b4b7f96fe30541eb8c24984f1e3c7a44c23a94630b461183c1184d528ea518c25079a305aa51c3c707b230528d1cfd905923ee2455c031234521ce43988aa81d703bc075802ca943129483b549f894a4426022910920ed30361358c0ca93b232425f549b8bee39fa4a5d06320ce12bc4a55499908e233aa4bc825013552561358357044d524e3019200a9234c7c3a3882900064b2aa47c0f500595236102803f0489522e12286eb06bd3ede025920c9eeb0b4c1688f749f133e247db82cd1efd3e2616382c31f115226079802c99331c743aa4c958f0a323e472894296ab2d546478b570a122d72647c50d0a1632625aacc8f16aa145464a442f862a092c2175487894a02ca601c5f7180502d602884ab016952167fd819b1da5520e2da94818942130aa3fc27304d637a2a3ec2cb1cb30b141648e58a7131c349c4547b901624f25d9c63d176551e64498934a8e351c418f547782ba0272a3ac4a5097d51ce0328460a8e3452c43d546f808a505a830c5f71a5d1d1e98f90610e8d32766028c9d0c7e3282a30c4df28c151b633c84a310b54a36022928d103551ae0c484ed0b194f169e284c0a8d30b2c34d546783121682a32c941025d518e01e8086a8c305c4a1a908b0a9d517e8819114a8bb1484250888e90df21bc433457180a211722b5c56b090615c2a2dc5c109794cfe0a7933ea6eb) (ReplayFast.packedGroup 6 0xc2c186820523ba05341d886db277a062409b8f1b0a4e04c442388cf22794ef66c18d870172017c1c282950486196c9de54b9a95a50760e693db80e63f0c7cb826900d60434552ca65154a2a5a5ffd3bb09892a3e0258a8e96a712d4031893108be06242768588954f402403981cd1f863e5c134806b09ca043426f8b5317fe2a961d4811f06fe0a82039cf97006a07347e1826900e63ffc5528e8127b63b6c2da9011154e40242e48f5729be44ec7f98043151f2a3c47e4aa7954e2a7e25b8a9ea7b707347e1803504d25482553c5cf1ead2a960e68fc31ffe00d41349095240e54841758ff328423b6a54fc1b122ed2a76938901c80e7073403594b927b601cc7cb48f7873e0d721c9c10f1ead01ce01a81cd1f8609a454d8a9d1ffe131446888cd10fe204c0398077008a01240258edb1fe65084175831d06420b041c986db0dba18dc32787eb0fc22a7c5528aa7021e53ec47b941caa7304240eb545f8b7a517aa81c1cd2a06119c36d5503a84224c4209818905d6018c25a81cd1f86360c230891d04b600bc01e803f1d023e5ca81808d04c24252a81c1cd1f860b0c6c18d8701fe41947ab8163013e20848bd81d70b9e3ffaa2cc06311a2540c48c847b0d8d4d26a9c9076a62f0174044525187760ad2199c051249509f602b927703be02da0e6cfff28b212fc13e8e81039a0ccc70488cd10263d5c92e95431db50cce13e8e8106664024536c497270d073e06288351086226c06b812d039e0fa2199c27d1d0200f40e68f571fc64c5c7ff83330a8644442e488cb1192233446988db1162230442c925d05ae4e1c76d847f094a40749a486d7202e29b492885711fe6017404284e501fe137c0ee83dd15614d267ab8fff0b92150c7f1901f0f361df49a44a6d8c36187c7f9805d08ca021427680ff09be145a0e6cfe3262e09f47408fff066629b40bb817d1e364024a9f8f97039a00ec1ab8e092a82232c25f948111fa12948088ff329be3b6aaa0c03d018a20d442180d7249e03fc1d8808505ae4e1c0118485057554fe8518485227a54f64658843249e0ec48ee41cd80d607342388fff04fa3a04536817d201205dc78d85271fc64c5c36b901d203e54b625185c70efa4ff4a66d1c50aa129b613e8e81262e0734199929514da3e5c9ed8a7d042a4fb616b8a6ea7b7196c091531784fa4c5c7405333808a4cca98bcfe3299a05cc9119008a30b05340a781671e3640243cf8497003602aa13ecfff04fa3b6c25284bf1196355c01b8099196305bc7f1427d9ffe09f49fa4cab89e22c12603d335098909f67ff827d0b56301c704931b00ae404425084bb1196210c6558cad860a02da655d31b19564042603c27d0b5607347ff806b098a232c4648d57117a49146038189034a06c478d901102be14b4250901d2012162c2ed87a3203d301e498846a84fb3ffc13e8031180e131446588cd1aae204c9228cb101fe01c40258ff3126206946564cb1829a4f6c656cf1b02ba3f8a603d1851ffd09f67ff8e09263640442da8fff1c124c6c80884a1039a12ec465884304fa4c6c8088057180e32ae0c481a5262e3c6a603c1fb065602da13ece0900ae407498d901106660c446c18d87022a045c91784b51fe611a428084f10c6e196c331864f195632c46038cad0e120e64312862304fa4fb42fd552b8b82137c642525d85ae4972a8dc03d00ae02229fad3f528b3128c80e53f59eae4f3699a84be957b01340c880ae839b2af47ab81cd1ffe173c57652678e3e442a55ec1cd1ffe0ccc55e8e81152e2bb49338edb094a4f3480494a5242a45840be83311c1200bc0fe81f9008a03fc0c493dda7ba01c29e6cfff039a4ef62e08aeca4cf3ffc9338e09277a40440d884b722ee54aa9decfff0b76546c80f90090dae5294aa29016957b07347ff8aed157a3b6c8c2d2671c124ef48c281b127ea12dc19580bca77b00c47ff80ff279a404489d94df00863fcc9de8070a79b16d47ff5267a63646162da9010957b2bb425284bf1196355c01b85cd0b6a026480f9011029a055c21e93cd1e3507367ff8333039a405c36b8abd1db616ac26288cd1026232483388cb1aae407425191851c12011493391f71ead499e6c28d8124ce3a04018809b2a52510a933d01f05ae5294a969008a30b16ac26288c91162419c4658d57203a02348c28f5703e2499c74092152012139426f8ae8a4cf16ac26288cb1aae128c80f943b006e026c80482bf0bae0cd480890b92a75461680e84a324ce4074010804300ba02bc83b933b1fe606240c5901108ba3c6c362853d0296516457c4abd8b563ffc26288cb1aae0ccc8c28f57157a382402b9267811200f4a9e4abda30a3d5c0e690170dae407c55e8adb084a3f8a55ec5ab1ffe131446488b1039a405c80e84a30dae0cac55e94211fe6012c22e86c515f2499c20584b70f6954f688a8e80a4cf2be4a519266a30b16ac7ff84c51196355c0e690170dae4614740953d286a4022a9ed01f203a175c80887a315f2528c275893115d613c47f95185839a405c36b953d201248548b08e09003204348c28a64aa7b407ca96cfe30a861df43cd8af6a30b55040f381ed08fe02dc19280a8839b0ccc0e6953d1db507367ff91851d0216ac26288cb1aae0734704863706662a5ca9680430002022404d803f1f2e048c10a8aeeaa5b0ccc54b8fff094a)))) (q (q (ReplayFast.packedGroup 6 0x56dca4c87708e8f0bd43a355c18966124aadfc03d05ae028aadec145091202e2addc2df2949498e931858aa44f011491355b98aae124a9b5c68926d556de2509584ab6b13b428d55b3808a4ceaad8c5210aa156be1718689254556b640689350f0956ae249919788a6465a3b8c14f0ee156a617386baab4f447440c883d27055696082933d829e4cf2ad1c03504d22a3aad0c71d0e9d567e46d90fd0a9e11ec34c559d8be64d92acdc0312b330b44aa75597a496565645d88192419564e2258521094e216aac8c813119a516aac7c04b1ded5636025958b903622c477b55898a9e1284a69c8df29a54fa62e0943502e2137c9f455878d120ada552c26f15494fbe02292d4a51f125c9f7414182824a3aac2c5bd0979560e25293c2ab0312bc0575185808a461483f557f899613ea9adc52126b555f6161809eaaf707942215571896618b2931c3fd0ec60ecc93187a6838f55c40e39388a9e716bca3688d929e53bde2538ef69c9b1d743c24e3b9c763932abcc72b221555de1ee86950f051c26384863f2aeb0e64397556187fa5582647cc8f0f0555ce33290a4aae31c341ac556f873655b639283608fd31fa41d39078aad70a3c12152c98f7e1d643d441ad835a06cc964528d894a4a3492255698f0a2394494534989624d2282ed05d0449559e26088cb1192355c83390e4aacb1d8c3d455638e563302ab0c7630afa1ea21d0c71f07415566026804f107d0e861d08754aa970e8438f8360aa37114422984feaa0725bc01651c1874a07ac8e05187834a05dc8c380a5004211fc05c4b118e862c42a80c3a502392bfe26f8afea9b30c8c847809ca98f1c743094b1f8f5a06cc2d24b1ba1be492a57dd09d214a0232571c83111d92a8e05993a3063d23c68ad831e8493062c0a880b31052355c4218099000604b20e6c5ab0b4901ce7ff80731c12073480e86db0dba128c124805d2a06119c76d88f12012516c46588d11192355c43f90671546404425984610ca250d45718e8095df0c741c8831e954707347e1907f0002128c17a80b31aae01cc7048197263e3d5c78d8aa301360c74740826115c700f40444aa380e6382415f94351d0200f40bb80a291e73f8c1638e8091e307347e180731c12540c76d82f508ce128c4788f57282601cc70492151d0207347e195031db6232c4648d5720ce556487248f1839a3f0c0398e092a063b6c17a805d0946173c26088d11192246483380b30312065c80884b322da5404230470b85824782311c17b015509267ff901d039a1b6c7f986dd0492188c76d4625858e05d404e4623894601440e68fc305ea41dc213d067119223f2124c0731c12015c7f9954b1d0200f4aaf82491eae4c6c90a811520224024272850109e2137c57d424980e6382402b803d2abe03fc31b84a3039a3f0c6c28d8104923e5c14b951b0cb6198c32795610b9e131446488cd1162230447986250c461c2c28d8b11163613cc3fb85fd15c623c420d842711151c2e3dc870b0a0e116c0298aa30fee2bbc1cc956295df1cbc493892f111621b420d827b15292a8e54d8b0b0732536413d424980e6382402b803d2abe03fc3dc8637094607347e18d851b022bbc32d86670cc6193cab085cf098a232446688b1118223cc311824915362c4458583990e1617eca63872e84931ee43fb87eb0fc20922479cb1f0a0e1162124c6250c4623cc27784f30a0e2a8c5718b2b16362ca41c8841b0eb21c5412448f388b6146c029870b2aca1cbc493892f111623cc20d85fb15bd55961339563872a2a52577d56300e6382401e80570c6e128c0e68fc31b0a3604044865d0ca219942e78af515de2bc42628aed15d21c2c2f3862511921fdc28385fb11622b6c22d88f10836109c029888aaac71364ab0c0731c12015c01e955f01fe173c26288cd11a6230442c851709e240449c084b71e3602e40c481d7029a055405284972011557e04386670109552eaa581cd1f86355caaf8f970be300e42f8555f9aae00dc0398e09052e00fc02b809b057e0814121865b01114536252804504e64532aaed2712ab7419caaac8c9282501ce0398e81039a3f0caaa9559858e3f8aaabc62b198555567ff901d00e6554e74095518062553e04d954d9aae552e4659412a197432c938554985d602eaaa3c26905860c8aaa2c2eb284155062e3943aaa7f09a418e553d80c600b2a58c2c7283b05bc04f53db858253da9ded27105ea298a902d067293901ce0e68fc300e63b6c54e8045230b20ac836c81324192a9e25794b0954b00d4a904a63a7460c72039c0731e36298c24b9009154e3f8a039c1cd1f862a947ab8073029a4ef42d5817b20123f8c082842103ba45ec467941c954f2a947ab81cd1f861084039814d283a234c42c920494c73f8c0e68fc3154a3d5c039814d277a16ac0358421154e402408281dd10a6210c3b890110baa43a408d8a62954f150ca568aa6954b01cc0be8aa7008252ac9de807303c63fcc0bb8f1b02fa2a9c804814d090a3ffca9e88fc80e701cc7ab8aa524e62a9a552c1cd22c201049ed4073a0da125c8be81cd1f8601ac7cb807304d20414552506da77a16ac804941d11a62164a9f906d039a3f0c0c491851fc61084902553f85b62a9aa5cc10508420772a0ed1111ffd41b60b3906ca77b507402081cd297211fc24284971ffe402416d919524e6) (q (ReplayFast.packedGroup 6 0x44aab6ec4a7081d5b6e139907aadb310ac0ee452b8d0214ac42d56d78a6e052a22ec00908b95b560a8934eada71c8430b5091a12253bab60c4a32d815b4634682b6ad9f0e6c1c256cd8ca21b6aadec82521d941a601f9068a30f56f48c356cb895a103ab64c10d02b60362b63c4b7036202fab62c5db0db95b0ea239290ad8319e436556bf831224c2adec019003606940bb95bcad7b1704b3493c189464f02b5dd483276e3bdab5cc90709755ade832829f01095ad639e87390b455ace16487810d3d5ac625a8461126218ac0d796af83565ab614f906501195aae30f8642ad531e040b08550ad4f069490756a5919a520ab51c72906bd5a86abc835f0e4a15aab4fc5b5161d5a7622884b5284224c40d7911304aa096c8868464a5bb00fc08b92dcad37241c34f5699880e11028d0c153020a0d5c8d0569788463daa8d6d1ad2cad46be0c791af0ee15a5633c84a910b5223e33c84a9111d5a4e3fb8444ad230424b19568f82a64d3ab46c2c90f024fe2b45d17b10f95a265708b272d0f102c3da568589da50c2b41d3e520e15a062388460acff17ccb3851e189424782b3ec13f24cb49940ed567b890a4652b3cc00726b553de16494f6acd30254b3453a18a624e82b3bc2c92ceb1e04b39c6790d3559c6130913980820b6c89c566f85921e04930c16d24c159b604a961eacd711c4579480d901a249ab34c52728d9599e4649482a55b025495654f38a4253cab32c3d9038d598e064802cacc30dac08e565f86960d3c122565d8db62c627e8c5c91fa1596e01e84f4acb312fca55d15b063913d624b94aa820313c422c40e985260a0c1c240c38186014c08084f501d1478633c840e827f0b248f040f38176121c24584b7005a0af405b80f3027d595e0c7964cacab1e8490d56538d16575ab28c5bd224d49960c49264ac9f009c11f564d82a6469aafbc4b52bed592e1ab83e8a3db0b248f651ef896e06ec8f7814aa4f7053c93d56418a4e5902b24c905117e1b1a9fcc67927f12286450890eac8f0d4c06f56458022037ab21c49702f645f2b20c1550a9d188e24b8622ac7f10ac2df81d8ac7b2364a7a563b812a149c9e19639a8da23220e6c6791196244ca7c81cd0d9958de064814a839b1e840e6563582f614dc2b7563382ca0772420c1050ee2053c0628840ac63063c2968588a563025429692b10ee1003e42f800f044158beb178322a26b53d43c09134ac5f43f443d562d82f6587629b8146881f0254b0e41c5881210fa09fc40f027e0712a33d4672b6d58ae02b803f225958a612090cd067d4bbe00d92ee837b0d2c1a7824680bf017c0de562788a211b44b256258906124435c522f80c624c40d5922eabef1cec39e806308c94f660d28146a0a70b8c369860b05224f64120834b20a5522625184c286130c240d780b6a0ab149c2908dd681035084184830729be12d4031808108ce118422f808d0e76415438090649c23128c24f8e10a57710f47f35053a576414c1838309256e4bd621b829b067d414e05d80bd0672017c0d79052a0b31a2497a4f5f8946127c7af4f738b5e171c7b946f58e761192040d421061224c425a8057053a0a64a44808108c2117c37a80f920b1522614c829d28420c241838931096a114402b912d123a57dc232873b08925222b11c4690111588624a86b30922159a596c47f1659587e250961d8a5a216ab0dc10523ee586600480d6ac2f1b4ca7256158a4e148479241318a5a063c09856138d120c1415c561186a20d340a4504d8b7a174c826560f8942482ab06c6890d65582e25b81bb01714b7614980848a83150496e529f85764a7c15b560982ae0262b03cd572c0b232ca4056038b7a128488156018e861472affc4b7036202f2afec4b7017d57ee23f848b0d750d863948360abf31ba437b8614a56f444c95b55f78e7a03e41c253d98e764f62982c6890576476c98255f5917e2322915c4ad2455522602b893701025222af9c7210c29564e3d18b26aaef564c46446c388ea1b0aa7fc2d329fd525601d9494885f0e4421750858922421292ac09524a9494e04a9252a7271c3cabb50e5894a439294ec4a7253930962559392982b309460a5477893e4f0a488c52d12214f3e24a93cea75b0b449d6438f89464ff2103c2e3040d071e1c781c6963f176458f508d895642327bac2d328ed03f61658f7480cb019407e52a385c64a8a264c44d0991573e16e95ceaaf71024abd550d807e5432964c3f7259115c62558570aacb0ff4ab254fd8c7653f2a12c3fd2849493e0ad924ea3b71a248ed420b8d16082aaf8c0f121c1443639e910ca1af1c6c86b4b2d89161ae2573cb2b15ce1f2459655ef86e24c0a103c29d0da600fc30582410486080c10386b50f2257c401195eeabe3119c31a92f10cd957be04590fb0ce957b6259845126b957ae29b81790ad957a60f3920eabcf10ac18f55e5880e0c3aaf1c8cb2bc3173ca5955df8d121ae2aeec2970119576e2908588abb306240a546c38a4216bc361948121ba162aaebc7290c210d161a48345255155ae01f956a8c97069c21881f88bd717ac32555d586920d0c01b817101bd192e3258ca4aba717242a755d1820a035a840c49f29e12c6e02884ab16364202ae7c03f052e0814ae6c60b0485572e17a9094ab930eb43a955c7894a516aae2c61f1639570e2e79538a933) (ReplayFast.packedGroup 6 0x39da450c13701020c1473c8e7f00ae02ec25b829888871b5482c4299836a39f2104c84b11d904de09b89c5026e020402b84570952082418280bb096e110cba98b8484133e3c09bc137057e00e44508b8900ae0c1405b942122a600741048ef70532480ca098b8727692e2691d8fea914304dc45082cd2ea63d1a450c137059a3f6a28dd25311b1110e9e68f3a836b27249914137a47604dc28d88a11d020c1402b80bb096e39f405b8e4f2b6e232c42187711c7e06e40da893700ae02dc0dc82d92ebe0ce419a801d0daa110a450c1370946020402b8305017612dc45085751e9a32b47f748a180ae02ec25b88a0826f48ec73c8f4f0102146c7ff8feb060a015c05d84b71ff602dc0b181891ffa187c9218f1505b2584cbaf813708922e22788c48b08fe4c0277bc0851e220cd2656d60322292e1679c8f35139322d4b5245758946525c000940a8a3702042ba84e10a365ddc72d49c5a4763e3228dc2d10a3515d691d808109c24d8c251976b114215d49b285f7292e396a2bac4a3120a243c2d388b121ce23444e295b71c9e3d34048844b28da53e430f857508b1271673e91151ea5228673f8f5528be403a378c9c5042e2722280c5f7209913867fe8e791e9e3e3c22dc5f702c64132040d25d01010c2601d816506ae035a078c0f10a01020602b976d0cf2116c98d8081061239e473e8e770896520c46496cb195a38fa184d76d2eea116c02b830926365db4347976b2ec613848328307016e06240d28b852ede44dc490900c89c3015c270808126360a74042801b0cf21bc489b96df1fbe3f647ee844b2d4e4b0478646f19fce5dcc80a44e19fb644dc801445baeda138472d845b0a370b3c737445baeda138473c84a31c9e396c737816506ae116c36b8e852e422284378445ba6c6396c73783571c9e059473c85cf02125dac73e851b08ce12ec73b88cb119213c441a88b12c32116a28dce5b1cde0d5c14e808d11ee317a270d76d2ed65de47c78f4f1fb604241688163013e207c4608837103622c4411886300ae358c6b38091226e0d5c06b80e10022002400980c5018e138482e821d1e2a17d4b058ffb095a16e429588eb12521c2477b851b2ec23faabbcd76d2ed6553c16897779e66058c91d91011f195dd616982d11f055db6bb5976d26364d7c7ff8f971d0240447f182cd2ee705bc04f97719aae232ca41576f9fbe490c786576da6be3ffc7ab97291d0108961ab8224aed700dc01d8e5aa563112c958505d82de0d5c82e809eaed3241c9b257678c865d9646188cc80bf12dc02f5763860a5c9a9b1c4b726c55d8625a846709da5baabafc30525c557ce22a8481091e1ae4af986b6aebb00fcb97575b9086239c2c55759830e0512babc4a309423a9a79ec8f701193c3e0ab8f0e9e6b3cd479c93231e795bd60d5962a970b015c9b18305016e5c9c0f381df170a48c437c86e909cd32b60d28cac80ff01fcb7a5755887a176c0fe556d86c255b435a444388860212ba9c1632201454e9b1830522a545ae00e92e2a09b0b4433c890ca06717248264efb8b9640ca5c3c16302ae3bea5c2c48908fe48c48b5856c96cf2e1c5b3857b17093d2e59680b89e2303b4a804c9f9942327c31e8c049dff3d2c78881691dfd58062e69600a46b0a3c01f8205246a54caba8d715047d5d3e25893dc85030a341408384a4a30c0c928494183162504097574d919a459ab14c37f06da047212cc2e32c51095612a8259070930861ab8c2080db0874004806d01ad58a636982910c1658a4b0b574ba4524a7aba4c7190f315d1e16c86b8ae8b1df48c44eb5831e3ad2ba1caf50a262992ba0c4a31de148962f99224ae7f1df42aa573d8c6a19b2b9dc46708bd578e6ab95e28f0f1e1c381573985d60ce2a2ac4b10a5a066ca2a57378be654cab9ac19727295cceb90890729115cc628294b68f131e243ff46738e761cdc339572f86960d3c11f44c7898e56b2b71d0790ea61c742b756cf86965b3ab0dc189266547fe082961a83a3026c6ab88cb1036419c25291ff247e0744a59561b80ee5b8cb0d52d580864b52861c15103ae430c04c572d860a4542b95c1632c355ca699a94128de31dec21283ee84bf015c05b81a522fe122ca1083092c46007415e83bf0de21bdcb94862d04bd5ca6b91906508d2023253bca7706695c9e21e86d724d55c96b6588c8ae470d341a782bc9e4705d40ae8f22ae431decb39571fad825c7648c971b91a2504ab8cc3052bfd5c5e3bc9672ae2b1ca4885571391be154ab88c291007e4c5ab87c05d08c5082e3028629041554ce1479532ae1b19e434b570b82de3f6a9eec04527b95c26290854cae0f06240965639ac72504aa21d0671026510ab82c47b0a995c0e3bd8b24ae03196c04751378cf21dec89b56ff893e12eab7ec6f909cd5bee2f99236a3ff457c8ff9210adf3173458756f78e6e1ce440056f5a25a4192b79c4a5292d0bde25880451036207c8338813015e41dc17b8070ade31e843ff56ef8a82052aa7fc47f0b414c5e2339316924305d4a7f42f781c60ffc17b8920addb0b5419b56eb80c6117ab74c7310e661b1ab4ec41903b94b060ab96cb258158ae02b92dd007e4c6c22895f72c565a72ad8c5b32b615b9e02b9068adcb175c8b74f4b82ba05447a556e384c20d4c120561d82f25872b70c1790a6e4f62b6fc1710ef2))) (q (ReplayFast.packedGroup 6 0x2b2466c80452f0a48fa564c80f094a2b2468a804519a53456833834f069a0d44057907703120bac8c1814a959304bc66480451592560a407ca5f101e232468a95832a86336268ac8c914be33ac09786fb0dde00f49408d1524b605343ce8d6d2eda51dc6ca576d8b922364428834b2f06353c0eb87811642034c56642258076089268ad5831a29297e675812f2eda29b4b758cc8825f297c09749419282211e4649582825f062c25280c51ada04bc4239787919e4f0a5e2c03d2501297e1b98377024a0704675849714be4cfc9c38cda94bf125c0c590a3270e0da41bb834b0232297c0828ccf199a0b5c1ab82cf17895846bbe8d409283419c8318940a4b70dcc1bb834d06a2050c92d9610af0b4cec0c48da2af070d341a881890316065c68891811ae9368e1a683511a2a46046d1578185225cbabbfc78116055df61a7834d05b25132bbbcd57119651d2baec28f2eb9349ebbb8d1e9a1705340b881571a4e4c0468557798b9e301ab41c49f2d055ddebbb9778aef71dd42a8577999d6173c0b1977309463622bb7c5cf2edd5dde92e8d40aee700dca68576fa2064912940c34f06a21144940576d82f64c02b95c49f00962b249e156eb80664e628f7c53d23dd41b683688ccab6b1c4c726555785b62ab2a6ec34d069629cc53883c114e929a60828a68a60314dcb084685892a1a143c986b4a407001c006946c8f130b4ca4b46298dae13e427b86290c561e228e3d17b238d2c860b68b208f57200c3ff874d0f5a0e123c4c4330baa309c38187ab0f1147fe1699720a0df12d4a6e96eaa06f186c31e95b508c92e362f9869696f703e495a856e8bdb17b431744e1a06e16cc81f4049810213842519301020a0124040811b08e22992024c4e10946020498084e109460414b9484bf119623344698835102621648fb80770012012472d83091cdd2dae0b38e7a90df085c109936480930834023804919d233b408286370622173c43781651cdd21be0ee81d707220fd483744e190de13840408e011cf2058c33c8fdb05a624342f99115103e20dc409816300620b548ff486f8102380473c886f00623f6cb858099103e204c41b8f8f06ae5caa437cfdb10de0b4c73c435b86b61834120486f85223f6c0b2807106220c14102923905aa0ad43468feb22a20efc1a6820d0c6e02b4afb806322a2555ca0c81bb24064af41c38b6b16f62e34125840105f621bc13b46418c3e12a41688640aec700e49d4576180725002a49c60929255816154952f0892090a9d7c679275d2316244856e8fab1f5446288cea8bb5174b02575b8bee0b3cb8bd3650b4e5c6aa8fc04b2a3d01c692e8070a66f1fdc3f6856680e301c499b8e78ad430e7cb5053b1837602fa99bc0710102380499b80711e9d454e29e81bb276101c6038915326c702046d85153a6c6393c038d15300e15a962e4943aad0700c4a0440718102376c038961980623d5caa7961385a63d1a038d2af00e156163c8962096fb0d5c16c8b7c920f0e3c4839716aa6b012c9af49c99392563a9afd35f24194da63c886b4a59f063c3b8852d2eb549e625b935ca2a712a49e640f38762052a038c08100e2378479993371cb501c6bb584a901024b3c9b4804b01e6454c727810500e2204c46693c31cf6517c7428e4f020a115c08d846b0b9e49e45ab85d51cf9517e2e984c4a2a75daca2f91531ea2529e0b88902a2a712547a3940d22a63d52a2fc4a92813173cb415369895202047008ddb26034f346d852cfaed64c047a78e4f259e3d5a980c0812ed64c049b1c04b266e39e48fb935fa776504a980ce091c0236c4967c2d12751495e25484f12b1e1e8c45b88e90b0d454e36982cd2ebe41640ff85f320b903ce92e80f2a25f2aa447b8a6081e7020473c80f31e9d41ee01a826f20f541369b4890e9e77112c29088919122563a691c7792e19344e30f826f0bee5024a9a4857809609bc42b924a970f05cc590c7810aa92c5e27284df14cd1bce392836281e74cdc7004081810248b4079425f883e495a079c081007e015c182820501e502060408d8b01021bcc12f80812bee35846b4931b1aee34cc58b81b51afd2c5e98d8d772bee35842258057060a4d7c05b8d87034a2e1c689425f8102348c12f86f3a4ba33ba12fc08104be4d8c6bb425f810235a4afb8d61095234cc39c86f30dce1cec12f8d7f0c2a187c58b8b21163a17dc3d180730daa364a12fc0392b0a232c6ab809b05a24d7c6c340818102362412f4f39a4763fd279ad1a903ad32b64328698971314b496792d6970b05c492c8325a116512a12fc08104be4974741425f81023e6480083251eb22e14168901d26be097a5c2c3251eb24c6c8098057060a02dc0c481a524863c72192d1151aae232cadb936320250206040832524763572192c34b00ae34bc5c28ceb007a44b48978487014e45fc1928d4f06ae279a5c2cd65170a4d8c6ba4b8588962e246888b85195a35b277bc1a5017212240a54cad8b5e12a4a1d4b85869a2e14b708d1e97130d345c389c51b052e1e01d867905a24b025c2c4a928bd163625487a30b6e13c42c649c585b2584a476c15d050d230e0a8960301310a1e01c94a6826f233ca404081826e020412fc305050e097a320c6790bee1a6448289090b4e22c446188d12622190428484ba914317d4ad64137a4ba04dc45083052842) (q (ReplayFast.packedGroup 6 0x419c42d800d26754d2e3b885bd029e04149a556958cf212b436554d388965a522a7d4d30a9d5f0e01b96f2af830b64344849525fd5efe1619496aecb09ac47e85f72eca5aaa8dbc001001246dabded07f2f77000400497b982ce46da834c05d20d15ede0c595c2af6b0b7c35d57b38daa5ec63c8962526295ebe24b97ad82fa45f2bd5c5c900660414a6157a984d25382bd3c4bf27764842bd2c04526bd5e8e1759194af430b7c34480a7092600740a082baaf3f5d2c35d579d84e65382a61c49f2985537601985c1021a53729cbc679272e4d92bcdc2c5044143fe9b290ff12995e662158fe6a8d319e4a34579785ea44fabcac48b0d655e4e20c9120a71f12c49c751e3a3c620b2946c1f5251a07e2853c3ff214d5e460ba8286af1f137c580578d8072026abc5c61f0cf212a4365578989be3ef2bc2cf071f7e066c764549b882a1ec21c5d49b1cb509ee1c5827aaf07006c01080889f1303f47c45781804600740444cc581fa01ca573c4df1cf510e657384392f021f0c66257818f76320a662c7c919895db63dd87c118f95d7619383a32d315b6673b96d780a238aa72cc0731cb23982531ca6320ed599624c9580aa7316e4a9c4325a86a05c419244178b7e1e8c54384171629565602595952b1d096e12d85ecabfb14842da9460abc70534a2555c182ae5dca871c03725ae438cb0455b1919a533e40994ceab4f16d425e93b721194c563c89314ab0305dc90953e5884a07728efc5cf27ca477aaabc53d08a25702a9ec53d035205dc0a2801b2655537626f95a6a89f419ca26c8c9278550fe02e84610bd6022217bc81b20ce49c417b54078352483aa01c4250ba65a429fbc1bb0b494e8e053801d253d4d1e2e493c31196236c87e966ea51b0e9408f528182ce56c292fc4a328b5496e018809e982b015cafe45ef84ae17bc3184b9b83164e5234ed25f0d392e463e4966484f70d649fb827a971f196484b4b7f96fe0b1c1618f8296ff3ed41668f768793137c7ee40ef96fe30540778b8f07862e42077c3d507922e6a076c0ed01de02e271ece7102b638f2917d07f23d34f1c26251818176104c05c514b807e4d1c04545958ec60eca2c7c5950b1e124a84ac03f04860e74074921d2cc5420625a922e9def0574163809e9b4b127c9f345cb8b965b626d1c4d301ea03326cac0412805360e02295809a6b04bc6b24d2980725bca68fd407210133c66818cf11a5e51d44649067094a0b5468d975d05d645646694d1b869e0d3416a82b49a17037c28880d699e32ab416880392de6340a670c063096a1182556cd83155a31446754aad9b062b7c5564cdb894a4562667c2e30522182c1204ccd89ce159a665c26921292b3e1a7835108a254f2036c00b00d92a461ab8bd682730d341a88ef6825f04e46c1812f15220b2c556caad158b452c4654aada8263622548ca9119d51ac646588c91aae419c872407d8f6e1fe203cc07d00f200b209ccd4f0272127c0978aad08420d3c344834d057a0bac56f88f1097d04e609c812f155a10841a78689069a0af41758adf152233c40b4855ba3d2027209cc12f155a1084564868906220dcc1b4843f1522332c25a8451069a0d2c66d8ac5159e24c435883cb092653742ad81390305332e1a78689069a0af41b98375061d2b7e15f8ac9869e0d34a264aad9a3604bc5488ce1058e342c04e8d571196504c6944a9198a22a445e2812f1a3e360c6ae849f155a340cbc18051015e353c417887f027e0bd46c44aad9a3e00f4188837306d2015c896843f1a9e2a562108960952304bc69a8aad06220dcc1b4843f06ea0a846a78a91152709a46974a91869a0d2c5488a9307822a52556c31106e60da421f837505421bfc377834b1996333466782c108422ab45648cdb15be1abc30b4d3b87ae2f7269ac12f06220dcc1b4843f2162347c6c18d4f08420b24aab4d2b814e12148ee4d27829e570a68bc0331a1b09cc5474cdb869a0d2c572cac5159e0f345724cd985ea505a664d3a3027d31461a7834d289d2b2654a82171589297e1ec83c718a1249637f86ef069e0d2c1708041101e1844123412f9a82349c68f9611025e340a407c2e100825e020e0c031292d04be252812f0382062c0a895e1119650fc46441c1825e07040288925101e074452f8cc8901f249409795e3101e02740a6925a94bf129492d814d013a206c6ab9067119602bc99d818915924f0c6d149258382014409784a5069e0d3415f8cd914be345c66d925b2eba053469d82b500720bac492809894bf0afc16982d119a65d7469541c1825e070452f8cc919b300c49cc4a5f838204bc252925b029a445440d88211aae419c8bd88cb14be34340e88cd90312570a66ccac9278633620e8c03103a1297e66d8045251a4cec0c48a5e9a1b0afc25282d3069e0d34667915905d60ad20e0c12f0382206c407925b029a026404e802f00720afc940975d1a69203e68b94151a1a5d7415f8d0f02d202720e0c4a520ce203c0e08d95015d07060e08d95831236520e0c12f038236566888ac9869a0d44b6b41c180020dcc1bb81c124b6053404c882122f6570a52fc34d06a2345c8c08da4901f04bc25296a51ad904be0978ceb101e297c01e9281159201446ae4ac9894a419c05781891592344268ac2e12eb92b261a683510296120c9c34a5f901e419c52f812f094a) (ReplayFast.packedGroup 6 0x23bc044414386564b8a08fc481091e1aea08cc1190286047c128822b11ed047e866839f264a051c0f2811915ae0e7c08f814306f210fc0f881190a1e2b4a0f2c147073e047c0a18379087e07c437384410f72079453d854b0e220f4c3ae8a81127624d4495889306be1ca41da8a8b0a1e2f043848bd29517047c1cf814306f210fc0f28a8a876b0fec1da4a7b873e047c0a18379087e07c45898a8d028f55e4581839f023e050c1bc843f03d607c4abc856b15fa1b9c1cf811f02860de422087b9087e079408c95790a92051c5e88c6f07f6049c1e9875d21ee226449e835f0e0a2a020a3c6e70a920e7c08f814306f211043dc843f03ca07c41c081192af20d2c3838a7b15a218fc59483d31f6a09ac1398f871bfa487401f835f0dda1ca45b08ca90fc6051a594d579073e5a8c6364ad18f7215243839575125223945688a8187a6393253dcbbf17d60fec09383d30eba432472646e7a4ce047c0a1839f06f210fc0f581f12af21b9c53d4a7980ae02da373ca8114f1050e0a1811f2af21b9c22281f103d629e497894be9503143c5404aab8f8e1ef45dd422b845608cc15a46e786961b9c1be9131111124fe2d985af1e81231649f956482870e7c55581428b4b11fc46245058a0a3f8a11dc5b5224d08be11d822f1ea2054c78b423b9fba3c340aa8f46845f05b40b08ef8828f0534b5088f7233a2a1411d8307015608bc0168487091a16920a1c14d0dce10245d881191652050c0a3802723052ca60a696a111ee0c1c584c0411a552a362878b28950b11fc24185a48b0b16145848a8d0af22a1271ecf2d1fbd2ef67f38fdf0b763f6a584c57b0afa2c22373c39f0dcd2ec61cf84070dcf1b9cb67423b873e08ea5d7c7c117792eb65d68baf0f762ec208fc39f023e0e7c1af87292a6623da58ac16902ba3be2555c1f102391b9e373835e8a0b3bfc2824307860e2aac0b88f0e95570c1c71e4a8794de29cc1e88a82879f2a1c56c83cf15712a1e1f383d31555161658a8b050b0a2a1a724c2d52325313639b87390ff12ed65da91f51fc52ed63be877b20112ece5da8bb316e922261cf811c8a0b39240a98e54860f05bc0ac888884770d7c37680cc823323dc1cf8405047610fc10282d5023101860308307016d126e2828968847707ac9398c4d05ba08ec0f581f12d42126a455c17102de3f7211dc1e5080a0e7c1af86e72d9e1ba462682ab03e207ac16a91d704760b741588233057e49cca1187290e3e4334b50957911561fe495e853d12f2124c2ce9094915707940f5980d11561b6ac06c061016d22ae07f980d0c9e330c010804300f6051429e88ab1cfa39e47308e2b1cf6604474148abb01e22ac76e94c11c1522ae4558e011c06371c70298118b5e48bac07cfc51f7655446f6580d8ce20974044811eb017193c36d509596022c1c2838b22989b10141cf835f0dd21b9ca118729040a0d2c6268029212a047a479c8f330130b241658e6e989b07940f5839f06be101437396cf0dd2508c0a28c4d023d04661cf835f02321ca4ab556c98066137cb645355829a4d52c03c8fd276e52da648c4570c3e13c431980f11921438e29690e2b00b12949e650c38062430ac01c4a511964f0aae0c18910b2349a9ebd3d72b815f6e02897db249514fe34482dd23b6081435b86b90c1e181cba5876b232e1c0c29f8492b0031d3c84b87190d655ffe252818b108f02bc8338846aa7f0b14a9f57fd807a029abfdc197271d5fe66fd80811d9e0144a3a88c91162492c7f24d2b85b634aabfbc76d0f5d089e3688226afeb094418750a9a1520beabf9c5db0f2215aa9d9c5c927664f0a9bfc5630f351e1e38693890d0f4dfc49446038d120ae2113c2270d0e1e3430486b4844f1adc35c86090c061e1a10fc03500dd00161138005043d5fc63b9929eafdf17dc80357e7afce3d52bf6cc65078231f2bf5c3a70ea91a7646d90fd0d395c4eb89890a9e77129c79d57e98dd21bdc30b57e79eae17dc79955ab86f20dac1504941894a2502350c78b0d421e4cad557e59aae5f8e46597e18b821312befc1a522c9471e8e38820a78351b49e0563d8a42534cb1e57dd88121102bedd3b728e95f660cd8b88afaf563c97ed2fd28955f36062852700665f32bb4d76929f153760b394dca987012ca6144cf86664edc26244cd899e13340a457d5906e4e0a864d47921ed2e4631f82171721310e32882a8987b0d2c1ce838498770fec85a4bcd8fae43425e4d0c927112f1e5e38c3b179216146214bc7987a2f1c2bc8bcc987b15ec2be8c3c98a70f0c1ee83d518a504861b6837f02415e8624c97a0afa74cec9e395b6a0fb00d483e57d184d209cc7ca534b831e4d2abb6c7c32ed94c5624a9314ab6b0f34ada5609806e5822be7c1cb00e15b7622596dcaca307840e240c38326030a420c0331081585e0e596509ee717247b95081abee420248ecacf123924e625889388b2b42c4492435b87fa165214ac29506b54d5e171961681eb03d49ab4d99955a3662058c4ab016124562568914a29f02548a748ffadee23faa2cc4ad28b1073e0b281cea70700cc9c1538589224e12962c243258a091a42bc03510ad5f3626f91cb26b25b228e5c5c123955f2e0d28930af9300cc2e094c5821a5312a27c49f289e2532a04c49f28115cc64589730af8f05dcadf55a7894a569abe2c4af0126))))) (q (q (q (ReplayFast.packedGroup 6 0x346a094c2b51a8204a415f8ac9054e04a46cc82c51a5d0a9e09482bf159204a415382cb00e50a9e3b182a702520afc1a7834b0dfe19741ba82468dff04a415f834f069608fc1bac04119d50a9e15a8129057e0dd41b482a70dfd1d8e09482bf007e5cbc14b8763056a1b6a3b1cadf02511bfe37f86ef0696184412042b5aefa04a415a8d991a5e0b3c6a742b5856a203c6b28ceb025e48b467842b5aefa04a415f86ff0dde0d3c1a6834b0c220ad4120470180c612d4b404549896e175c0d8916e86b712d403194c90c9e1192094c1290a9202046c48d6524ba0d6a2cac92d22bd0ad619482b48a93359409485490e0216543b186d719a6340c6bd8aa51a5d1d8e2ca8aad0d1e1bec377834b0f2e353c6c78d2f0ef6548a2a4c5490e0304a46788cea8a9304a46c48d150a921b5c5568d4f2e66363a2a4cbc51af62ab48309365120a22c468183331ab9151e2fb8c3089d300c4b6d4341a26615520dec2f50962298a094c1291ac904e635587bb141904a60948aad0d1e1b6cb66865d0cce04e41ba8369054209841a0804105b606f21a0c93f19c20d04663952519bd0d0601b90ed103e204caa78cdd250a342209ccaad04c20a5c6c48679094604bc1a081391a82340c69795cb19d504e602b931b19c233ac5688d5d027235d440d844b081e34421a0c12f0dde1c0490a803d09d235041a080571ada44b426f8a1086832f14aad8548825335046b28aad0d1e1b7436d87b9025236242a38aad0682555483388bf0a922f14a0988cb11a2355c87e887f21da59cc1bb8cde8a93340c4a68d5c8a8f128c556812f00ae4c6c6ba81391a22520c2da80950a5a2324a6988bd1aba119c5a943fd894619e448288bf2dd2243c440906705ea24e483f80b3063e2bbc1fb92030b0655643b0894486ef128c33c96e920ce0bd449c907f01660c7c577875907ee480c2c19559128904a66b28d4102520ddc6698d8904d22ab4aa894131196232487e906726ca49c42f98cdf151a33fa1fdd4fd07f3179c47c88d70bfd0dde6b28d4102520ddc1dbca9319a50dde5568d8906b62a3402085f3159e4ebc6ae435b99a600ccaa78cea8637108c18f412982523ed40948d47155a1a3c36d86371a962b5c37d86ef06b60c6c6a4879d0f020fe218dc14d1a8e04bc0be837719c904a656b86fb0dde0d2c6b2812f155a1a3c36d86370252353c18d820d076e0ba40be879d16060fe458987f30fee07ac1ab8be317c2145459b43f996062ca44938bfa876f0d341a58bd917ae0f041e68bdb1652249a18dcd89029a2ab40978679076e0fe4675868f0df61bbc0be879d16060c6c43d90fd23da1a6469b85f315190fe634786fb0dde0da41a7834d05d60bd4b9182b5091633ac0be82db0f3a34dc67f80bd16061e04b288bfa876f2ab404e88230b4e21fc34d8ad906450ddeaa6809c825318dc556835b025219e46ac435b869a0d2c5b58b710fe6249c1ad83cd07a62db21adc34d06962f741f28b6e825318dc3dc834d069604a41ad8be917ba2dbc3f187f30fda1fdc5f98bef17e22fb43ac870d27121524ab4435b825218dc55687b90a8e1d8c3c2837706b60fe41fd83fd063621ec87e88430d360edc5fc87e318210ede3ae9389125223941db92912b691e163dc87750fda1f643f2869b1352269c5fe8bf9120a50949c4961f11890d6e09485470ec60d6c85a8bfa86b71f8c1ad90b518250dde3dc87f30fbe1fc45fe8bf70f0a0ddc49a47638c6e1ee444b8899125624f49c4878517f21fb43b147858f721fcc3f88b2917ee1704ada47638f722fe45bb8c0f0fee56d42a48c088a8f1ee41a58bdf16da1f8c3f987ed0fee2f9c5f18be517c21d8c1fe87070a9215161d994790f0904a609781cb0f720d341a5841902522f741f8854517ca1d741d988951286229c2168c8117c61f7c3f88be717c216d4964454587e21ee43f587d90fca2f845f38be3072a10b44528377a1e216d4ab241298c6e04bc0e58aad0f720e242a383f1085a22a445288a71256224c87888e5271204a43ba87d90fca1a6c4da89b718222414a12961f2ac904a655687b906ea0dcc1b483771ab2128c2a28d552b6a4c044dd89bd16f2343c09493f88a8b42d44dd89bd16f2303c9fc87f10a8a302a2a3c637025e072c1ba837306d20ddc1a68bd916de2ec45f889a31ab235542518546934710641a6812f039618dc5d88bf107122ab434787b90bb62fb44d187df17e616d496490f32835268e2ed834d0f721bec1b98bef0ffa071c3db820d220e125c1744547869a268c4d285490a8e4f125d8c3890f721f643f28bf317de2f24a0d4b6b869a0d2c5b583c51a752dae1a6834b16da0f045b74b61806e44aa594c7f30fca2fea493c7b906e60da41a6834b0fc61fb43fb843f18262fc45f28c0f18160f2c9c48b79124e0784878956117852c4e1a6834b17be0f345f44b03869a0d2c8c68ad9869a0d2c1e383d917b92b5e36e868f155a367c6a3837306d20d341a58ac908823f6c355842317be2fa41e68bfa95a7127cade4ad1af1a34ba546c0412cbd2a2e83394a0950304340f24a7b894a070249fccd319d635949d58d5c91172b341e08ad881c70ffc071888a92773d1449f8f428dcf1b9c5b58e4e8edf1dbc841470982ce433a373c17102c63d421dac409080e29e20a3c28f028d08ae259846c83cb1294bd34147807e) (ReplayFast.packedGroup 6 0x4a2a1a8c4252d2108f68bd969081970d44065950683470db41af950c81f3068cb1b40ef8c16163c352823901f203bc11e87e7093908f607c82390c161a8c35686a509ae600464f40f981f2182c7fe40ef8c1603bc7fe80ef01f303e4020860b1cfe4fa4803422ba86e22ca077c0f9047a1abc272822b0fd203bc7ed855709be3fe22abcc2f18b20f5463940ef8d4a1abc01f823d01de03e411587e90c1622642ab84e52a55155e7018fdd021a2cfc5a483d5169d08ae07c84e5047a08e402086a50d1e327c1158aad190e137c73d8557200a16d42508c5b01aa5dca2abc73b003e181c30586a30d5a55c424987670a72541a29dc53b2a0d08ae2728ff909be321a07cc6a50472167411580f9093b135c64f40f9845603e42ce878b0f2200fc020801f0c161a8c35686af093a14c424984b31afe2b24a838ffd0aae304c26588f91cfe05bc7f045578ad2053473f8e0712063fc224ec49d09af181c305876921351276305849d007e403c70395951fe1127607c849d0b3a1e2c01f8041005e0064305820d0d5a1abc230846309121cf45649507099615a40a68e7f1db235e47038d7d2032079e17b924481f3158c00f86a30ac2007400d86af01f2165c3cf974a81f3007435186af2e9615742b18557093a16743c8801b0c16051407c81e7212e5d0c57440f98d5e1a8c2ab8563168e052420681450aba1f5c0e480f909ad1f5e2b185570f161a8c357930102920514a838b47081a0e0c0e4449d8f22182c84b859d04721a943eb84b7096a54bc64f849c91f32e845d2850917451f5e3c8860b212e167411c801f0c0e1a8c35686af0e421a942498ac924021cec64f8d7e8edf3f9c1638fc6893b182c0208e7f203612748078ffd1fc216ec47c459d8c16163e01f847086f3312462587c1187d08ae3c8860b0d461ab4352980081df1abc564858f047a00fc11c801f0c0e182c35186ad0d5e1c84352822b0eca1ce4020801b0fae43449ff87b7257a1e443ee96ef06f2061418380ef17663f82115c7390ede08ac249458f8d5e2b242c7823d0472181c30586af0e421a945e6458f8d461ab400f858f0e72181c30587210fae31b485983730ede124c2ce8aeb15d91f5e3eb90d506d642ca636c7910d5a1ce400d86070e421a94636834d216e1dbc29f859d09ca135a636c60b0d5e1c849824bcd8eca1ce4020801b041a2f3486893ff0f6e4af43dc87910fba5bbc1bc8185060e327c5d280ef038e2e4a1bcc3790c5d2ca61828b2898cf0b2c0de82f500024242618c7650e321f5c3cb4c138aca4a62607c16f1c9d0ff61fe967298171dac3ce4b419682144428a8c3693b3059c73249d786d60db41b4837106de51421cfc9d90f92275a149c293007e0234bc0839f047d016602c9662981314f425b93f693770c9c4dd47f58fea5722119c2332a2110fe0f5918a865b0e8c196843e97fb0e6c21f4bfb8a6215b2412c82501392fe69a084648ea70e9c3a94bf7873611025f9c65b08d1071687a81c497e357e49ff4631807252a22f7c5ef0c6211540164bef87e6092c1c8934497db4024bf78f908dc71b449b44235846a2d1a300c42102d253622fec5fd0dc618025f5c5c72d724a225f4c5c117c52f9eb03809a97c712948824bd1a62a1b445e84be1a20617c25edc7b70ff92f66165949697a7440ca774bd1a9264f3a5e4d0670cf2216c006907e95d72bac2848af4927f0b0c49f4bc3997a32fc3e48c7e978305bc0ab8f0c977f055c0b88f1697630dbc1b581c8928b0b6c102894522712de61cd83a304892dde247802b080a101c15e4b71857e525a406c80d0e5d2dbe23d869696db56ac8f849a585be126434486bb008208144d2913896d709a401a892696a7125c055459b8b36539a204c40903912cde125831504ed2ca6b5381a5004202da589c42305820c7a581c7a324561b3c23d861b0b0e13b4b87447d8a4212b423e4847894a211a56fc1090a392b6601a940895af16bc2909588828f0a3c0a397812ea20232568c53d2eb12b3e1659365120a243c83390e720fe0004a774acb80ba119c0454a9385b23c448434a8d858a3ed2531d77b0d752846ba586b8884f109c9ca49bd8d12126424949bb8746094415049b785ea50424dac5af287526a667e95f71a49269e1638f46934b091c1ce89a38e4a0d7a4a2d2ab048d24fe13993bc926b0b7cac3492d85b65ff22c4c49f09e216d42c4492b8da24bfa494c87f2e35249e02290ca924b0bd4482890f0b4e0ff445f888111a224e418f87c529f10476075811c91f305bcbb948c585a2457a441c47129910fd61a183f51106229a2b0c5612b7122a61d38750914f1c4c1ec8358914b1c74ae4471f8e3e4baa07dc0fb291d226684e86130e321ffa44ac4cb1e91203ebfb90d10d711afe14e931688eb13c423d84750b6a203c47485870d7e520c449d3b708b1203e46794828fc71f8c02d80592d591f8e0438089051641923efc5b724ad1d8e25284a31c6d0a9eb0882a719d6353c3b187df06ae34ba153c2a71aca33c46a042a79a9e35043ef8357054e34ba3efc12906962b2a3ecc6791e751e162ae84e28ec724946a046ff9a8204a437d86ef069634d46b28aad0d1e1bfc6758d15007a45846a78d2f1ada1e043ce835718cd1bfe6b28d41010233c232ec61b2d810dd629085af25490d3e06296c8856b1e8c96742a7860a)) (q (ReplayFast.packedGroup 6 0x47f4271808b08463ef47bb866189be0d5c4f0408b8e32114c2718261003e00942c883c90116198c51243b7876e35022c8cfb51bf609a47c1450d8056007c3058244865335042118d4e8273198409c87190e6e123c240845508a6121c83c92f121f60da41d5898123fa268427189ae8273143433081390162114c194941f082a1ecc52887cd1472164451785070f0a2892194c0b10652143444c8c4b143e26e43338a1a943f1f0c4e08667143d312e24784810d6e28c452848998a1a198405886a51132198435783290c12123c22a802b08a626ae85b82ba8a1b143419489ab1412199c4fe4b778d5628224c8c3ab20f11e1639187848cc3143419480b10cc226444e5cba10cce2e924dfca590f7e295a332c4231fb1198628683290162292c4d98663135904e628681391356123c01582b7057a198435589b28cc302c420889be82730ca424784550056121cb9182bd02721cdc332866113224b6c3b597488273123c01582bd056e143405889cb0822282c50781391411272e247802b056e02c44e58a3114b229443df86ab14ad28c63e487c314b61aac52a49cb891e00ac20882bc933f02c45068a0b0f761f1c50794a31405264624784810cca198435946158c2a3ed42158f468c2b108c2128f3e8a1b050c247802b12ae0e8c52643a9955a3592194c3a9065214540a18fc101623f8421189b3074628221d4c51502863f04058899f07521aac3528fe11896108c4e343a9933e0ea408f850d21ae1852286c0b10a2a0ca44be8a4b073a0eb44ee89c707c63f821d6c7c912f50ea64cf832906de11441d683ab073a0ea44c88a5713d626340698a290a1a438451849918652267c1d683ab016226444e18a0b0f8e280a4e1c7c90f9628ea4c8c0b1133e0ca435483ad07560e7428a81431f82270c22a845308461df450589dd200e1eec1f283cd141e26444f7855f0e5a42da4e1c5151fc10eb619480b11496247c1d689a1130256844d7c0d3135d267e19483a312ad0ca64e9851502863f0405883291fc2108c5bb86ab0d4a312c4cf89c713965d74869901913861b144ea4c4b8a2a35ec6bf8fe1090e120422a848f23fa050c7e0802b003e0b047ca824723b631263b590c096ef02c428a81431f823f842118b7714112f36247802b149b5a645e68440865302c41948a4d17422dde5bb8143088130be01284870175304ebae909a979b101415e4bb3814e1ca250bc36d2159274e22a84510c5926fe4df87bf1381256e21183d91eee291410b89be8a2b145431b848f0902600428a8a510e8602c247cc7390eca465a453c389114d18f631e8a1a8e532dfc7378e610582396a29fca1b143a1eec50f45158c6e0ca636f8143805614fc5e683290a7e256c35286a908a2145422a862d016218540a18a4b142e3f8447c8bb30e52271c3e489d28e5311542298c1313f228341ea87c313d61ca452d4c1388aa114c1f183dd0f7627744f78a0f0e531ca485b4bb39826274250bcbb3142e18f46094a4b949626fa609ca5707ba282a524c61f1d05050e0158142942f11447ec861f1fc90ca629f895b0d4a1aa4228851508aa18b4015832925c5185622a802b003e1852194c0b108aa00ac00f83290656281c30ad42d0e3618524adc53f08a2145422a862d12b629242348a1692b73f84609801f26fa39fc16c92371f2a0b344ad4c1380562f3619492e29493123c2408a4905b21aea524c5150a7e123c01584510d560adc1948a4908d22852524c4510c7611a44d6453f86220a9c240851505b257cc52484870a7d292622884550c5a35846bf8d8b0c3e2922526c48f090243543a8871b0d65281e5038a4c976727444e5863d133d292e4d587c91371281e52587c9140d2e964fe8a1b0f9228725d0ca5314a21f245044b499472294c3e38a50913329543e18a5090cf278c3e289ec8a2b219cbbe851490cf007c9be86d3091e12049518cef1a66354c16682d9139d145636982d9091e1204015845310cd02c62288ff7113202c47ad9753200513fe229845112f61454284894f09fe25a259fd0df17352bb6018910895d746948d34ae98e4a091244cc8991d092b2606a89fe952b51dc46688132a8523e647c83c3078e274a47cc9c707a2283244cc89901623d6c18880b11fce111454a48678d6e1ae491490d884ef5e8c83540e381c6219c13b47d780220872334c00b01a60872058c025090e19a47e380b120ea3b7a058c48f0fae383447c8e852c4e12043348fc715923e6c951901f0c6e00c42288ff71b2236340588d5701360b4c7f34ac991f23a143348fc71592407c7f382cd05b2256a564d0030fae383447c8e850062566481047d78fae2b2474247d7803e00943348fc715d2406c14e80850fae400a574c4511fee19a47e380811dbe0144801940b20412b263348fc709024e1a24ec48d0dd2127247cc66911333f1c240801f26dd19a6334801f1d0a458480684e509be259a3f4c26101fe0212334c6690fcf114423589648cd3400c3b38965003e00942288ff7093e1f5c042894f252619a47cd897b00720b0c28a91048faf11447fb848d08a6121c01484ff12d24fa4278900d202a501c2eb85a11782077c4aa476792ca114423446ad8e421842351d30726da42322cec18922d9165e1b790ea8b1f0174b9d45618a4e056c8e545578c1639fa26bc5c72e7d127624a86f90f16) (q (ReplayFast.packedGroup 6 0x7c1be8365074a115438d86590c210d961db837312aa022c05883650ac630c4223436586fa086c069808b01621154015801f0e3e0d94122437daae60df21b2c71b0786184210dc21b2a96086c1db832b86e6255404580b112f61f244be80b10ac61c9486284e284370edc1b9895501a6022c058845508a60cac2f9839104362e8419480730abe1cb428a8a5713d226fc34a877b216e27441b28f83042e292c247802b0791145610d80b10a1b0edc3e4897c87930cbc1e482bc84370e441db837312aa02c42b1821b1472101e3e68a50843702c41db839112aa0dcc2b185650656022c28687cd13d2145410b821b080e274419782e902fa185228ac4e309023e0c21283c11e6627dc9f890568a1b288451d85130a0e261ca8d8a2c89c7138c51f87c31475138e3e687c514b1101e4d887cd13710e461db837312aa022c05883910ac61c642038c3109c643e44d887c51381138e4c889b2888f29543e28a38880f0e4438c895506e6158c19583b7011602c420386fb0f2d101e38c8737232e30c43b58867042e3e0c1e089f30f8a27ea1c8c391143a111c529439186560edc1c88407093b111c4b2440793ce0f6410b8f8287230e44ab9844713590cae1db837312aa022c058840708aa158c19596d3090f28cc3e68a4286570cac51987c51862291a203c3b70162101c52287c91482290c50a844788a2198c23444078162022c09180d307850f2620a97f4876f034c4b043a5a5e209121b9c0b101162ed41b9439193660df68508a1886e725f41b8c08b0f350d960128487294602e2195c4550e36185a13fc71d09cd085639184e681a7034c4bc42138056007c3908ae883e3120400f80a483d3262406789e681a7022c06986dc8287166485f4139998a3962069c331091e00ac19582b68117022c0698515203204e40a18ed905ea25720a1cc2f0273022c13f80d30272098428a8143003e00940f491db2d325f441d280851c0d07a60f8827f0286123c0158025090e0aac0f4974b288a11120f4c2ab0116050c247848103d107c613f84070286285c18741e98dbe1ae2045c27f0286123c015808b07362932045c08b0c1207a432d86a9042607c4058848f08aa00ac229853e811707a422a8451028609fc50b863503e204e413086710426123c24086bb0a1a1114094802b003e009416f808b057a1014220836f06e25adc228846a811707a4228814304fe285c09c8213091e120435d82bf088a04a4069808b05d6101cb4c836f06e2085413483651b6200e47008e11292d0d9600f80252d6d08562288f8d1f1e0c7c8ad88fc842707a4094827f011604e413081430162123c24684810056009424387750d561a9410a956f042634cc7c78f990d42285c7c885c7071e234446a87d10f463e4c15b974b080e582c18741f183d2198c4b241e984fe123c24083650d6618243a9848f09020d9435986090c1609fc0a180b108a62d241c881f103d243641be844083e309fc09c82610286007c0128373076e111c0f88084872309fc0a1837106d2465c0f4c0b116921234240801f0052111487481e9028a029424e830713250d9609c82610286120400f8365042a2ecc4e7436584fe050c247802b06ca0e9c5264365828609fc50b813904c21abc22a84512e7909fe0458960842b00ac00f95cc824f01ac235411f824e3c32069c27f0286034c10a8fbb023e0d9416f8e6086cb0afc22897631f7109fe0a180d3042a047c16e8f7684f309fc1b28278842b034c0a1808b02720e445bb8a0504c200ac00f8243138e08547bb42138de2084c10a89e48723050c6a08d451f6a121c2408455091e47f40698bcd0056007c1cd8b7909c63dda069c1431a8a350428a8fc1091e00ac22990d901a61abc91440d3828614547e08609011602c424784550056114c069839107921964354853f935614fa1e4c0b1011614540a18fc101a628641c8c1430a2a3f0422986090162115432f865b14a2294c3dd8a55081642dc5fb89f513ce0f347da40d393fa0eb432f8ba0811714540a180b10832022c0698fc107220f0e1d683c8872311440a180d31f72022c2478481023e0afc7dd83c32b5239849d5813904c2007c01583c3048a08340698143011614547da83910d1e09fc43492f111ae1ecc2fe8a44878702c4045814301a6047c15f8fbb027209847da895b07861984aa587b3147a295c51894a31eee291410c84511f72121c16f8e6117c63b248b293ab1bd91ece05887c9078e26fc20889f68cc302c44f587bf078e27b420889da87871f2c1e1954b13d50eb632d86591749034e069808b083202c42478481075a1acc1e4cba10cbe28621d6c08b01a604e41d686630162108c0a192f104c2007c012850d011216421d6c0b1075a25f21e1c7cb0f9a295a069c0b1011610640a180d30dbe2e82194c9c314ae1f3451e40d3923e42744af95a112ce034c4a7408b8a2a050c058808b062f3f042118fe0811704e40a180b101160ca41a587250792465c3b2876b0cc20c5c7da83c313ee1f0c4fd46618cc227443558a508cc31f0c51889d4879335142118d528653050c058848f0902115424383290cc2354c8fe84e50792259a330c13904c214340a180b1091e120422a8487084635147bb91fd09c73ef42728660811704e413081430162123c240845508a6121c39b871920f24bc487d83690a1a) (ReplayFast.packedGroup 6 0x3be228ac69f000a0f64191450d85822a42284c9a7292d13fe30589a489c701c47a644d194f20c2cb5b4347868e0d24402449d803e2a4a24dc8372c89123e39391d4891b149c48b44878bbe2c3a20bd44724f50f9626f8b2087c315cc0cb841681c3137c56b40db81c2000c06d43cba78e5fea1ced3b528bd0d861f283e1157109761e683cb150508de1ce823706c1095e00f825704ba00b2240c01f082a095222acc9f21323272229cc9b2d0e31d2228c5f72ece23f2223c49f297906562558abd272a41ac0ca8870880f338c1dbc427300e504407383b687e30fc433c93ad0aea3dea1f8cf7f2ec63f3a1e4c40121510f0e0319421096a0bac32e8464876f0ffc43843b387b200aa1d6c0811f710e9616d8f8e87430e547bb839985923e0a1cac2cf15190e460b482d301390dce33c89250d3109eeafa96c0846b127c499949c81630dbc8dd408b91aa1f42015c713114e51ec3c140298e0e0e54343872e804b57e436897e8803f25e424e8025003e2592012c02b0051007e4bc845108d2007c012846b2abe546c11a402992f2022c05880290fca0dca11ac97b12ce141c4b4408b811608d44b0827b12dd08d6014871912de022c4b080290f8a25e411a897e84f71f344bd408b8052022c3f68978805700a42298784805325f40458391003e00943f38085011201ac4bc951b005600a43f887f3074a198c1d086130e0a0e6424d89b11466278c501824d0c76085c13d43998722007c01287e7010a02244bc80290cc6531c4b3427b87b209ea014c02912f500ae4bc8391003e00943f3808912e61154228864f0c5900a61cc83910fce00ac014801f004a540c042951b0a1225a21ccc391003e00943f3808b011225e422887f717e611a431b864f075a258404587b912fa1c1caba892f10da0e641c8801f004a1f9c042806b12e225cc5c8942f12be083447b43ad8722255a1d2c71b003e009404480850cbe184a1bec3f124d20df21c8c97907221d9a1cfc40d23b5094612895e486e700ac00f802500520dca1c8c66712c90df63ae83f1078e0eca1b9c4ff2a050ca601d832886e312442cf415b82b65f320f8c03703e10d963f7937e869713442cd432f803a4b4217bc03105ed01feb7b87aa80db0004036407b80f601fa195c03725810ca6166905c862f00dcb6f427f890a4e1213ac4952f65091624a97b0843700ccae8421580725662024c1cb0091084e16a923483e30b4c89b41e9895a14aa0a1c0352341047e0a791ae81ab112c44740d185825252067c19b1df102962028bf68117084c0a680d10116047c0528215019e139410d40cf816202941db8213023e1efc4f580d5019e263206ac0d1014a047c4f58213114a0352052c37101a21c6439b8213029a1234240801f00525b8c0528369232e1dac0a480d3978239bc0ac8e3e8117034c0f48143141a0344109814d011602c410a8bb483d30344109814d0116123424087190eca23e43ca83692dc5050e0688213029a022c2468481028622942b781e903e201cc804854b144907a6109811f01a2050c45289eb01ab035451441438286084c0a680d1023e085404581f100e607a210ac48d0902114c13f856e83e3084c1ef91f48287084c08f898d019e27aa08fd2f101a3034c05880d103e2282c50687bb141e1044109814d01a607c405880d1141a282c3e38a030f76283c0a1808b174201cc3bd811f133e265a08fc11f13dd07c605880d103e21044109814d0162034419481f10286528c10a87c913ee0c5c4cd421593f20c5c4ce4143891a00a40a48143028907c64df87c90f86296a068c213029a022c058848d0052034410a834b0e4a09140a488f906561f0c27181f1060e09d42ae898f0a2628aa0f8c14d03e10cae1a5872511f2034c04580b1141e1f04501879b221615744c1851313fd08d639c87650252465a10ac0d3042a277411a84e513fe144c28389832a36280211ac0b101a6084c1958235141e1f04501855d15910cae0948a08846b1d9439c91970e462b2210ac0b108a61f0c10a83710426053424684810ad20534246802904361f6c0a29057046a0c5c4ed80d513e10c5e1e2811e846b265406a8998843728ac06a89ec81a3084c06980b1141608d41b8855d144e086c058821301a6282c11a855d144e09d4068898a84eb1c9488542458e4a1dac3cb423589c628ec39c8765080e04a48cb87230e4a289c10dc0d513d1084e06980b1091e1204015895506e60edc10d8365065608d412285630aca138c39c876504ea28ec2038129283e465c1098291074909d605880d312aa0dcc1db821b06ca0cac11a82450ac6138c3b287390f9a28e409491970426199c50942458056007c5d089cb075a091211ac32b06ca086c10683b701a6022c058848f08aa0c5c30886e90e420cbc4f48a57137e0e2445389d32936221c503839f10da09d411a8a4a84eb093c2288315166e09d431e806b08d90cbe04580b1062e115430887210a190c5e195836504360edc1b9895501a6022c058802b003e0914123839106fa1f3422a845121b6158c2438a39146a0cbc31c831687230cac10d802b003e091c1228365076e0dcc4aa80b1091e12041c885630aca138c51d8765080e526c19783a58c2a4fc48f943918436007c195802b048a0d9412380d3011602c41becba1065e1b82195c3b706560d9610d808b0056)))) (q (q (ReplayFast.packedGroup 6 0x3b72453c49f08960204783963b1f89229676080811eed04c624f9347026222642e4849f098223249a38fe50a4215cc2e494d30bbe25aa44ccfdf27023b3a098c88f093e4d1c44c81311e19226616285c9093e1304469885911a221fc46588db02ce158478c8eb3096e1fa601e805722fe45941758189063a1fa40eb488f893e221e9a38f828263112c24f85c90982232c29088d310b2232445e8843268e0554b34818f026258fc93148739196234c46d883510b2155406d83d903b91fce3c387670fe63e5a438c42127b61fa40ee48679db602047e1478783fe1d9c3c390072012219c02897d3200a3ef49c382d710db11fc2418869853a014424f9417097e2324175893306721b5c2f24867a0161e547ee484ba0ce23248ba478783fe1d9c3c38f90908f173cbb4483d802208923c3d0091daa02047de900b1fba504c2108057007a2344469887f10b204fc9ed82eb04c245fc93b8085096e053407f961703b907fe3b3878703fe2a546f08e090ece172470594f9119643f43f78dfa900b5cd49bc94f48fe73f8c0b683570fcb172426f8109223a20f406d41ff8ece1e1cb9587e503fd1fbe16796748fcf1e048b447e5893e1d9c6e38e0b00e21f6e6f687cda68e37ea0ffc7670f0e5cac6f48dcd0f9a07fc6fb47cd8ece172424f84bd1196233446988db106a230442c87cc8f2b253417a8cc8885737340ffc0711c45038e02894131192505c83380e327290646215879503fe06423e8c01b273907fe04094571c565b643b38c252b8e25044238e7d119238fc0c4906720d60bac971802715a10646215879503221f443b341918ece06440ff8f9487d704245ad41ff95b2381a0c8c7670da64974a8f8de11b8e01446688cd509320b94188849f2786211c46588c90322217444d906720d60bac0b3803b0d12416497186030d7237ec2f981ff07621dd41ab822317de0faa3cac42b0f0e515c73d47878ece380c56c8f908b9747e46e4442b8ece1e5421587d10b921a3c24f8e831cb63984a2784c51c56232c46888cd11a6236c41a887f1182216457387db0dce04248e580db2766172c28e85250f0d1f6e0b6950f0e164a0c0c482eb182a39f23e8c7d115b236c23e8d51f1b5510ae969842a8f970d5c26f87ca8f9b059c26f81092396036c9d9851d0b9614941ab87868f8f0d5c06d47978f8a3f92215c76708561e5c7ca442b8ece1f1c2158ad91bd91f2e08480da8f8f1d9c24f93c3119a204c2158fb71bbd10ae3b3849f08564f0a3e2c4212d211e5673d92d30f291ece21097988f2f3f0480387971c0d1eae3728c3a8f2f51dc9dd907c8bc30b041ab877d07dd114e76e906b05d60b7c9958fe50c06053421082c10762592a215c8cd10261d9c097842b0f2e41f422988cd1026232c46d85c9093241f434482df0f561ae47028775250110ae46688130ece10ac229907d0f2d114e705944f1b8d10ae3b386d1119a204c46888d51196236c2e48499025e1e5c83e8e0b1c1a10ac34482df0f5638142f087a308a61f4432d939a8f571a2466b84b70bfa124c28f853d0a72374c86c815514c51e5e466881323f237823cacfbd1f22380c83e8269102e21fc9ed8fdc8f0b02549d347838b9a2f8a3b3c5091e991d9635894128ea70b4482d473981fe580239bc53109391cbe2da910480b32a0c3798a70803f007c02c40f7803e03da12ac01f04a903ee00f80fa823b007c08e472d803e26f203cc01f00f103ae00f80ea8e4b007cbd04723803e49e203dc01f00f51bc600f935c8bfb007c9bb4575803e421a249c01f092500b600f802c85ff10b443982fe8a1317f42848575093e3d1c16986f08e43084c19a471d9ee63dba382d5cf1e651bee4d395bc8aeb17f472745098bfa15d42848ddb1eae3d1c37d8f5901023ae4bed95cf1ea91bee24f8f3f1c9e269c378cc0f104914262fe85750a12393c6ed8f331e8e303c04082872eee3ae2284c5fd2ed6142479f4663aa223cf2304d74b0dd21bdc95345fd8bfa18242ba8497270e376a2fec5fd0c12198c7a6803d26fa3d440288f471eae3d643c09387090a44f4a0b88cb05d643f48ca9673059e3cca370c2eb282d1abeb3d93868c13182479f46a991fa17dcb4d46a5a32a19dc34c44798b762c4c8ad84c08443068c1874015802a11e465682208d3f127c338c4bf1196236c2b046099e9a182475c867128263d6234ac8cb119220d483380df0d0f002483f46719192419c4a68f588ccf419c46495c68cc7182475c466191fa232c46488db0aa65cc42a8463dafe20aea304d25d0c1114562fb826b0a29185e29085af0aa104de29085af0aa2237c09b46098c123d7c2ba8f4d1e7e3d646ed844b0cf200f402b86171ea2125c9c697fd24263d1c77c82bf05b6053406280951e6600ec1ab86391ea614b4b6588c727f221e4419884b01ae49349a680ff078e062404291d314f118e600f84972ffa12dc29891eb22fd185e22586171df24e047a98f472cee169c46894808c2f19e4b34890523da3d1a304c5fd25a63d5a2fec5751bb5167e36892c6872f237441b80da849f1a2450841e584de481a071cd1f049e2a3c0f2839701c5166ebe48eb88b3316ec7ad4509893e14222bac55d1e9915a62e0854c8a1314247274565806a34322b1d59120f91576025906d11f9152e0ba92088a7f1e0434d91732d7114ae0c481bb2522) (q (ReplayFast.packedGroup 6 0x204c02891f71c0d071e0e38766890f547c6e94277aa3e37b20e3c1c704ed0f9602897ab1c1509de13b805120165f4c1f29005136e3ef4170886d21450f96a8f8e0284ef3b542e48edd29f2232c46d83e51d9d096676493471d9d08f609883eb047a3a0473f813107d608f43b38e7b1c563a0ca2782591cc108f62438277047a405c3b390191c0e515c76c944f1f8108f63b385c92162407470482971db601cca278fc305c20ce419f82eb083241ac416823d1fc509de3b390b1209e3bb44db8fd32976428c464848520ce09da243c76700965eac858900887d704c43b3887107d6121c4ae849f1d0601c4402495d826221c41f58e8112ba1d9c02597ab090f04c44388e7b07d71d9c4b383eb038f083426f81c687d7259c3b383eb0b9213fc039848692cf1d9c80390050b7a547c7018057252603c42ef8caa90e31d9c4b48967026221c44b5496f85d659524b5c49f1d0601244024969826221c473d49678ece04c44388e7b2e563a044aece7f125b573c6d848718ece21c43f6892d24ba17242b9849f2786232c46d895d268e1f9c6f688c70a4e3c1a4aec49f2786232c46d844b12ba58ec6fd93811e19257670593810ac23c72496c7ed096e1d9c70191752702459446995c11e2d1f963c08b6f0fcd071e2e7849f097a232c46d8b21119a23040b381092716071c3f2451dace253da0e3c1c70a390d961b28fc490e30fac3b385cf096e127c3f6887109320cdc25e8e0911a64e048b2805710b23c6c0c4929302aa4d4a438c4ff125a38223f6d51f0ecd0fae8589016866f126480441318322396c3b3819102622b64741849f0b9e12f446889190cf25ba446988591192419c465885d106a33a419b96d91c5648bc8358abd1cde5dac16783572d2204241f54337893e173c25e80491cc2234c42c87ec82630644098876710e23a0461285cf00a23a0c9178e5b066e3a8c734853112ba1274756495d8b9e517c469885906a239ca19bc9670b9e01449178c251cc239f46d886d30a620a7419b945f093a3a1219bc8c911a6419c42c906b05d60b6419b8e6f08325a424add4930ae921c60c887671d0621c473080711c5521c68ba88d310b2212e2e787ed8f8a39ba383c5370ae90d264528de08433219c704419182621d9c0c883490e0e1fb456c821887d70c245f787d68433150c10c8093092e112c2e795e12782232c464851f106a419c5cd93950312212c9c38f07021205ec0a283eb1f69212e4b58dd305ae05ec0a2801b0c451fb624b8969270e5e946f0470786921c1c4ad47878fda1fdc2b647078ece2b6438385cf29f2232c41a810910e21e1c4258071018a255e1848ece8f0f3b243c380c506123ed2438c5cf29f2234c42c88d110fe0b1443888a18f8a3b3a438c5cf007a125ca8a921300ae05343f48871096e3c34a4c8fde8e0f1a3c2a1844b0ece371c6688cd508d6046c03885cf12ae04244c28b571bda53e436e87f7278217543f587f1058a23243dc8b4f1c0a2d7c5ae9769084207a429487071141256e3b3951f1d823784a8a8f01293218e47c9473192b65782263cc252bc2404c46588c90a6220d48338b9b272a3c740c4817b028a030408483091fc90d263b38f9915b2382c24f85cf2a2a12f478e88cb021203144ae8fe4843319e4028809308960b1417a894d0f2a06f487f9349105220bc10c85f50bf2084439890fd01aa21fc00b96730ec2579c1a484c6909700f43c3938d1d651e1e03895151e0d064609884970ece1e1c0c8901d1f2e212c9c389671c11257641a83089097212c7e143eb81820c220c8c1310f0e1d9c4ae819112de515c08d8e0708d61b4c1f5496f80a225ac01e85cf245e0b7c31184c512b63c1a4b5c84b1bd925a67bb884b909625320c8c76700d6046c0c88967806a4e620c8c06b00a2064423585cf184a043c5ab85d51f2525763b3895d12ce515c70549679f323f142e78c25202614c47f282c1084204241ab81652d22214c42888351136419c18483e917364e5406083b12bb23c724b0c01d0c45257603587670236043c2358a6492b74f1c5cd47878ece1e1c4ae895b12c23b6a4b2c421098a46a4b4849619c12545431c8f1b293240424afc835028525767cb8787892e1d9c34482df0f0e257449585cf12be4b4c703495f97fe47e24aec76712b6173c969811b1b8e11ac39181090bc62d5a4adcad90ecd1e1e24b8f9512561e1c025819092af11ac1f5495584d24f6a3d9c7b31f8e10947da494fad763e4a499c4970a6212dc2494787892e5ff46f041919f360644906432d876a0cb20ffcbff24f906469dd945e82631d9c0ff8787032204c44998e5a8d3b0b3c3c0816d0d3924ce2e48e8329f2232c87e88a78fde39ba434c5611c7d201673087f3a68e39ba3c3c191026239ea0ffc1911d0204c63f98787093e1d9c0988f95125e3f82098c7f30ece1e1c0ff8131114e2014434849f125f0b3c47cc7810b924f0c46588db21fa4982434c1311f6a01449c382d708fe120cbe988691fbd20167bb8f8311f220147c948f980a25ffc780853d270e0b5c23f8868914f1d9c24f944f06cb4d1c7f24131893e04c41b288a71d9e53d446f9786914f02042b985c91f6a177c7e2896b2c790d9645288a70b92231c764829d11320b3c3c095bf05ae2ae4559879b06ca1fac19f48c781024e047df48a7914e127c2258eb32c76) (ReplayFast.packedGroup 6 0x3f1425f8a8f01c6232c00b820f04224eba123c4dd08ae1d9c90a814f1bd9073e26e849709fe4e1c2a284ff048e073c0e5861108564dec92e8ef48c232e6c99f882b116a0ccc711454589fe091c0e7925d28ae1514308937b1db91846a2b8dc70a8b2e6c99f882b116a0ccc70544ff829e3f0c96981cf048e053c6f6937b1f89091e26e81cf048e125c0e58457012e428c0984247829e3f0c0e781cb08ae025c098814f09fe3f020e7c4dd08ae1d9c0be8497243e053c3088fc2829f115c34f87672a3e13740a781cf08ae1a7c3b38497048e151416d899a8a8b127c31b84bf11a221fc22b94990e6215144bf8ecf0c723f7a4bfc68f29ee04fc130895d85d61c4e16d913922e2594c5a345458d1e0c4423686db15e5091e34f84dd029e596c22b82471c0d053e22b869f0ece547c34f8457012e064424f81cf097e234443f88cb10ba43f4347876709ba1eac4d2849f097e2344404887f1196217442190fd0a8603140a794990e62257416285f704d6416c35493db000a191c191847b0cfa1c4c3e4841b0a8a04ca4aecf930c723b023d5c63706220a946f0826b12b9073e0e787ab2162012c34f84570ece47dc40a917b04791eae0e784570d3e1d9c04b81910f561f9e9bd8f1c8f5701ac22b8097032218dc236876704e60c440358637054a1eac9bd8fe48f5701ac188842102a62fd45b991c116711bde8d487c4839f073c6e992d31e35073e26e869f0f56073c24b82db21625ff470441cf88ae1d9c04b8191039e52643f386f70c7240423f3d2d30e4638120e7c457012e06443b38edb05be1a247608ecf007609ac160835727b621ec42e81cf24fe08723d5c69f08ae1cc43b3475b89b2037234fc4dd02fa485424b869f22fa267234fc55d012a127c34f84bf1192137490a844b12fe371c54f8e050a5a51b4705469f8d3e184478d4715892e0b7c0544711a42a374a37bc6370622115c152947f131917ee38a85fa8d3f13740be861100e619ee7f1815914fd1846add84dc81c7503407144dd81c2025c22b8f1709ba1d9c0e386111c0619ec47e88cb11a22324421891920ce1dc45cd90051daa12dc8bf82eb2f16402a33dc0e108ae13743b38097038e18447018337134118469bd900a89bb038422b84dd0c12184401e8fdd0d1e0b5c03493871f2212141ab82cf155223dca888363010a1ba4011929e8c23127c0708f1709ba182425f88c90896184476a931b200a478480546119f7a014466c900a8c1300f4968900889bb03842ae8e02890f4df400e82e50d1218249d140e1935e038404b849f08ae18443b381c70e124f0c46488b109ba121c0408eb306663c7226ec49f2786232c42188db0b92112c29389410f0a59041a285510eb61c4492e8edb1a0a4a4492784dd0fce19ec3d54611935e038422b869f1e360b5c0348f0113623c32034d0a3090a0b84020925d040a48e494f83010df21ba437b89450c220a448b8910b06be0dbc97a80cd0cb600b4aee806893630b3c3c0835715521bcc55c49af81c2126485192b301c1266ebfe8dd281c303844cd869f2162127c78d84bf119643f478e96771e190386070899a93333ed41ca89989343060490940e181c223f446588d121fa217443f89a10d3e26924d6c5f71357137cacf49a59e363c0416285151e19268607092d31a2e1a7c6e940e181c2266e24f86711e0d038604b8457038e266c34f899d01c205cc78640e19d664c6c0708f18933f568c6e3499b8d3e266c24f8f1b097e232c7868661a1fa05cc3c091ed08f619824cecdd32b463c024cdd2d30d3e014466c97c91bb126663c086a8932f126485149958dae4f224c9c8ef2c452646102824e931f11b454b498d80e611b4602498b8f2231345e84989812e115c0e38563230e262c025898d0d1e2ab424c898f1a8a3c1c7da82df0d12149c0b08988931f504c46588cd1086204c93e8f011f060b7c344832f0a4e05848cf924c931b3e647e2907d10262334a40901322760064968498ba30e37b46f08dd31bf605cc29382c11c1654b470682df0da22ada4c4d3a32a5a1be41138fc6930f0b7c344832f2f3d261616f8689065e28422b1c983093e371c76485631d81260ebe489819bda25fe4db8e0a92fb3e0c99c8dc492f73824a06901c92f30b141608fe292e706d47be497188ae0a94236896b92e2115c3b3896b1f063784210827317ea3014b498c0092e33ddc99c8dec92d74ce413593db1bf515967608ec90aca371a4b4cfbd1636402a4b3c051281640724aec46d1c12048c601487180a2502c827486daaee5202402c5270f0245e2352c7812e0a47b2335c2851f85103e33c849f0896504c464866b1daa461c78b8e03081e4c6c802466ba8262324833894d1f7918d62358af287d759ec8be4285a8262324833894d1db509de25b93b0848f091c24b90a2848f1d9c27f88fd1196234446990fd10fe216412385f304ee08f41f5813f05920bac352423d847a3f8a123c8d110fe010423582db040a44e41238261050a251438f86eb0c6a19ac03983eb29ee09da1f5d51f1bf508f62e787c4838f04c43b383eb047a071c7158e7b1d0639fc4168297007e21b42e494f9119643f446d880490db513c730482daa3e36c2402ce6f2df61f92357d7370fc9071e3b381c71db2401c2e49019289e53e4464906720d60bac40286af1f8120162e494f9119a))) (q (ReplayFast.packedGroup 6 0x16c06a817b092e45f402d8017242a115c04b81310ece0144a0584c71f31005e02880171bda4d7c7e2401780a2016c06a817b0a6e127c66c84bf1192419c0578189028a0304705849f00a212fc4649067015e22c4a5b80e70ae2233440988cb282e0bb4178844b2b461ccc049803324220d1c00b810b0bd2080202dc05b00d20644142819108ae037426e806901c223f446688130ece016c2e580710275064604b845701ba137403480e1038e23f446488b10666016c805413baa3e387a070c177252901a626e805b01ba025c22b8069038e03847de8ed51a2e0d5470140e1812e115c03481c700b625a2034c4dd02ee49cc06e405b81ba127c22b806900b60b8494a9457051e038409d81770ece4f0c46490670622219c03980512e7241da09dc06900b6037494a809708ae03840bb8767038e127c9e188cb21fa236c2e4808102761abc767413b8c6e0a3ca2b805112ba505a02dc0e1032201a406e809708ae08440e3845704221d9c24f93c31192419c12c8041040a0d5476d932d2136476c206813b005a016c1874259893e014497689668423461cb32866b2039064603480dd012e115c1088767038e038424f819104b20d56102804100ae49cc584813b0059084606e80e102ee49ca034c0dd08ae084403483550ece5cac4cb8e0886ab037494a817709b901a610880dd012e115c03481c706aa115c03487672e5649746e3435591fa2324458845700d21d9c19983e480d31a3c22b929502ee01a2108c0dd012e115c1088355038e42c44bd435586aa084406e80e1230e05dc9968eda86ab0374070821102ee4cb4028849f07d645f4175847f20ee20ac83388b5119252dc25e948109da16aca2990108423127c22b82110ece5cac3ed421181ba03840bb918722fa0fac24291dd081a5fd4187917122720db4b51420f872a0e6206ec0dd041e08441aa828581023b52108c20f04220a141aa86090c6e1a3c2fb81232cb90d561078211050a380c83d900a850b037406a809708ae071c8c3820f1da908467c8820f81ba127c22b820f04220d5431b82850ece17249e188cb119a204c99c925d1b8e515c9cf8edb0d3a3b3a142c211041e037414243558422083c06e809708ae071c142c0d502ee4ca48c38edb01aa461c0bb8ecf059e05cc9f64211841e037406a8457050a1d9c760808104210a168c38ec0841f037406a849f08ae083c1428355081e1d9c9e1842b08a64b4c7e1445391a221fc13593db25a63f8a215c14f1331103e31b918702ee5994091939f14fa0d960b98ece86ab18dc06a849f08ae11b41528565230e1d9c2e493c311a2233443f881312d50a16142835525a63e5a1aac28500d6035422b8ec1230e1d9c4478348850b035422b8ec1230e1d9c108d72b1bc1083e06e80d5012e115c0e39187041e0844b328edb01aa025c22b81c7230e127c25f88cb21fa088e76787ef1db9084610780d5012e115c0e3918701ba267c764420f81aa025c22b81c7230e03747604195af76502a0a7c5f70b9223f446582c502ce26aa06ec09708ae053c3b381c701ba0654438896928ae402c9bd8e02832b0144a05819507ca515c80e4195893e4f0c46490671196226c028940b015a0f9480e803d1f32114c7e240dd812e115c0a781c70ece0144a05900b00a2111c31088fd11a22024465885d106a601c464940b03220c4406e805128163e620c8c0512816127c1b2414f829e0354028817705ae02a40518485003a1b8415b414f8322053cbe497a51fa9053e0c8814f032a103c7ea41959eee3ed41ca8fc502e619e42e0853e832301440a78cd92016014466c8fe5093e12fc33088ca829f053c0ca8d17032106560a7805101aa0654107940b1bf1065606a8b1b203a5994705414f829e06547de806b130506560568195050a40720cac9b7029e01ac06a8177015a4cac00e893505d641ac4158813250e158c7d5414f81aa06540a7820facca3f0a0cac051032a073e66c901c832b014405680d52cca33642b18e1e83232a947bb414f9bea37c44c48df6820f00cc8ef40d581aa053c26e84971e0e041c91084570fd9041e26e814f01aa041c7838497270e49746e04107820e137424b90a3041d041e06a810703224efc78041918422083a083c051039e03540a784dd012e115c3888767032223f4a0588cb11a22324c0384471e0a20d442e88090c42037639a906700a2024c225803b0bee0d1c0ca810706aa09b411186470022141c06e41cf89ba125c10790a3039d084626e8497012e115c9108130839f115c1088767039e035404b87e703210846107922309b9083e06a814f1e0d073e0e7820f14da1372107c0d51ba5073e0a780d51e164b4c6e840d581aa547c10740d581aa084410781cf09ba125c8518497270e072c22b8097032223f44668813119643f492e897d1b860b3c2fb93651b9d03560a784dd092e035416d97fd1bd9091e1758a7881ab053c7da820f039e526410881cb012a137404b849f08ae064447e88cb11a2234c87e891910b2091c215867928160354bc5861f00aa14bc363840105f621dc4a494030f5110ae76686391fad091e6fc8ddf0cf20e5482d42118e62083e26e849708ae1d9c0be921f041e137422b8767029e08447df8a9f1d91084626e84570ece48540a795951bd9083e02880c5039e02540a7849f0896091c0198d431a7e) (q (ReplayFast.packedGroup 6 0x1704a2d94c31192044c0819067068e481c68f9411272a099439990a683cb0bf407281e5281a00c46868447139201841f88f80888f039417e93ab281a012c0f28fb105a617a2030c2fd294e0bf401880e51a1a240c153814d281a079422b8fab1f023b1c69e968313921d9c7d785d7036212dc9e88061086210dc95b42fda7d20bf21f8c1e501ca5f6c24f84571f563ebc29882d9093a3ecc2619411300e232417584ed20ce180c9ca84110312168c2eb828485fb03942b197db0c220fc40288311093e109ca0b9807088e039c1ff862105fa21d442793d7279a0682308d5a70ac70fc40f2861107e2079431a86190ac60794072849f08ae187ca09940b119623240008d571162026422c84ed050a447c0b78ebe8c6b0fc40f280e5036a158e6f580811d8d0fc69f483f101ca5f6c0f28f8101ca23f44658d572fb6079433090ec87e30fc40f280e508ae18d47d58de51d86504ca0581b5119600047d48d5701324c6c2b1463583ca039431a8ebd1f021c8c4b9463581ca079424f86350e46199c7d7940b0002525c1638fde8ccf03940f2849f036a5aec00094970cc30b1c7c5463581ca079424f8ec728160004a4b82c71d7d16064658d5724310fc60f280e50b023e047c483f08b03079447e88cb1aae160490c8fb08b0303940f2849f281600045ec8f9683cb16040f280e48a8b16d427885448b03039424f8039002e525c16697f90e51157601c97be89e703140ac80de8663005c74140e58aba039215cc53509250966049849f0896347c47e88c920ce22c4835939528621b042bd8581278908d64e48e7c8323005c26e8e7a81cb005c07282591cb502ee16c80ba8263020471b40e581ca096400b936304b2005c73f8259002e36c40728259046a04c400b8e2b1d0239ec0c892cc8263039422b8259026208d400b82b90bae14c474086d3093a5be474242b986220a9c00b84571d0233bc36982d90972159211ac0e508ae09640988017046a02046de9413119643f419882b91b690cc6040801716520c146d495ff0b1a36da11ac259002e39fc12c8017046a36c215cc7ef1b5d08d622b82590262039400b8e2b2db208d473d95c7119643f44538e82846b005cad38e7d0a62175c6748ced053a0c447419413282e08d446482eb0916419c4589727272a52dc742818909da13cc2e685a315362c3c2088bef05720cc456e4259aea6096230ccec50102379a308cec3010237922f4d35f1f15096612c85e90c134fa47c845e981ca09647ca84570ece18247cb86d30bd23e4c29885d7093a5be47cd45e984b23e5407295a70bd11826bba8ad28bd30c4422b87671d820d249d582bf2eea3e5c36980ba84b309649f4803927520e661668fdc81772714baf8305004602ec05b8b2d034a4c7212cc39908ae09622b2c95b26d50e661cc803927520b347f043998aca039436983990bd25d8c166845700d611ac15f84952b4e1a247ef892b0bae3f9c2e68c968bd31b4c01c849f27520afc1668dfb053a17a419c8fe705d6503c26145cb86ae05bc06d4565aec60b44a94439981ca15941cc84570b9517a6369843d0f22176c37193c90c32200a2e5c0810da618d22b6c2cd1d9d0e6601c849f1d9e0b3488283990b9a3b5c39b8ede8acb03942b685648b1b127c22585b508ea5c9425e456d807223f44658d5701322ca45e045659dba085476d456382c61d9a207c5db2d3d039607280171cc2103c6f687292755103e07280171cc23ddc01c849f08ae103c7df85630ece173c39491048ac7005c7308f7700724c6c76484ff8e525bca207c0171cc23ddc01c872907310bc60b78fb481cb0394178803905864ea21f2cedb263640421bec3c706f90bc6072849f1f32504c4649067129a3b049f48f9105e21c8c1f242f1802e253c00087292751039600b84570262103c27f8e831cfe0394740849509a20bc46d8931b1cfa13c42da8475098a151446888c91d0a246445e922b0b1a0bac0c48a7885e3005c02582f12d7613b488f8e7c89a3005c22b8e2b2db23362072c01719de33ac22580e50cf2504c6d888c920ce2534715931b00ae39f4b5d966d240638fc28f81792d4e5b840d2951300360eec26844eb89e216d42a28ead0dbe1e8c58384eb164d15162ed8791160a14beabf84fb0a66159a27fc40f08ae04c400b849f1d0639ecad18db109ba516c73e88c92636419c4a68e2a89bb11d424f85c1097a232422596792d75131e1868453835e29e2215d0fd23da36ba207c0171cb50f9602d8f968733127c3974355ad0a447a178c49f20fa4a5ca184285a79a1d9a12cd7530ecd08461658ad2840314dc0bc9314834705d4ba2419185d6199c835413b85962092072c0171cb6568c730405b806e2f6200bc05b002d035600d937080b7016c0bd80d4802f005c072805a80d3081416d803d052e090c8b8860d06be068c1b5830f2da2479c8c9401780b60354a8a80691bda01a400b80d508ae547c3b391871d91042e004830880d3016c06a951500b603540bd849722fa016c06a817b0a6e125c04b8457021601a40988637054a04ec36f87910ada16ac26288d1119a21fc40989708277115c31b846d180a09acbe88de080d3016c22b918700d1042e06a809708ae042c8c381310c6e1eac152846d2251042e00b899f1d8103760bd871480d305ec29b82df0e5a4464a0384b8802f) (ReplayFast.packedGroup 6 0x20413640c7802e031c13280c7002e5b5ca0540c78db6040400b8457018e03346dc931b1d4616342788e47160e03d4b5340cd802e127c47e88c9116250c4276911f2b2a3a8a063c6db00c2115ca0681e5007e015cae290bd0c5a18cc0638a790dfa0dfc0d280cc8203005c080831105fe044c71980e3032201841478051282e0bac16a872081c7005c67a8cf700c2083401980e282270bfc00b8061093e112c30f940b28265034021805111a2232446681911c6a38bc48c88b12cd2230433c81130d8e4c44712924709be38c43d084ed035203fc2d196010bb238e217fc01700c2112c040826d1d523a6cb5e88af1c8d09b600b940b281a010c6dd913b022636da080c01704da02b40288101281641fc7548e9b105243f4b3b8e7284db005c7408e7f281a044c14c80171b6a36b46dd94130cf210ac46540e5866209b417f835501ca1b4c0308291199e182c24f909b05d61c7c835866d1056186c45a94f081cb03940a7435581ca09b417f804b002e053c1a3ccd91cc10bfe00b892d00c109b6072801704da503473f426d80c2005c22b826d0aae36e401f82ff05c60a3c4c942ff802e0994136c061002e115c30f826d05c611a417f97db1b4d0bfe01f960515e109b600b826d163638aa132c2651cd109b600b97db1c4d099600b89b71c65064600b8da72fb636e2080c0171c4e5f6c73440e58202115c3b380e5139223f400b849f119222c41aa8e7c820303940258017093e39ec836945a81cb115c3b3806101ca0794ae781008207176c368859f1316122c0ef916482030794040931b0202125400b84571d5613ac7514101815a005c080829903c9040603081010206573c00b84dd1d55040e00b81911d3d040603080171b7236d42d784c51196236c16e8daf02e6185cba287751b7e1b44a7240e588ae1d9c03080170c6e040407282652636040ca8e8ea684cb005c24f8dbd1b6e187c88f941309da224a072c1010c6e115c3b38061002e0394040805702064b74132861f04da1b7c7588757246509b62b9849508ae1512132c767163a1b7c2ed85b51619040605684570ece005c0808299002e36f46db940b04af010c89d4101802e04040da8e9e8203520446488b1002e292424f81008207015c96e803f2a5e18b422482a92915039600b81b51b79031e12b85ee80c3005c0308e5b002e0394063907b00c23a0a063c0e50206127c2e084bd119222c40308017018e0ccc741415f89be2b7a063c26d02be0394030801704ca031c17f4343832a38da17fc4570ece0394081849f0b8212f4468887f00c2005c730826b05fb4f6c73740c7818e09b403080170531031e13680e50206127c2e084bd119222f445888d110fe031c3478061002e148427884dd2b4e5aec2c484590b0e33e467d8e6d1c6e001c02a805303121874201826b10da091c3af83210d06250c40384290f4d0a66715931b1cf9040e081826d80c2079600b8db08207031c08181e500c2005c1368e9e83cb079414c42fb8b9a2c420f2c0512d76018407280171d060ccc45a974d03c90a6603080e5002e09967308b1b1d05079673e87371d09040e063810302bf02040af410383ca039403080171d0606d408141e581ca115c0f287670b9e1314468887f00c2005c713826b27b638a20f2c15f26360184072801705323a0a0afc061029f005c71541039cf61c8c73e40c780c2039400b80c7020636ec0a780811c6a0144a058eae829f018400b8e6b11fa2324833814f1c6a2534757414f802e018475780e511fa232c41a8061002e115c26e940b1d4a0004004931b2f721d9a081c0c701ca23f42fb88d110120794081831102be0992081c0e511fa234440485f703ca031c46488b100c2005c08182fb300e15c439a8621080e23f446488b10ae21874c0384ef0e6a0144a0b842707fe234440485f703ca21fc465885d21fa127c13582c5029e2fac28a86470d520c8c00287410eee10b41a188ac85f7040c07288fd11a220242fb81e5018e018400b82fd05f636b217ec5f711fa232c87e88d110fe217424f826b058a053c5f5851508a20c74191862107e60bfa17dc10301ca17dc47e88d1101221fc0308637002e127c22b86db1cda38dc13582c5029e2fac32386a906461d9c758873f0eea10641be931b0ff64af456a4131826236f20afc8fd119222c44688919119643f424f861f066619e4a0581132e1a348cbc586c700aa1ddc20087a9128e0bea081c06101ca005cbb28ce319ce040a063c061002e031c0af8dbb00c2005c757801700c2020471a826d80a2502c072415f81ca057c07285f711fa234440481e504cb039447e88c911620c4403080171b7a33e467d80811c6e15c431083b683cb09b43a2864682bf23f446888091232232c87e88c90bee127c30f81b50cf2502c9b2970d2f16485c3639203059e1d0c3a08761080232543d4411391fa232445888d11232127c30f867928164c44363857f2405031e03080e5002e031c7358ce319ce39b4081c5f711fa232445888d11012246424f861f066619e4a0596ab2f161b1c02a805304da0f22063c061002e3a04072826b00c2005c47e97650bee0b143548451119623444668cf919f6187487e885d10fe202428a8699000a191c23d867d0e1a1d0cad684ef09b6031c264406181ca0bf403081e51206057c6d280310096024424f844b1392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3e1e78a8687c71874801436187c60d8456683e715510f8e5388a6f07c62a0a0d3c01b2c9d052e3dd8cb881f3052c07c81a701d119863308ae08ccf47647ed466196461f0c5934647964a2c8c3e48ae0816302c4a8041fd9b4600b20fac1f52fba07f2310cbad15562ebc5dc425d9fce188412e463597865db465d87bf18f518ce39e86f4879b0f1cbf68c70878f0f1c1ec83cd18d10f1e62783c718a918b6572888b078e0f64561434386863f6a12eca7104ba29ca310c62d0c423a82316c17502ba3cba1a1cf2306863a322a0c541028918860b08e4a8c3b3a1480a95fd20190f7630e83dd18ca0f5463e43dd87c60f7462a461d983a31041ec8c288c3310646298c228c2f40cc38e46119dae178476f4603884216f48ae442b885652022f7c7b90bb917a633480768bc3108c2dd915c8b1b0434a6045898a4e453a2bfc4ed0b0d15c60b0894a8ac71294a2d93bb250d15161618b8489df1064b7844eb8072137c19444dd90a62144421906728c9136e3d9844509a3178c5e744c985862f8a24dc4a52b8e500446480011515121e166910488b33c1cbc290e288a33efc2ae8f92889321fc95c440786ae05bc2034447859a0b0c7da442d89421294771442b9196236c07244298a4205cc2a7442786ae3162132c17304c90ca61ab86310652126c40f44078fae037a1ffc49905be0ffc0bb80a887ff12644c243f182e6108c3be9189077351242f043b7a0ca023a1aac09f00723e3a1a3c20505ba5d2c35a434382c23902198c49506c61cac3c9856e819f065c067431b806e507217fc2c71fb50bc61338315107e0fa41f788970eba0ee213cc3251ff509b600e932a84cb4bf48464259a65205dc243421186a60fba0f2c91f231d071e0f28fda832b06540e38e1683cb1eccb4b8f40838f06546f7826b1bc50656be88fcd04de3dea030c2d321d900ae16982cb1f690086305936a802f127c00b8813119a12fa00bcfb7002e00ac0108e091bf60b4c0e394131c1500860f28021032a005c03084951c165f6cad78e0683cb008400b8980838f2b140154021802e01846e38e0b004248b403840c78b763832010c017004238240638dec8043005c6e38061255e005c7058195005601846f680211c0e182ca0988d121360b7443f82eb0dc637ec7068191858e0c6a010c0171c160654a0988c911621c8c98884f11c09005e108802b0042018400b8457038e1d9c0c8814d01a605c40b78fdd2b4e07947ef41c7838e0846010802b01023b3c0b7819083cb06a42eb821303f1071eaf09335005500860c8802b05e20084063c211005500860c88021196200aa010c195018e115c03095cf01020a3c01f802b0322058c5e087670a6e588c01081a1a80e12e42ba40c7832a00ac22b8191029a05bc0b18bc10ece14dc98a802b006e031c0158061093e525c15f95cf00c200fc22b86df2c0a57147f04195832222ac0154191a20200aa0a7c8852a1104c62e69772818f00ac880816f1fc900ae0638017105a04c400b8331018e018401581018cf2504c46588d321fa21642e795330be639bc9b2869707ba5a42015c1310056018400b8101040e3a02080c06102620cc40808051002e502c75485572a6504c6198810100a2005c1a341138b9e2592080c0171c56031c00b81011cc2031c8ba88d310b2005c4254101839601c4741402b88ae031c0e581c70056014400b940b1d0500ae22b80c70396071c00b849f005638bc9e188cb106a0d0a015c457018e072c0e380170056173c74f8071036a13147328e9911a2234cbce891910b236d40808e9d2f160bac60a81890376349c72141018d1e0402015c0c72e56031c0e580170226115c06381cb038e00ac06384570396071c24f93c3119620d400b8e6d13b246dca05402b818e127c9e188cb106a43f446d85c900c2083400b802b2cde065473a411380e204c2080c63708d213945738c87190a1b7c3f887f70fc21fac3dc8c8918e63234645874108424b243ac8c8e80574f0c4698859119a2304465883511b61724084816709be1f14b0081dd01b6472c9d985250055039e26f86a481cb16bcb8440cd8a4e5aa2063c0171d06115c3b380c70202044c06680612826232445880e5029e0144a0b857105d61b14b9382912a660b5472483390822196c57c40e5a8262324458906700c2005c24f80e7009650c4276814f282e4e5412c82eb0312039473e40e7a8262324458906700c2005c6d395a700a2505c9ca94b71b6e0bac0c484ed01cb175c8879238819b031c08084570ece03940898017019a018414886372826232c87e8191029e0144a0b82eb2e4e039c7508e712a661dec2f9970c81cf112ca0988c9116252dc833939501ce0144a0b82f92b4e01ac1888061041a005cb5e81a1109a21ac2728ae704f22a620c8d53503c9044e91680608203031c07284570ece005c08084d11cc1040608080ad00c2005c22b81131b624c6c02b8299252603c427885b5160e5b145824113802e504c46488b10202127ca1884ed223e563c73e4101802e0334a0988cb21fa39ec73080e3acee39ba066c0171d01031e07284570ece005c08080c7019a044c7198061018e005c18880e31b720a3c028941705d60b5453b83388227040406380cd00c2115c089803f051e502c02196228227005ca05940d00a2369a066c0170102044c0668db88227) (ReplayFast.packedGroup 6 0x114a189d001062616ec250836117c20ffc7414361894216ec7cc8fe521623a0c1638343958a1302189c08b01763f12045c3ff011503be318908f1625022e189808b01de1ee434783a91cf23b4c01082f506773e3c2f8882310fe2c4c7ed408b81de022c7dd431381de400212ec2690bc103be1ff87b90d1e2ab4010808b01de0974189833b1c62397c17a8fdf12522c4a19dc08b0f721a3c556802101de097418984a306763b142e68be08677128c3dc82f51f2617c45f0882310fe2c4c5de43139efa3b2c73384471a5109767eb8faf1d4e3bc412ac5cd048103be3dc868f155a008404585bb094203bc12a825d17c20a34715430199725a1c63c428d85ea16ec2508be108f239ba12ec08b1cc2095404585bb1d9200e42238be284ab022c3dc868f155a00840778f771cb63b0425085bb0982232483388cb1aae0bd439490e481df12842dd8f9901de16ec7e28e83048300e426440ef9d9a2f8471b408b87fe022c0778e7d1d061e8c24a87b905b20902116d3270b9508860bc853706622e620d1c2d90ac9022e3dc8311054e0084077849501163f6c7c782cd1ff640043d182d9101e2aea045c7b906220a9c010808b1dae3f7c7c982cd00721e0a045d12301de1ee418882a7004216ec0458221034600e42438fe4811716ec891822d0f46022c12a8ecf220618c212ac0390f4616ec24a87b917c60afc120c80f164d08b68918e0b1f323f9401a848684433e640d1c7a30441022e7c18ec11bc200c425f94d117c623441f383db011503be0778e7901de068c7fd422184aa2c9a0d1c0ef0f720c4415380211ff23e3c0d18fda81df03bc11082551cfa564c741422181de1ee418882a7004209541209013094608848028f9302e208b2120d593048109563dc96870f5e434485c926b0dd2191c877833c8483402c7cc8fe5034718c484581a283cb2b8ca2a40ef81de07947ed40ef8f720c4415380210442448c12084c11196234446488db11aa22f407782551cde39ec73e877d0a421e8c07287cf0a0e161a12ac4c11196355c01c863129a209460b88fdc8483404c7f2900b1c163a0c7cc877d02ea00d41ba422d807253420f2cff91cf219ac7fd877d0a4208dc1d140ef9f063e4c7c881a31cb502968098edd1c162a9c78e40218042126499681770dc5008601080a5040a476c16e909b0ed61034bfa830f06fe0e041b681e526d6093c07780cb04a907968ed876b05ba431c4d182408043079411682e3004108de0188e008463171c11b92a508e608c211bc0311bf64154a968e0a8463171ca6841e585c608b49b580a5045a08c424a82e301de426c1808303280a1b8c0f281792a2608dc21b8d93070908de0bc94052a260c0ca84901b046e364c140423788e21152118c0a5045a0b8c868820521364dac07781e50cc210dc128930283cb42ec0f2422d87c60b8c05290d123b6426c3b5822d04a243048638240845b476c3b587990e321982110c5c70b764012052c6a5014907d65508ae1062a2b02052c0a5092a04620a5c495092214d429995070d65046634482dd0d7103e617b915e814b03e40528a172bca426a052c0f92d0e029417186b50c1e22a408c9003002e3fda08cc5dd0de903e616e80f881f70e7cbfa40f9814a03e411686b50c1e476c84d840d044103e635a820d0d1e5424236833f067608dc85c83b2814b029424c82e72bbd029616e80a5007e017428190ab165a1ad4b128633287e4b742ee80fb051e17ac0fa844108ca101488680f9030903ee35a860f0c0e00fcb43866d010a009c11881eb2af604642a0840501f60972052c2dd0a062cb405286330032008c60995ee81f718841a18e3d0b76052a052c6b50c0e2cb428180a5215e10c407d40a58a065a1c3888a172bca0c4c7e38fb5051a0f3c05283608e231ad43038b2d0a0610dc218934108e211843b483388a070b74281470d8f6a1ebc1b586e90ea1187623f97948a071ad430783e30e9e191a146c1ef0c3908e628191da845b11b457940fb845a0a346528281047203ec5fc46f5961e2c8c3e08b26868f1a241a3420f8622083a0afc5c502bd1b8e16e8990849f1254127452ba1361c4a22ac63708a913560d8852a80531f24014434d869a1352269c01b09a51a0e84b86828c7b1254495448f8e7a123a284c4910c79115e02b9292885b127c2164337892e0cda193c4570a11094619382508dc312b458141cd89460732362c09317911a8609486a08c030c545f743f5858e18020a3c03f028d0e261c483f48d831ee45da453b808225121d1c175254907d622283a3010607d21c1c7671eb908a629d849281ef00fc0448293243903b602b80b9230200fc1b7838301da03dc11492748d5f247c23490a5213a452a1e9cc83173e0f4c63546a99fda05cc7ec4503814a463a26ac77309aa1c0a269c4d30a050ece57b8ac715f22b6c3ac87bf0765140e07d85028d4b0b74a72469f8b6a3efa34ed5630acd19b696e803f260516c625797d889c3138433685b11df63d8a067c0cf1d6a3aea34bc6971dae3d4c0c58f188d2f033c75c818f1d65046608a81192a1a41920a5ccb5029632da29dc5390a751a0e48f90a50481185e79f8f0729323efa270c61709c23daa2d8c5bf0b623d82336c5d31ee616ec7b6466b9ff216c47fd4313956e2a841898ac08cd324ec2de8fd08c3b2c3c59387bd1649)) (q (ReplayFast.packedGroup 6 0x9ac2fb979a80b7016c076466f8b6a2f82336c4a10cd71604260405b8942016a330c7810cbb05cc09b44ef8eea13ba323c105023d1886ac788bb103247ea2f5c7c5006e4b2c42945d384e64b7c92d457f9216237c0b9944a887f05d4a85854a876b0ed421f45658bee30322a6d10d0059150608681732705145e29085ad0f021532283c10f0b72145a00ac1651661003e1348035002a003a281c67912ee4d6a269c2692369003e9b29397001e2422243d58d247910160b29538865305bc194430d804e134a076c0ed1f7d041e16d89cc81db4044076830d1ff6041c2439187080a25dc78c90052d7a404a083c0ed1ff6005c0838507201d03b608380ed2022140c7ef82c905b62ada295c565201d03b68088ffb061a14ac00b8fef1cfa0b2c6ba80ed2f863b5a076c4b52c5603b455b452b820e140e091857f201d0c368088f53061a3fec08385410ba6173c2818fdf084213148ae88d104c221fc09f82eb0a55174e091857f963215962fb8f928a83041c80745079cfa0b2c7f78e05229a424caa28ed6861b3fec73e97791ea507462339068820f3efc8088ffb03a2041c1868405242a121e76b8e0508a7011466c9012880b05f48c38a7f1e3205647ef430d9ff60c3424383e708ce39f476b845320250c367fd8017020e39f47f7830d1c0a0b2caa8901283a307447fd84050a0e3bac70e955d2095141e70297e11192419c76b92712025101620283e683a33fec0e88107200a005c7f784411c0a461c270c15b1e310016b598865000907460e89010890f39f41658e0500625bcc76b41d19ff6074473e90051c0a5f9491e41d1a0223fec0838487061a074476b445398ce098422941d188ce41a40e8445385ea0b2c56785f30cde186cb6089131236355c41890e4861b119ca1089312bee35d4186830b2d5d074625281d11cbe3ea47d782cb0b820bd4ab341d183a20bd422991250be22b3c63388230be6098448c865d0cdd114e16284a504821304679843791a210dc46441d19d4e412c2e08240820f3efc7fd8453090e074477784a509c238840228f71020e3882270c4671ee2173c27090691f591386777905105ea3dc47ef83778e165a2c3e241d19ea63fec243845303a20ddc08d810914d5109641e830886ef140c233837709c2141c17a8425052e3f7c09f887b10f243f445f9365244a5b02212c4a51a720ff61fe84bf11a2109446445079f5e0b6c61944e18a060ddc233803d1de63b1427082970b9e17cc7ef8acb192e19d421087490fea31da1bbd0130b9e0dda281c2c91fbd13864238ef0890f0f9c7fd447985ea5b021bbc2c529f2232c46888c921fa21fc48c8ed71ae60ddcb3944558bbe08ec587445383a23fec8088f53002e3fbc2208fdf0842381400b8fef0b9e043c8ba88d111a621fc42c967c888f448c9a38fde888300f4233891c8773043c08d8b6283a33efc8088ffb07720f9c20281d0886f0ff4212c87f12320dda0e8ce7d05963d4c76b81d11c0910162338af28807208c48c887f103635cc76b837720250f9e00b8fee87733d4c73e80171fde0ee47029421247a0bac411887f027e3f7a1dcc0171fde12d42c79123002e3fbc88685cf12460ee21f1c2cb2aa10936165867905ea12c45678c6720fe24e44a6938f15de1b2c12694fd009a100c47d410b8216087a1d9c0cd26e6154a118c0df26b2154a0a1c2311ff60ecc0a187b901160c4e2e98312877339f47df8be11f25050e118808b077212541e782e507c63d8c7ef842527f63d8c7ef816528ae3854082903d1e4a050c0ea8f630312062c7738071126240920a1c853106a050c8518fa087c70f3c1dc82e5092a08c41d993fb28ae3f7c21281650ba6005ca2f88d310b207740ec8189020a375c707818b1262372a1e7c2311ff608c41d98fdf1cfa05a401b839c877308c404587b909c20ee41d98ffb28ae448c8028e0502ce041426088d310b24f947ef43b984623fec11883b32026128c73e96a520090ece04582311ea50e8e0bd849501510c068d6877084631ee404585e304620e8c3dc85bf20021e8c7ed842506010e8e118808b1e9d0c4e2f18312873f23444648919117a1b82118c08b0f72178c1184381820a58ca189c4450f6631e2118c5bb161d06be25a80630f4612842dd88c90702516445e82eb0c364544a35846481df1c1c78e408b835e3fec045823101de06bc29b80170aea12d47f740ef835e03bc1ff8e7c81df08c424a81af01160c4c00b8fdf1fde1b8c03184b51f26552407743139fbe125418984a3073e0e8c0408f090dc63df44768d571196130a1d1c0bb1be50e7ea4488cb073e355c0ae9244846306bc7fd808b046206bc8c38e7d200a3f7c0b883b31f7e0e8c31243b3a30e39f404097cb1c0a240c7f74231835e3fec0d7808b04620ecc1dc83ff1d310ee67ef823107720ffc7ef8e3d079e39121dcc4231d4e412c79890b10b8e1df40b085271f5e0ee42a843db82c20f3e293952c8767022c0d7823107fe02ec73342319fbe025c71e8231058e02741d1cd571196448c9fe9004873f02ec7844231812e38f47ef8fbf200a02043be8230862702ec7eb41af81161ee418987b52d0e434485c8361035e454435e846b1942328c3e48c768627564c1894381896a018c2dd84ad0f4623444649459123222f430d922b08ca11ec2bf4375802e3ee21b0c7b52172) (q (ReplayFast.packedGroup 6 0x3b40dc8135042d092e04e819302a22c54786413580ae23cc25085b50982232c46888d31aae21fc42c8017026a12d48768e6f1c9e04fc0b28aea842f06e447980bf01da12842da84c111a6216410b8e2b1cde393c0cb91aa842f12841a14135826a1d9a0dcc0bf0333003c07688f3094216d41a186b31d0903c605f800f01da03c41508497242a545490997fd029a0afc00b897512ee06642de95b711a2234c43f88590fd212d47ec96571e25066625087671df23d64220852d2fce4e5a0c9ce4f162a3d1a09ace7707223f62078c00f0542485406782a12a2a003a067c1c30d2e2a2205fc00f0326596c0c980ed001e400c0678ed301e239e4165803f1e9e015c7ed842102d20274411881b0b4e21fc44f9063200251a49b2813f07ea1dd42f982eb04c20814a46802d06a603041f483b12292122cb6a80bf1e2a04d40dc8bfd07a5064e076800f2006033c76980f11e9e015c7c782c50326125c01e951524263c540a6803b0ee203147ed8849108a10841ab887f106e035c07f91210109064e076800f2006033c7698f8f01e20ba473c8f4f1fb605a421085f11046227c43f85a7058a358c6b3870b07ea30ac5c5824b05522f2c80081990326063c9b2821705e10aa67ed965107363082078c057242a176c73c809105963f6c1dc85031fd64744800844b0cf20aa494980f109e205bc1958ba902f23c52154c5031fd6112c6b4900100ae4b7401f8d651ffa588c30f82830552444c6598a7917aa0bac2bb888c8773485473c82cb0bb60ee417481f51fd6119c61941f5a42a39e47c780911fb607d478a852d0e0e23b20facf8f242a39e40bc81a503ea5a9a1dccf8f1cf20b2c7fe85f70771033e00780ed0e6a1cdc0678f4f032e12bc6b18d671cf21cfc1658730819f125c05680cf22f91cfe7a791151cf11cde7a78197095e3e3c162900105ea2a8c2108fda8e631cc4a20473581da003c7ed92151cf21ccc78a817902de29fa399d4d510363dd2398c81b10fe2464833824d200103962de80e48e430114be9440985d623c20fbc179241e07dcbc987d085430ba4a3e8ab683eb0b0c7ed82e902de44345b341c9ac86125c9c6817b003602a49f0879f176207241bf82a11ca21c820e4c1c9081256ac0fa4413895e14b40a9841289bb0a5c565441389ba59320fac41303e91c8615581f4819f05ec06781c31511129e25388908a2b208c40d887f1232419c12690488773048c1748c44801f03b400790091ffe16bc28a87211db61cc42ef8f5707723822398cfff1c121284a2d88cb1aae1cc48c386711e351cc6740872f91e6457a390cfff20121454be48e088ae347a493845158a2a11547ff45159ffe145476d9009002e3fcc25a97df1e3612843384515a01216bc28a8f5701ca407228ad0092906232428a8e811fc615c478d817702e629fa28ac325201103961e584c480b7000483f400f81da016c00780e50a2a115238fc679230e3c5cb6e96668a2b145438ac2db156e19861648fdc8a2b005c7f68d711f220b1428a8e0304d2198476a84b500c650844988ab71542460418582ab137606ac61e8c2d1fb919869de900a8a2b0b1400b8fed007a3f74a4188cb11a243f442e887f0a2a401c22093171daa0984a5a900a84cb4d1c7ec40e581ca03b4007805b12ee0992072c00f01ca11522bfcf592f523e62111d7a91f19039e10780cd08821a447608ecf0afe1fba066c5af01ce461c0668ff51fb23c4c33c81610a7d03362d7844b2902232c46488db21fa0334b3b96691e19039e3308ece819b3c740668fe481cb03b4290800f0b5e016ca4088cb11a2232487e887f01ce039438a8223284225dc4ba82eb2782382ca9f8f988447088c7604715802e3b448c38f1312ee59a47fa40e5802e14842d7897712ea4f0407287139fea1a462208edc81cb25dc4ba80e528b9039e00780e701d9158e2b18f9881cf1484a4088c909421b1446590fd11b616bc0738fe481cb520446588db02462c6434884df01c91bd689c971522e11a4e83397fa84cb25d4a2e82db24e62adc0a68693026d041e3cd8b24801f016c0768ff9020e003c3898fdb0592461c78a80950a420b6c80089cd095a5a32007c10704ca38047fc805b01da3e3c37a8715230e3c5404a8637058a14848018d651ad2358c6b390010cf21f64256800f1fd617d42fc84b5284224c40319181061606ac95b9131070e1d3495f85ab122a1e843d287fb0eea4fe4226880d149d041e076805b04ca1c7c76981071ff11c7e7698e011f1e0b1438ec269277a400237ac2a502461bd2132c05b01da3fe413287130a423f6c0838ed3230e140c78a8feb23a2400404a844b2d19041e29084af01263f6c16481071fb61e041648719a7f24002132c2650e2b3fe4389cf4f1fb653d447085a70dc759dc80042659ff2148413287130882400476984e5095a024c26f8a232d1a3f6a132cff91fd616b43718ed31fb609947fc46e3a30e3c5404a86e311b203347ed47139f1e3ff42fb8fdb2d66242442f80d08817200c20587f88e23005c73b46e38a421b8a383c81b0dc7534c8004503adea24c202dc6e301da140c02d86e28a0739eca4088c912ea140c74146a58d4a1b1237acffd0aca3e3a371c0ed1cf21b861928ff88d7b380476995b31e9d1ae6022826912f206f2359c5db161d145616485148d4b24e42c1938e8ceb) (ReplayFast.packedGroup 6 0x78c24a835501a2448c1d48791081e046422843a9802e3fdc2ae85031f350d560cc81e3092a0d547e385db0f2257ac22c8fbe86ab03440cc81e3092a448c1aa901508a21e4408c4355a2461a3c55685b529062f8446588c91aae0e449aa8354872300847cd4355892a1a3c55685db0f224c5462695eb02963c0476094d51f050bfe252974083c703440f19005224650e20f1c0d10b6a1284455977281a303447dd4103857e06247a540d183320bfc06883d30d1e0ea48018d6917a2176c3c8814d02f23c5408180c51fb60b1c01b8d690d1e0ea424a8f8f2c1a0d5ca49856709b2037c41c882106a9040e305810308ad03467fd819905fe400402b81e3092a3ff480185db0f2257ac7ed8f150a5a0e44498850303123e3cb0692d70be6212443180d087233ff425684691fd6187c278839126ce324a0f1c2ff20023ff47fc85ad09ca05c426f8ba72632329c0f18fea85ff06648018fbb07ea0f4c76990011ff60bd42ed84950f2257ac626868f07523c545e8814d05fe52421fac3d320023b4c7fd85db092a1e44af58ffd02320bd42588f8f1e2a0b0c1f4c26b03364e921e9c6e11ff50f1658d903483ef419c04882f520fe4e3ca6a8aef009e01340c4819f0aee15f40fb885b0d9e346433f88fb0c4d0ee600b8fef136a3fb21c8c0b705d642f46598bd50afa15ec3679249262101f6205807c87033eec4a68ed2833302940078fc281db10147da40a581da003c052819907023eec79f85b509420aa47de83b9078a37b425e88d310b20acc78391c902a63ed2159c2b303120e42159c497096a14dc2499151056658b21e2d5150c2d0ee600780ed03323eec79f8ec9032e56dc46988590723570c0b28fb487030664007854308aa3eea154c3751f75097e25785b30a4253d412f88d90cf25f1212fc1970a4253d40b688d911c6419c45e97c510b24cec55e80b30b1619f40ec804f2852100412f419981da003c7e380a51f7606641548fbd0d3e176c0be8381230e3c1c7da815917550e066f684a11d9256c425e42a99bda0aa4180d18702b63c1a154cded03935f24764419981da003c0528fbb242a3ef47da92150f025e24215413b82e2472a052c00f1f8e03b47dd80a51f6a398479f96030721033e39d8462814b3eec05285db0d3e2c3a052ce61014a033a078c4df085102967da80a51f79033e731802b1f6a3f2c29085ad087d029601585210b5e10fa007c0ed001e029480f80cf1ffe3f8c0788f570b7a04ec1808f1a82773ffc067817b1eae150c19b917d2a2a3e5cbd48e0881e303c478d817d0cf503c68c38edb242a38240be8543066e45f47cb86b92039033e7ff8e811fc623cc0678f5702d2580c04e40cf9ffe033c78d8fe31d02057447997710139033e7ff81790bb63f8c74085b502de2eaa05fd7a91e01029605280bf027603b400780f1019e06641c085bd2b6e234c42c83b911a221fc4658843002e0f140a681c900c60aa40208205005a03049a794b91e190aa600b82a8878b16f4adb88d310b20ee424b917d29c209a42c896571e010ee66fd96571ba50e0677c852d012a3d1c164838105b63d644e6963887033be42968ddb1e66520c46488cd102649f49018f58833304ec05280f1017e003c0768199019d07267ec8421070106660cc817b002e125c8be81c90b7a56dc46888d310fe2164154c2a929c216441a1c421027e043c93242a99f1a08ce4aa8fd8839305ec24b917d041e3d1c7998f59006a09a42da9483119645740ff90fd10ba002cb3983d90439066600b8ddb1bf637fc2de95b711a2234c43f8859027e0bac8a88189235504ee076800f017e03c40528f4f1c023f6c210813b0c8e3c5209dc17b1e9e3f6c21082c91c02125c8be8f8f04d20c8c7a78fdb084221f48bd85b92d21033e0e480ce814b003c07880ed02fa04ec052918703323c7c53f81591fcd06662ed94a502fa125c8c3801714fe2c3c0cc84b51262508415684930a6a4ffc593857906962c1a0cccf1302b23f62052c0bf001e03c40be84970466066409d80bf01da003c2ed8343014a0ee475980950a5a0aa21dcc5b50ae1029605290672ccd0d0e2ed8dc71ba6024c29682a91c15066605f800f01e205f424b81990467383476f8fe7059245f47cd8269277a40820ccc00f01e2125c2ed95eb0f1e4fc40be80ed1982139c26692bd160e2c9c2bc8b0e8277003c078817d092e02fc700813b230e45f4a528f151f1e09a47ed815906ae2dd41198b96827738047698fdb059205f424b917d0e3a3e3a078c0ed017e03c40cc813a85e35daca4b413b91e60bc409d80171c9e39bc73b95b708421024a10413b894204ec55b80170686508417582ab15aa43b44118d5710fe232c18f95b7078a3d1a1a1c76702d23f62178c2f11c9e36c43908e2a85e343b43368823103616f443f891920ce348468e8eb9049a3d620ccc19901e10aa62da8a37278108de78991e11fe9085e0b78fd8837321fc48c9067049903c605f80ed001e400c0788f4f1c0239e4165915f104245ec7ed842102d24642078c0f11e2a39e42968e010596457c40d8091200212b433c897710b503c62ed80f102f214dc0d293d91cf23f6c0b783bd07761edc5db8b690afa2eaa078ce011cf20b2c8af881b20ce355c11b8ed30d7a12bc55385db1e2a05e491340bf801e02fcb2d80f0826b57dc6b040bf817e)))) (q (q (ReplayFast.packedGroup 6 0x16c73c80fd254202247ed866708460b1c2ad405b811203f4045931b1da639e4800805b01110a8e151837505463eea02dc2f51fb6199c163831710f621e46ab906700b6027a151c0fd0112022c15183552636005c7688017242a10a473b82f5002e3f641e2c423074b0b1ca384355811203f4045931b1da6022407e82a31fb6108c90a835520023fac17a8051129a20bc415887f116a0c7c15f82c726d6492c2ab4355811203f404582a31fb6485498d900105ea0c5c1aa8878862f108c589831f058e3972151c089054603f4045931b002e0ffc18b8e2d1dc23b941c0c5c7094650ea18bc0fd01120a8c00b83ff1cee005c7f684a52a810a8e07e808901164c6c76980fd054642c4044808b1cf24c6c80083171fd6545c1c04317a046573c1e242a381fa0224045931b0546101473c42a387fe03f2083c53f22e611eca6684ba81fb022408380fc848b005c7f94107a42a1ee43608106834f0b241628ebe81fb09147e18245034e03f41518297007e005c98b8fb8854702243dc8fc10e860a8c18b85031d910c5e73083172f8503f60d38089048a39847bb80fd00725bcc764931b1f7e0dd4b0781af1f8909160d38089048a0e9401f80171fe60f9414b931687cb1ee480b874322ce0c5c5628e80862f0afc18b43a5848a069c0448e811f2e00e42e68be1099212841f243178d062c8a151c4691942425c35742a19d823b742e684a317c1094e1cf84c0848b069c04488f304a609147378ce919d6005c73b83a91d0638ac4929720848b094c15081d10112069c8e8824484a7069c04482a31cde39fc211877b04a50a8e0d380890b02459a129c5cd0e861f548b342458b9a19aa0d3cfff034e022490a87b91fb61e6cb8141a79ffe39e40448fdb03e24002068c5c3062e11eca3040898112091490a84e52f1e4032044c24507fe03442ec8245242a069c98d808909ca103c76a408981a21764122803d07ea2f1402e84b30c6610240448245242a5e248e6408981a209141fa8089242a13940d385d9161e2c041d29009200e143c2888b2314d6184c04187150e3615947c8408980ba12cc3198bc50bb200f4a9894630112045c08a8253054603a489887ad213d0fd60d38245242a03442ec83f5094a005c78986711fd909160d380d1048a3a1498d8edf1f8e4084a3a82f50ede1ac2122c245034e100406883750966398437883d39f8a504c4658d57286a3ef2122c0d10bb2069c2008451096609141d286f11cf509160688401034e1144259931b048a4fa43788ed4848b51d44658d5707a60bd466c86b100020afc04c814d048a22aa1e9c03727d20264805814d07a511460d380171cee069c068931b002e3b4400b947508520bd43588435858e3f62214c0171fe910062008fc30802069c0688e6126363b2401b802b2de510060d380d108023a042b983e5006e129447994968803069c068931b08023a1416597c31dbd100606881a708024c6c2148e7b1c56129400b8e77096612fc46888c91232419c7418939271e1e842ce4429834e034420e92191aae232c98d94131db9107616597c28803069c068841d203e150c26f84e50bb2100220ec1a701a24c6c20e8e8505963b7c01b8be8883b03442ec83a5034d103e26f84018b82329a1d2c5c1161d069e7dd81a707fe0e920fec45f2a6e07f21d2d00301a2069c90a8ff90bb200f42008bc500ba12cc31983a50813119c98b87e32a621eb421a865510010e9626f921509ca3f6c7ff8ffd05925dfc8cc86ad186a32a42fb83a488033f6c2ec931b07ea3ffc7698f151fd60b243c080930956149c225871887eb05dcac0853d03520fd48b141a7834e3eea1e9c5312629069e73c970b080203440d39003263612543c885d72bd657b47ed8f15006e0f4c77b440587a617c47c741a781a210047ed931b080a3b4c80082c7013a206c40f9067106e41fc00080091ff2034498d84df01be0d4c1ab8f8f05ba426c49180fb034d10167ed82c707a60c6a133c41d04ce0c62200c4011f750ece3c0844b0a4e1e1442d88b311b20eca200ce792e16034498d84011dd2411c1658d9d1b42145404e44019ffe034420280d11fb605bc16585d9013a208c2d3887f1232400417a9469127213bc18f41f98bb206a4a038179080203d40fc87dd0b45101698d8ed2880314c40d494072bd60fd607a94fe87a7206c1aad06720020e047f541e185ea0b1c414882f21fa21fca3483df063d03460cc83ff01a103c62e080f0820700e4abe40d181a239840f080d103321a3c0818aad06aa12547428cef1d0639f45e885db0f2216d40a681791c7e03141e983a91cee13c42978cae87a71d1c715435581a20cae2728ae716010c1e23a886c83c3034473080d10332040cbab8e851d0639f42da8201060e12542ed8791192e57ac0698469175624c428181e12c1a2fc43ff43079cfe39f42da8e832eae39ec57381b50a4239dc2a784b52fbe0c1a100c5b51c56131417a88c920ce4c7c71f82010231078e3c895ea823316d473d8ae7085239ba081ce7901a30664347809101a22ab41aa805703c60ea477e81191f8e1a7c7df8fc51f7211d422584f110da3ef424a85db0f2257ac7838b8902060caa1d4c05708ce57dcb5841e386aa03440cc81e3092a04647e385db0f2257ac34f8fc11f7e3f1478394f9036a14b44658fb910864b6449841198332) (q (ReplayFast.packedGroup 6 0x22404d95f728420ea425a830b0dbe1b6c2ba92b70bb61e44972843b01ce39e414c8e6f0b6a0f32081d22b034a091a04dc059011248543888e788113021c98d8059242a0224891872905e102260448087098e4c6c02c805b0252072c7c78d69013650841d484b512620c2c36f8ffd0aea06ac88987b90bb61e44135853525ca44c41c38fdb0f6e1ff407383ab06ae2f7c5f2837d17b9026e04390012636022402d8feb01361b441b0931b1ff6016c36890030f4612b47c780591fb60d5c0b782210b6e13c478a852d0b0e239c6ab810281370224043805900b61b7c24a85db0f2257ac78a8feb20023ff430f8f8f00724c6c7fd8fdb02ba11a499188b3106a0d5c06280d701fe026a073c3632a960d741cd86e917b5026e331808d18863172044c0872636016490a805b02521b6c36e807307523bf4bb5808917a6005c2da8fee811301642ed805b00e64c6c7fd81f51fd5021e02c921500b6022404380e70136396c7158e83022e57b43688e7d051a3a1208bc059242a026c7418e2b01121d8c674805b0dba01cc09c87b907f9026e044805900b6485404381172bda448c07386d108ce18dc00b87292ed6026c6ab88cb09822ef407d81a705423b7a0d3c5ab242a5dac04d881f106e206c8338823123221fc83f82f5034e002418f80ff08463e6c0fbc35702de035a0d3d06720fe0bd4006831f084640546c681f6822f016c02c92150112021c07386dd242a04e403982e9022e3b0410a8edc822f1ee4233805d242a04a4bb5809b17c6045c29884b3163e18cc2c7953109f21934328862b070a44c483283af06c61cac5a041179036419c41189190b4e129407d86c52ce624e49c78583080503ee2da901281cf016c02c92150112021c36f86db0bb61e4424a95ed2bd6448c39480e71cb638ac7418e3f1cfe39f417a83e881cf448c5bf80e71d8219bc76b40e7a24634a44128f8302ba3c02043c0171cee3b447fa8f8d1ab6357c2f882f5010e0b0cbcb88231fe221fc368831f0cca3fda066c179077a50f497b408980b2016c90a8f8f1ac6359c73c8ed32002021c16180890da2400c17a83c51fb5022624a8ed305ea12c436f8ffd0bb61e4413595eb037a4e9478a8051290a57b47f5408780e603f42f84079811a5e0caf4405980b24c6c03c900501f6021c02d92d320121b6c805871f08823fb203cc0fb00f242c402d82790db501e607d803d25a2016c03980592636015c05680fb007a021c09486db041e1104aaf80cd022e045413e8d7723c9016607d803d25a2016402d807903a21b6a03cc0791daa016c039808701f6016401e808908ce4c5c32895310966039a044c0791d823b5402d807304023b6203cc08701f6016402e803d00b604a4039808908ce074498b955f0dba0a2c32881152a625c3c23f84b30e7a3d2488680a722621bb437c807911ee1e74157862d1fca3f741148fde80b303ec01e92d104a603ec02d827900b601cc07d808704a601640d38ed50b823b3c0b98781020d039e0738ed680b309e425280171f1a3fb40398fd90d521e041ab805902ee19c47894279852e44e48b8865b2e2a577212ac0171fd9094e06880fa8403001476740fb810e016c09480fb040239ec00b8fed0a0650841d48f9105d644fc803420181f64c6c0438201096a5f7c89193e90ce238fa100c0870e22021c07d931b22460ee207dc08700b6080473d8ed504a603ec80386d12b9e095480640fb9daa402c17a80171fda5e5c7c880fb200a520c35882c71fb9094e8058d6b1ade016c039824381fa4862100c087002e016c1218e2b1cee129474182f504a6080436884671d0a171c9fe88cb11a20e7c46d89191cfa12cca98861b0d9611ec8e581731cdd080602d8087048638ac1298e83094a1b7c10085c11cfa17642728ae715f9094e74182f5094a005c73b8e810db6119c1148e7d096654c42e0861b04f61302114c4a52902148436288c881f70174259863302521a2484d82dd124603ec97786a70451090e9f48086847316ec12941b9858e553a068c03d25a20222043c087007a4b440438ff90112139426f8ff91ffe3f6c164878103723e3c14b80d0837305cc3c0803b06ae1b8c484890b106e237c06f80db2896155406280ff1ff616ac9ef8f14800b0b241ab826b0bee0012068d13916120b6c3068c0b1871021e02d80870f721b7c7fc8e7903724c6c7fd80d12b9e08e20dcce7900b6021c3dc86df1da606e480082f52b9e0cea068cfff059603420f2c1e5263d06e602d80870f721b72043c05b20063fe473c80870da23ffc80082cb03724c6c5c28ffa837339e41658d671ac63b4c92c80fd904606e440d40879cf23fe47fe80fd00ae4c6c7fd9001048600fc2818feb08d2021cb114243a6363fec11cc5451f1d03f67fe8e791ff235a402d8ed30112400458d97971fd63e3c102909b23b60b743448923007e03ec121860f0c0e1a9c1a68493096609e2044c6db00b5021e04382831921016e15180fd0112022c25986f101fa0ffc02d8e6100b60f4c7dd805b854603f4044808b09661bc407e83ff0112016c07e808b26360d5401f87b92136476c10282dd2b9e03ec208823f0d0608e4624843886ab0c5c2b9835505320bd472d8e7b071e234443f8b131cdd0d5698d82a10702095612a8f90862f3a0c9f4900a80b70a8c07e8089011612cc37880fd07fe) (ReplayFast.packedGroup 6 0x2324833803109460114a90826119b602bc17581890946525c15f837d24721a2c10a801b241e034a10ad2372bae463a094c20d042a04a20e4c2a700ca0d8419d81c91dba0e0480e86d3092a005c7fa821705d240821c0c58d05230b4c7f241c986c20cec0e48290861b0ba476f4217abda0f3a0e4c6d3092a072410b83cf05d20e4210bc4a30261072636984a302620f3cbe081c8826314c400b95ed093a085c0988ff68393069c0e4901485230cec01882911db6553c17bc2d31d9d055e0ab8eb285230cec186863707020a441c28d811b0a01cc17b810d28de4914a6d82eb02de173495d96ec861b011410a830c870b128c018954f28260b4c46488cd1aa23534a21438180620df67cb97752a9d0d8676a97a520150d568a384c486770cec715434d8da657b416c8689079e0d0631e8e8486775e94741422da2be0414116407f8dae1754219807e865b5c741e1431b859a5bca186d20d1022355c658924486172314a67881e8603053410d42ff83525872178c0311501033e39e80ce85d31e4414142af887a176c3ff8803257a552c1e641c9aee218c2032c065039237b2154c1af28bd072603281c905520c04a6e8f3e8007000c00491de855301949f48e60839301940e442a389be5802150c5ef161d097e0d28246826f05b409b825e8403419c1004299a7720cca140c2d3104908060cb828104010a3601c82d1209a1d4a145c7eb0f350a0e344974685031b0ca434221a1ba088213ed48111a2232448c88bd078613b4110427b8f1a1ad213cc5c10a9d094e08d8a68826f1de409b4247860a5d7c01180b6844312842d795da834f050c7f3415b8f0205cc167810682930b4c21f4125a6b24cf2068c167072e2c82032c0d1054e069c0ad8065029204941108e0921624aca110c0d1034e056c15380650292049425186791bf605843c082471bc21fbc48588df1009052616b8dd31bf603840bb8de1265202a40518e090906006c3c087ef059e052448583b102e60d5c44e83ec80cb49746ed8dc712820b5c2e48cd119aa374c6fd816d00ca381429098032a5a236c706825f0aa238243ba84990d124d82032c2d7002e37fc2e48cd7094614f4259872d1c1253e447c88cb059e236c87e8de10fca010410285f324a2019489c415b834e0344153822124ba056a123c2d721460814584848507624a7c92a86e9120a2e3429d415b82b603840bb9329048e01cc6c3812905ae02a405192f50906121400e9513056e494492042478cf205dc07082d70152028c2418485003600740a282b703520bac123946f06c9091e4a8895314de51747ef82cf1f2508a633c8527094653e49e088cb1192113c22688db24aa154485a877f0451088611080d082b75f240ad42298eee1b92110d25d29ba166a104c53d0e5906de172916b222d032675c892f1d9d019614081b7019203ac03241a7834e382a100c5212f89069e068925d034d056e0ad8eb283eb1a24aab410382063d620d3d7c91db904ce75c8aa51ea904a676d8f97154a405a081d3991db903a6ae38ece81a3005c9f48db11cee48ecbe48e2a819751d476e408980ae0cb41da808480f759dc17a890f110204fa00fc20523b600fc1de801f019603a4973405b896617f202cc08925a601647da8fbb00f64c6c04491231f8a3efc02d81291cc2024434f80d107521b447dc8fc7089611d4b7f93c511a214b448c81031e0d034602c8fbb00f64c6c34f8fc51f7e3f040da94f91f72232c2818d570c623dda04dc03f01d20212044c07b00b2026c7dc844b1f764c6c7df8fc31f6a022490a91871f7a3c1c04a816129e63f1204dc07b00b604a41d486da811301ec02c8fc31cc200ac7da8fbb26363efca4188cb1aae0c6a03dc08925a601647da805b00f602243688fc71f763b242528e610b9a13044658d570c62573c7bb408980b23eec7e1807b1f6a02247e2809b242a07447de8f772f121e042e087ef02e60d0204dc0591f863eec76484a51cc200acade408980b20aa2043c15903360314a2a8209269901ee02c807b01a2398203dc0591f763b2402d807b007e022203dc0971eee1ca469440598136021c02b92dd00b2485402d8129098e069c677807b0136015c02c9215034e3a0c0568299010e140c73b8cef007e081401680c1098e016c09496230db639fc13080e90d120b748ed801f25f60ec471f80d30be614b4b5589010265069e04d84c7010e015c96e805b0252069c00b813500f6026c98d80870a06069c00b8fef026a015c01f8205005a0c3426392dd00b2016c09486df2c461b6c2ed828301d2476c889801f20ae16120d3c09b098e021c02b92dd00b604a46b481a700f75b9c22b82970c9e045403d91e51985069e04d931b1ff635a4043850300ae00fc102802d061a131c96e805900b604a436f96230db6176c14180e905ba476c889801f1fb6415c1638bc68137016490a81a7002e021c04d81f503a239da0fac05b010e026c0d3801703ea074476841f5ab9e01cc0e882cb002e356c6af8ff51fb20bd407e809d03c243920d3c09b00b24854043805b1da640046b38d631cf2573c03982cb01fa53bc04e800120fe07847ed409b8136021a09cc4a105fd045e02e95312e1e225491840e7858e0b2c7f14089840a022204dc205007e016c044c6db0d120b74985909a810f016490a805b0252021c056931b098e))) (q (ReplayFast.packedGroup 6 0x9d413c42af85921e04148c9252ce50886110948080cf0b7c344802300ce0aec9979586850b12644c342818d125ed213ac00304d217a493e425b85d6596211ad413119a204c468887f1196217442184a300c609a49ed927d06465964005800905d6087413b915107ae0f04b838ef8837706ec49841cd8312073210bc2012899085636993570f2200820ecd31d077e41d4afc95fa826716d460040c788ca193c22f40a5896a1c94498406589423efa015c1af1cad005624a81c8800700546f6801500ca3ef4063802b014a01047da800321623f0a001d1611e7e043c00b8fb91f8a128ca0980031196234c421885902660acc0ec8f072d1e3efa099d41311a621642e78fc702665ccc15f8b5283b3504c469885911a224642e7810f002e3ee425a84a305663c1c0a981d7031245444b7916c814b00541ba8015018e01947de802b014a3f0c06384b5002a01947de802b03b23efc10a8f3f26963c1c29b872c842b1c948bb41d9802a0194af68fbc826705343d981dc814b3f1433c868f0946504c46488d3117a21640998fbf0d3e06bc7e380a50db60d6c27681d91e7e0accb188f0683b3461c2ed896d2d963c1a099d413119a204c46590fd1eee128c54f8f3f021e000c03b886f106a3cfc1808035072a14c441a90fd092e59cc3ba875b0add031e00a8fc52f4a3b22015c01500ca3ef41ba80c7096a00ac7e18133036f081416e91db0aea14241dd92e4826700540328fbd00563f0c1ba8fc50946398401895ed0d3e2dfc882402b802a3f14730802b2aa1031e00a8ec905e2398200ac0c724ba00540db8dc7018e019470181331c0a381c70581d91c120b9424b821527f6374a10ad2232932376a0ecd2231bb616f424b867929f25f4c46588c9001a43f4b368dd31bf605ec0908d951bc106de31b801500ca380c06384971c1604cc0db8e090da6050c1748e0c836f371c9118ddb1c0a065c2de84a5092e334466a867929f25f4c46588c911a6002c000800d009a217483388592cda02cc6e98dfb02f636546f08165059e0d5c0ec8601043904ce00a8dc700ca380c0638e0b002e37fc09995ed1c1104ce9118ddb0b9e125ca7c88d310b204cc6f0804105c23654311814d2f6e374a099d2231bb6173ca7c88d310b2376c16b811b021203546e98dfb02f604ca063c015018e064e00b8dfe818f00540328e032476382c2518db1032606dc70582151bc2128caf68e05006e37eca02816f093a031ca6842158072371caf68e0503c60b346fd41e3892a2f8c48885ab0b76374c0f18e0c836f4f346ed41939b62371c70497c305a637ea098c5cf1bb503560c58d26815f16d4a2a4015815e49740578065002a0354081c0171da1035612a801702063fcc9f18767020a00cc00b949f267e0bac789817b036d0056057806502060cdc09880d51db60b949f1810d02363ae400a80410c46064a00ad3e31d72085429b817b1d823b3c1988014842b4f8c75c81939d664d2caf68ed681ab488c01984a50326043c9ee818b031208540bd80d50f3d085678d95ed0d2d064e7ab8f5905ca51bc086974f05d657b449a89610d2d04c676a900928de0bac197893482070d8424b81311dba128c019810d24463ae4a0980030b9e232c46990fd106a21644ab8ec11b2a053476780d702060772098c04524465bac0984133859e05945974131a6be3d62094c2cf2ed10486167905a82070f641ea9672815f019415380af020604840948131002e3fd4a0988cb1aae49140a680310946525c15f846d02663fcc1428ff11fea5c6413a8fef1fee1d0c3d18af50e1a2be2099c0171fea01240998766826304c400b8f38826312d423895372ebe04c425184bf1196355c9229619009205a47f14131ae3211c409841298206048400b812903263fd4b9487668327040c090812903263d6400b8135096a08540d1901c842b00c42e7972d042a448c1489104842b043c2e781890376430c78e41938242064c00b8135096a068e36981a28327040c090812903265cb40c482151eae40447f18169238e491210ac0492c2655420c9d72d0376128c0c98f570a0a5dba0c9c4a300923d1c0c982808253005cb8c923b1fde04cc7f986d320a616d41e78fd902523fda099c0172e323fbc235948312c6232459482368243005c91d8fec820739ec74181031c9e01c40248e771d02125409981211cfa16f426281af1d0a07263c886d50505048624a84b50a621c04249825b0bda4544727914708e20484087906e82673a0c0818e4f00923a04038834d1ced04c68408ce129920dbc1b692f882531e441574103860a48ecaff82351ced02be032833b015e040c094813100624e6408184a300623d440998f33282654840e088cb1192098415f8d5720ce491466d814d05d6426c91c8339066a121424887870db1040e018810282635ca475c4129867600c409486d302623b5475c8ecf092a05a41ce830c82630bc419d4129894600c40948edb0f123b3a094c4a30c6e00c402281292b360e12094d1df1ead02be032833b06c202bc76e8031025203eca6241299dba04a4252813082533b74252901d05220702057c4a3039201941b0833b006211c405782f11db2504ca4b88cb057e355c922814d04ea3b7c3a181291d821a0c57a41298062128c2b69496815f128c0188129292e02bc17b8eda815f504c4658d57248a) (q (ReplayFast.packedGroup 6 0x19ca3e80fc8267128c0d7920a81fb000c13484a301d3096ca1040b99cb63b046988d2d00ef03f491e4067802e019c6ff8067002e3fcc05c806700ee42c400180171fe209cc18882a5131d01de05c807700ce000c00b80e921623e32074c01704d21a2416f863d1fee52943b381052996517a05cc01700ce3fd400184a3002e019c73b8435038101de00b80671fea01dc858807700ce000c05c80171fda3e347f785af290215c44688ed110fe03a4119876681d30b7c3448f8d0932461c9d183ff1fb20a1401283f11fed02e600b8fed002e3e341118b6b0b821d9c768825703fd026600b8ff52aba3b4203bc0670006005c73b80171fea00c404c406780ce382403b8067017203a48588dc72bda38140018de10266381c1358311054a1a2416f92fb1bc2000c6fd93090a1904ce0018e0b05ea129434482df0c7a38342dd81e51ba637ec311817b0582108c00d879f03122a8a074c0b900ee019caf680031b8e36c47058e0501ca376c01b81e3058e37ea05cc0b9216201dc03380b901d2000c6e38cd519a2382c7018de11c0a024c17a85af2902232c46888c910ba21fc833948720fe37ec0cf819d00160004006804f0582099c9ad806d100e0d5c0b982250cfe09ac46b85fb0d2903a624c8dc71c06129434495570ce2374a05cc0671b624fa4701407780ce382405280671c1212d46d8807727d206dc70140778006382c2518db11bc22f842e08e032bda16d4702406da9561312033c00300ce01b476d8045039d01b6033901d2826000c0368067202e09cc80e88cd01d2204ca6f839300ed01b605c806d0082018c102802d05b6082c09982278c46368a105c063096a532423286570c9244e2099c00300ce4074804813300ce4024a6f94dd1ead01b603380b900063f8c105806d294a3d5c7cb8357020a25e4897406d80ce000c03689791f2d082e03380b900060afc0368fe3062201cc7cb8269203a082c808800f0f72108c3d1968884172a7ca708f5680db019c7f18067000640247cb901d00da04ce80880e9290101b6033901d006a000ca6f823480cf02e4556800306220b7c105806700824c3a033c06700da000c18882df0d124becafc849907464e8a036c06700065f44019806d00061264344955704a1019e858800300ce57b416f86890c7a00cc0998269044e249c8098fe520420b042f042279d9e0b0430841339d823e4c7cc8f9b008a16ec91740678006019c036c033015609a413c82692246548425f8ecf1dae0d944658357058216bc41a885d00da07fa055cec12aba3e62033c00306220b7c019806709321a2425995570e5a18cc28f8539044e142400e80ab029a04cc128c25104f33b54493900a84a3548476e8eb3094619c2105c0a5017106ee7a382c11e6506e6a708f508267000c18882690b223e447cc952d1f3502e605c827881d301cc188820a817303a405c800302663a0c73f818384e600cc4934133800601148a68cd9203102e607481831c5612d403180b9031206ec0dc8e7d000639fc13984b5062206dc73781330e52180c72741bb837239f473d822109da220a099c4b5037239f40018e7f04e60c440db8e6f054a1ca42f08e850bb611c409941b9800639fc1398e83094615ccaf68701284239ec30d82eb2826596446588d1119a236c43f89191012204c19086cf0d96190c322807707ee11ec34087c30f52250c47293930a2615a20c1c183224600c4001827b0372000c18884b5036e2dfc0e04183800657b425981831dba4064805806329be06ec05c82731eb23c740c4816b0b11060eaf68031000606e40dd954d05750266a09954f11960b1c6ab8251013103a6001818301d23a0454e88291aae1cba12ed7c9201503a612e80e91cfa3a0c022907f20ce2324a408e7b1056204c3449287245e396c2dd82dd068103a6344803101d20acc7f282c701f62f8a159c04520fe15c44148d5722be0afc163863d177903a601880e91fca404c80582c717cd03a602280ad20fe20a48338d571192457c16380e91fb90976af6825d1cf63a0c2e0857084bb129412e909b05d648148ac425d80620c4427f420ba02206bc00741838006082c1598183155a000c12e8e2b006206e676781b91db9097634483112bee12d40db857522461ca4a49859f038239bc73e8e5b04ba3a12159c183000657b41054183830609e213ac0c12c8d060e0c18274852b108caa34275800609ec7418e2b1cde39ec73e9413035e232c4668e8510ba204c368827505ba53943ba865c84eb16bc737800306221ca472d803504d209d48ae8ad707be10aa13dc03104f60b1c7ee95fd1fbd09ee891949683072ab40c182798006082e47995532039060e0c184a3062d060e1058279097e232c6ab818303763b5471593e71d71060e102860b05ba1a240c18e3b2e960d1c15d8a830da239bc73d877d1d0909e600183110e5209e425f88cb1aae457c0dd8e2a841712cc159853d035213948ab94e305d20b748ed860b0416426c1de8703052a09ec20885a909f2479476a93e91c5509ee368827a85d31a24159955700060c44bb58729227a525c46588cd1cde39ec72d883510ba204c13a8540856709e430583470da212fc4658d5705660aee5df924485673a0c7378e7b1c7e0f6c742427980060c4439484bf119623346ab885d1026457c7378e7b1c7e396c2938161006a) (ReplayFast.packedGroup 6 0x2f84a3482eb0372519a098c1cd000e010c70285bd00c612d4033868f00060c44705813303321b6c06384ed094656dc46488bd2c62374c29b88cb21fa234443f84971bf605ec164813f2ce60bac3ba8b7b22a1010e0038e0b0946073400180670966010c2d581e31b8e0bd40e0813102fa36c4165809d21ca07846fd417d800e000c033849702fa2fec3ba81e5057e0b145a980411bc107960038dc70006334414880668263001c098804283c7010c00394df0261010e25980071c1607346688cd500ce000c0f18dc7098a0bd446888c910fe2464833824d127211e483f938f1b621e8430d8043031211948b6916f019638342eb8de11bb60b14af341b98e1e06e20f1d4df000e382ca7c88d310b2000c6ed87c51bf507360038e030b82001c70181cd1b8e382c0038cd100ce000c1578dfa839b001c70181cd00ce001c70586791c0a148425a806300060c443478931122a06243d181990db60d6c2768220839b001c70194df000e382c00180071bb6019c25187cc8383000c17a80671036355c83386c5271e147c0e641b98006005c03382cb063a5b0431d83fa81c7055407141afa906063646888c9123203f683386a481d35c8421b40e3894619e404a83450452063492940b9927a3932055c2a10331029e36d819881330b24112404782660662003c0670d1e001c00183110db659aa003c0b9000e029c04c8003008e02ac24b80e3008a5f4c66c97ad1eb1038e00180671dba3b3ca4182c9119a5c5c40985f3295e44e2055c099014e011c12880671daa3b74a4185211192480c9af40478006114c76b4007814e02640018139015600d413480e32a42000c134803500ce0b146828d011dba16d4a41971722ba59640ff88cb119217d42fc83f305de002c003800d008e480c42e821d03d214a49f540e380063b5c5b590128197010416d8205044d02fe13480e2814f026400b80a7017e3fbc7fa80cb008207048b087668197019c0018017290623242da8f8d044607fc3b3800d230e08da05fc09901d212d404c9123014e125c03380cb017e52948bb9421065a0ab41a58492817f02648918003097e233440984d30132448c0018067097e233446088c9117a032c053849706221a3c7c98f330b6a04cc0cc8f9b06b613b4283963109b202fc94787eb2c69029e00b80a701fa3fd40d78fec81fb029c04c80e980c60104102854d0415029e04c8003002e019c0538fef1fea3e347f685b5290614840ff92031191029e00180992246019c06580e9230e508417580a7200a3e442da82c504d201b2074c0990006019c11d81e3098209a446581b921fa59dc11940cb8006019c7cc82c504d203a2053c9310312019c13e84e0813302e40538497295a07940538531013212cc24b84930cee032c0be91070eea000c03380ab058a00d4134869b2a42169cb8d8edc8197032cbd2800301fa09a476041e5814e026403181e500820b6c102820b044f089c01641e58132537c065935f0002128c0018067097e234c42c88d110fe537c10782351e66173c0f24235800609a411a8233a9c23d1a0f2d4df0006019c79983431f05029e11981e5014d0946022800319b20972053c04100060c4416d82051612029c24291952662103489c9171061e18341b6835e846707940018067046602ac25182c5006a09a49de8ed51a0234142e097e12e2e59648ae81ff119623242fc85f505de0bcc00580472406217410e85250a464faa055c0ab000508ce0018edd0ac6402a112d34702da45ca0f2c09929be000c03381e5044a08cc8a181b904c244e42f986612ed108ce04c94df0006019c92f88cb21fa59dca6e8f46844b402ca6e8f5883cb537c031800300ce032c0f182c504d206e492f81e511a2112413b41e5a4be2324001826900ce4514a7081ff1df2149c90141e38946019c0018f91110e3cca065c57f0005026606580990005032e05c8003002e032c54f83831fea088c00b8a9f07060706001801700ce0c448d194e12cfe5c5a065c0171fda032c7fa41af8946000c00b831100ce06bc8c38f131fb2468c04a85272d1a0b6c4ac41af8946019c001801704ca0e0a065c0670cf2000c00b97e1119643f48f68fd88173019c0018017017239dc1f18ff48173000c05c80cb1c56011466c8e828197019c00180b907c648f46ab88cb0195038e13181ce817302e474180b90006019c071923d1aae232c8ba8f5881c7019c00182cb01c6448c0e040e38172019c0019421059648f4411887f05d60c7c6ab88cb0382131489e88f50eea16ac0d884b50b82402c29893f30a9257ac34e849320ae3f9415686188173000c03380b928420bac1f18e4f01c639f4adb88d110fe04fc73740e38172000c03383e31c9e0cb449885930b9e094a05cc0670006602407181af1cfa02e410686370b6a019c00197172826232c87e96730e1e018c25a81e32a8a01b20f1c01704c6073caa4971e839f0fe4a7d40e3835e019c33c84a30006508417594131196234487e89190d9a1e842a480e31cf506be03383e3000502e600b80b91fea000c033947d035e073c72d8a7b1d81073e01a826925c2548471541af81723e6405c8e8300065514665419fa016520480940fda9c23ae205cc067000651f400b80b92aa239da05cc067000651f407e80b904d24ef4aa88e2a81fb019c001947d01fa554472d40fd8006))))) (q (q (q (ReplayFast.packedGroup 6 0x992002c00500fe016c0ad84b703be005c09a800300ae016408385c1025e1314469885927224e048b2805f0312026c07f822f03ad056e02d807f000a077c0ad81070b82131446588db21fa59bc46988591192419c41a8017041a000c7ec8ecf1aa2129455e89230182059c26f81092f72036cae193b303ba00041c482ed282d077e083800300b21d9c25981df2702459477c81892d8615820efc00300b2170475c94b31196236c1128f4682b7000c02c81071e7e056c76484b72702459478381890a4e105c2b0415b8006016479f85c12b06049646588db044a3ed2083c00300b23d448a1917511a6216400180591ea23ef43e28fdc800b01fc02d800503bd028e00b8ff0800b0e840fd8005000601642e0803d0ae6056c09280a303024e040fe81071d9d04962e082bf0249056e7ca815b1fc1049600181fd020e3e0c44c803b024a3c32083c78102da041a0fec4a52b0623e44658f8302ce26b2002c00300b23cfc7998f55000a3d1a0fdc00300b23e447de8bed058a450cbb4900a83bf000c03f805900b63984727838b1cf651f42e497691d05053e851847f05c24a54147803d01c2051c0a79247038207b48aa414f851e008c477823f0c1a196c0a7411d85c20a3c01e8293011a5e0408e41ad82121092041c4b300ba06b404181fc835b12cc02e863306221bfc0d681fb0b4210c427c89368383120c4eb83110dfe021408a81ed03d6077c19a8a850b42368c240407f80fe070411482358442000a114c00305c2051c0908468838301fc0e08229000600f435f80171f1a08d43b38fd9000602040c9892e846b000c01e86bf046a3f642e096ff000600f435f8fd908962324be38f0d2cd23f9211ac5c104670894001803d0d7e238446f85a7119e5bfc7c687ef1fe908a6001807f007a070435f805b04a9070603f805b024607041148fe11f0617dc2728afe84535f8c113c8db0b82089626f8b868383048c5f68f9105ae2ad41678fdc8327127c2528ed082533e447ee82cf06ba0d5c16b8c1e8243000c080c05d044501fe02d8e831cf603a403f88ca81d3000c0408e2b094a516c73d407f800601fc02e8e6f21fa1fbc1118e5a80ff39dc7378003010238ac25285c128b60a644658e7f21fa1fbc1108e5a80b7048403f810100b6000c7ac8fc50c723b742e784a50982032e46988590f2d01a601e82db0c4601a202dc05b000618e408980cb1d723b3c16485cf098a5da446885f310fe1472065c05b000603a431c81130966017401e812903260894065858e8327000c01e805b01d201742598639022604a42518f471a3a2494b9083fc825319e415f82c90c463d1c78680cb26264dd2089cf3f1d92173ca7c88d310b20b6c06ac003007a188c06a8f0681d3005c8d180e880b7000c094819309661104233858f2a62186c02d820f038207140898ece838b128c17a847912362464440883111a20c7c9c781d30981070675c82f52e3d016e25986790946125c2988fb51eee3cfc16785cf29f2232c46890fd12325c84b3986c71f8e1dd43d085d52742016c8b7869d02f650640e283c68327005c0c980e99fb2005c6ad8fb90ece000c31c85cf1da2131449280e88253000c0948639041e0704112939f108d089617a84a328265c5cb2c971f11a218ec43f813f1fc10706bf38d1d06e63ae2094cfb51eee5d6c7e04101824201fc74184a3228e393c73781c11cc101fe0018a6d1d06048403f80030202393a03fce83044a0484001805d096618cc09791471cb639bc09494f9059e119c2c788cb2a6213e487e862b2ce65c843ba807f1d0904a68a38e5b071604a47374225800629b438841e59d820d5c7674121800601640f2805d096618cc18886ff0bae485498d85310ec60484233829d20e654c430d862b076e10c40d98b1f22de1e8420884151cde0cd415f82bd0cee3a0c74296492e410486001805903ca0174090822383fe491a101c2032ad65c54a864121800648540908e7e84430b54a99821303fe5c04a8441ff851e00fca9982d52e2a463a0f2c003242a1c42090c0030bae18dc0ff921502421b640f241218006485402c843d04163a0cbb58e6f1c7e19e41ab81211212169c41b88d1035653e2105c5d727a907fe00192151cb507967378e8506ae1dec2e68c630de632da092c4df021204942b041e382d610848dc862483c332c4a6840d189be0d5c08480d0839b18e40be41c18dee13020dcc631103e20dc40d88b11046218c0b78357059a00e4194840701be18ec22e40f583f2501c0d482ff082203d42d141a18a6e06820bec00300b205f20d5c0c502b2342a0c9c3951ef20b247c2417d83321ee4189413b894604ec26f847b01be0364aea86cb0d8e0e341e4413385b21b5422193c90be60984b55413182ce2324833810909be04cc4398001026104ce0b388c920ce232c41a810909be5ee44398009026341fc7da40eb906a419cbde40c7920e10da033d1cb0a3207742aa85250051010e0758888800f4cd4a7c4003800e064c00380670006382c25180431c0a031c0d78dc6818f12d40318007008638147058067039a000c188868f026638340cc86db018e04c46ed85db02fa36c42da80071c16128c033866b000505f625a917703560d2c27e84cb284d04c602180670006001c7028e0b094619e42de95b71196234487e887f123204c46d894210596) (ReplayFast.packedGroup 6 0x53e476e404f80060eb4768404d800a003400188a500721bfc026805b009e000c02c80811dba341c2338ecf0cc6079449081f100c23b5476f881f0bb6031c36b88371d6606ac631405b80063cfc0408eb8809f00140068003114a0164040939f1db23b74001805901020b44251867926ca0a342d388d10986497ca418edf1daa3b5c21e820b02ad0136002800d00061d9c02c80811dba000c02c80811da222943208ed90006016433c80811da20b4401c804d2dfe232c6ab80611d9d01360018059053a02042d585b50b82173476b8ed51dbe07e421e86d72e4e26545e08c27055644ac1b181e51d9e297c62b400d800a1074006404785ea4e3c0e9831e801b000c002800d00b2601479f404383fe000a006c00d0006017411180432f860012021d7750009003600297c3000a005c1698fd8800b000c023804d001a01640278043010a016c002800d008e013c02680ed05b60194001829722721814306917122165774a15817c810b0134027800501110196bfe800280b7000c023804f001a0164002804d00ca021404d8043002e016a04dc00300b2026c07280c9008700f426e8297040a010c8b840c9802e111c817409b894a06bc00180591ea50216006804d009e02b40018069008d019603280ad0006013c002800d00b201347df95b71f8a044c0424065801a01fa027c005001a0134023804f00ca041c001805901d2005c081801701fa128400180590192110404d40c981923b52074c0e90005041e032804f000a003402680471f7e03b47de8fc50cf23ed41d0913481db000c02c876708823ada032c005008e0134006804f01da019400b800301fa56dc46588d31086216408384412a2a1dc478941078b7a2282081c0031d8211047c640fd80063b5c2208fee80cb011c026800d009e03b47e2804d001a00147df8065008e19e40018ec9088254547dc92b11e0d03b6001805901d31d9c2208eb880ff000c02c8f3e809f003403f804e80b7000c02c876720623fa402d8fc8810b2324252818d04023ef203fc4a500fe16f40cb84c111a621640428fc523563f92042c19711a62164252818d01d901fe252800300b2041c79f404f800a0034023804d1fbe1294056800300b23efc7a983a100b6108400b90051fde0174233901305ea0714551861b03121a5c231853702f644340a2400d801a01340238003007a1afc0408102801b011c11a804d008e00140018081007a1afc216804f00fe1d9cbe985bd001a014426080851192545411b407f800600f435f92152b4e3fb47ec85b50465013e001803d0d7e0f9a026c047000a000c73e84a100fe393c2de804d1cc256dc00b88d11192234c73b891910b2119c741867901fa38ac670861b0d960bac8a88189235639ba026c07f1c9e16f400180811c561c4404981971d0653e4be988c9001a0134027920303d214a473780e92e22396a074c00301023a0c71594f91192419ca4382f911a621646748ced059e5da42fc85f511d6201c20f811103b501fe03f85b51cde39ec001805901d24714112407f8006016403f8e772e22045a03fc00300fe016208bce5b000601640408e2b094233ac67784671d0619e40638e3f1cde066c1ab81590cc6277c95640c788ce023c08a829d02f201e408b864b0c560eda055c17903fe5d52044c003062201643b380171fde022404dc25500b63f62044c003062201643b395b711a62164468887f0b7a005c7ec813f2cae0bac789817b07d5021600180810ece3b446ad8d5f1fda04dc7ec4047800a000c042831100b2011c04d8003007a0c4402c849701120c4409c80ab018e000c18880591d72041ea41818d1eb102ae001831100b2031c7a9409b84761b6c0554089affa484c04486db03321854570409990ba19d2023c08501320c4400b8e77000a39f436d80471d05026600180850622016472780051cfa38ac0728e82810b001400180850136026408380590cd23efc79f80651f7a130446588db29ea3ed2083c0990006017408381250006491c14786f4824b177c001823b010204e40918b0b17da5f9c9cf852b0982232c464883520ce5eec99d41078006026401e805d13ae04840018081027203c400184bb1196236c08381252bc656fa092c12317da04a2083d005044e3f7a078c5c10b6a401204cc003242a026479f80c78db605f204dce61010a04840028e7d2906232c87e838b1cb639bc16793651d05021600280850006026c040842d0132005c7f78fed01e23f62051c2e1028d026e0518fbf1f7206d47e2409994da000a042c0031cc239dc73e807f8102569c715405b8b920262002c07f00b600140018059025e056c2e0809b00ae12dc06380e3002e04d4083803d08824e449c091651e26017c0c48155053e021488880ff1e69041e74184a30fe5038e0018e4f08821d9a063c15b0136000c2e085731cc2231c2208f071f720254293844b27823f1204dc00300b217042b98125018e041c04d805d0966119c230861b02ce1a44251934729f2232c42188c91a0a000c44c80e31d65059e25293470982234448c84791fc9041e00187671d7201742598467094a11847ac84c10c36041a063c00319d238ac38881d1094a51f426080c71d0504962e08fc5024a53e20adc00300b239ec7de9143002e3fb402e84b308ce1104230900b1daa186ca7c8107abea11e204dc0170326)) (q (ReplayFast.packedGroup 6 0x74039800d000e12940368039008e50047de406d803a01cc00680071f223ddc17a849a803b01cc00680070396022c00e823b00da0bd425284c101ca234443f870b1fbd01b62528fbd042e3efa00ec007001a01cc05780c90b9e007400284b30e5a147c001803d2656053434484992aae001c8ba88cb1192236c833938f0316472c78b401d800e0034039808b015e0bd400e8e7f04d61ca403640c9802e12947f685c902624f0a057c017000a3ef47308fb9128212640fa8f06811700340038017000a396c7c68f911eee12644a080e51e0207d47c94047848217c41618823103621fc833804680e7001c04580730b9e00e40068b7f17c5022e0068007011601ca04dc5cf000a072c34482df074618f434b81c309b5022e04585cf000a026c26282df000a072c05683a30d2e2324469906710b24e3c06a409b839639841aa83cb1cf9022e04280171f72173c17a83771fb101ce0068007002e00147c68f7701ca57b47c9400d800e0034002800328ae6014741400d801a00a6c028006801b0014003800328ae00343698711003a01cc74295ed0285007600381cb228e18dc72d8711094a001434780031cf6130446588c9119a234c46d88350402230442c8e7d0966163c57386e709da15543e595d3021214940ee80290a310036001800528ae072c73f800d1d0a0d5400e8743119a39ec460815e803b000c0029457001a3a140e5801d0bc60f8473e401d810a1c42006c003000a515c36a80730655001e00680071e6600e4b7982cd1e8d0036003800d003a000c02c80050da6022c304401d800a000c02c86d3003a022e01c801700065bcc57982cd08ce3f6200ec005092a000c02c86d3002e1a3c5568d331f1a1afc063801d0d120b64ba5828280e70054002400d800e0034a3a88cb1aae3e643188fe4801b001c006807301e2026c01c808a8137129445594d081173e441928f9280e71294039808b0136130446888d500722f8c16682bf29a2025c0028689092a034c7ef8fe7034e3f8406687a30e861ebc3e78b2b0eea2e3c35d409b80720c6c5de408b800a125400181c900b101ce0028495000601647c98f950b6a520c46888c9119a235445e88c100e63e6c3d1874328aa1f3c3e98f010eea106429b81792bd615bc26c95a12c022cac07f94a303e501ce36a86b2801b001c039800d094a022c2529439007240342e6839917c5022e7c8808b287500360018059000a1b5421e85d92dee0032045c5c11f2101ce00384a5000a01ccaf68003002e11a457d808995ea3fc43a18ff680e7175c00285310006016436a843d11fe00dc5b893c8801b0014001805905b21a3c556929a800f022400380730116000c3b3809b08ce12940028f591ea63cfc17a800d1eb61b440dd82df1865026e7ac8f331eaa3d4c79f85b504d60bd40dd806c8117001c0398e4e8113001c0398003000a515c727407380e61294002800300b2515c08c8e7c80e7000c044800500e6016423386d30116515c73e8e850b6a176c64b40898006001402c94571d06000c002805928ae39fc73e9483119222f446888d50006001402c94571cfa16d424a868905b20724742808b0f461d0ca2a87cf0fa638fc3ba8179019a1aec73787af171e0f7c5dd40738006001402c94571d06000c002805928ae01cc0498e771cf60c1c73e4073800a02b425c800300b2515c3478aad19de39dc73e81a30006001402c94571d06125473f8333117222dc40488e90aea04cc29b8e85015e38fa003c08900e6001c2598003094a00147278f51007a516c995872d1196053428f88db239502260428072800f0214001800500b2515c72d8e6f094a000c002805928ae39eca2d88cb106a236c573867102e60d5c71f84d701b606a474280ff000d0216af6800480e71d9c001800500b2515c38840658c460ac4b16400d8472000a003c5d924dd001600280071d020034001831100b24fd2006c003000a00347ab806b04325784002800d1eae001c99a8e80809b12cc230862908bd00360028fc3002e3fcc0908005001a402400393e91d0100360028f97000a001c7408039000601ac10c84a5001a40442da81e0801b00140038e8100723f0c03985d7161e173480f843d04163c6cb04881f106e3f8c1ab81aa800f00140038003062201647ab80171fe601cc0068edb126245d40c488cb108601342a1845527023c6c38484770ce10136003800500060c4402c8f57001a3b6c03981cd201100360028003000e0c4402c8f570b9e129426088d310b2001400180070622016411e8f56800f000c002807300d608647e184a5000e3d5c00b8ff300ba173c006804d27864a54170828f248e234c0a6833f01fe2164b4e404d800a3e5c001806b0432001c7ab84a5001a4f0c46588351fc605b43e5400d800a000c7e18337270d001e0028003007a3f0c00386bf0489001e00180051f8601cc003805d001a4a54170924703d65422006c005000648540038fc3007a01744eb8f971fc6402403984e509be0d741ab8c60800f00147e1800500063f8c90a900908d2028c7cb866309ca137c2134005800a001cbbc8003062201647ac82cb006e553a003c003000a003404080591e7e173c0038fc4801b000c026800d1d92019402e8043248d01960068017009d01360068003114a001402694151aae232c03280810b9e53e47e240658b9e) (q (ReplayFast.packedGroup 6 0x14dc35095ea805700047a74029a446005e0008fba801b000490a8e00800f000473c40058002400a001cfeb000300340008007000600ac002900b01023f142e7810903c63f92002c02b000a003400b8ff50052404c00384b5293203ba014c0050e4600aa003c02900060c4402c800d1eb1000600b800d0002001c00187131d0500ae006804e8053003400380031dba02047e2400d808600a4015800d180d00ae02180030056020402c80290946000400380051ea2016c2e08be10e09010e02380530b7a00ac0148017026a0004002868f155a000c34495cf008600e44618055096a0aa42ba85372926167c78f4055800600ac040802909462f847dc404380a615cc0148047002e00ac7c684b50085014e023802b000a014c39180030056020401484a31f7e173c5f040538056000400280030e46573c7c94047800600ac04080590052128c0008007000a1a3c556805b064e1d9c4d484b50d121c8cae785751ea63ccca498be10b3e1662015c029008e00ac00280030002573c25180071daa5d8476040478056001400180012b9e00a40038eb91daa3b0402c86d3053a0b640b88ecf0b820cfc1668b8b03de30fa015c02b008e16f4014800500060004ae784a3000e3b0401c8ecf02d25342023c02b0ae6001424a8001000e000c75c80590da607240a18ede8057005c00380051dae57b4768402980060014969802b00520004001808100b2038c00684a31cc239ec9e18017119623344698e7711b6230442c84b50b1e13b473d80010c6e00143478ae70dce04243e280668057000c00292d30056011c00180290102005c73b84b50002000c73080171cee163c6778e7d0b9e0164002868f155a1a242ba8e6f0a6614dca49834b084213f471f859f0b2e063c2684047800a1c8c014402b800600a404080590002001c002868f155a0c9c3b389a9096a110434487230aea394ca4994830b3e00aa014c4a3000e00140018e2b0052515c02c8eb90b9e011c76a93c311a6216445040478002001c001800528ae016475c809b000e005c0428ed08003000c029808100b2011c00097791eb1014e000804f800e3b72023c001000a000c9698e828087000c0408059012e00147c995b70aea232c29b8b7f1aae092a014c007000a000c76494571c550006000972900510006014800300020c4402c84a30df500a6001800525a6000418880290006016473d83551196236c0218e7d0dce2b9c9414043800e38ac001938110d100a6014804f0052001c71580171cee12d40db80048053000c00292d300020c44014800300b2396c73f835504d6234443f82fc8053000c02c800525a6393a000c0290002001c001806b0b9e011c021834900a6013e858800480873ef425180432ec23982023c0290002173c0028495008e013c029cc071cc1013e002800305ce5ff2023c4a3000e000c45280431cc200e45bf94968087001496980028053000c0029457010200042518007279a38aa000c00100fd009e08084688003000c0408007000a3b6475c800100ba009c76a925f119623346ab88c100520a3c1719247003a03fc1518ede8053000c0408007000a515c71588a5000e00a2013c0030002017404080071db2001425180431d820a3c1718027248e007476b80ff213a3b7c2da94830e861e8c46888cd1232235446087cf0fa658043ba841909b20cd417590b90d9e18d460881ed0b4a40da021c005092a000ca2b8081000e38ac0e48edf2912232c6ab80298c623b3a000c0030102001c76c800528ae38ac68284a308d2013c30f81b51dae00a476a925f1196234446488db106a2464458924b0002002402a805302e204ea014c003000a515c04080071c56175c2988029007e0a3c171919b264100a60038ecf000a125400188a50cc607940dc82cd1832317c26c86ab0acd001e00398050085001e00380291eb1010e0218047000e45d42e780ca808f001c001831100b23d62021c007000a000c02194571f89010e0038e82801b072c2e49142800f010c0068003000e00fc056930f0009010e00382dd0009003602197290019010e001800528ae003438880072542072c25283551196232441a906720ee02cc0008009032e39f404297b91cf500360238029001a010c79f89a70ec9010e0018007000a573c0214047800e4a84002404380523d5400180070ece01740029247008642747ad82fb008e1792014c00300b2001c00295cf05c60a3c00e8683005201749238007000601b60ff80588053005c2348088804f000c02c805d0966491c3198115004d0036001806d000a000c00395cf05c60a3c85880290a86393c73f801d15ce497c0068e85119a01744608739248d00a6001802900db016400380052162393a023d5ed0bc500a60038003008e01740149246808f001400382e30006515c14780170ece3a2400e82070d063a2c7f884692a4d009e0019247000a0b8c147803f0d1e2ab496e93030406009c832843103660cd424096e48087000c003800505c60a3c36a8213067d00a60218006803b1b549e4400d9d0a39dc2e684ce800f00a4023801d001a001c0e5823b1f8a402c809819f032e234c42c950f1fc900a60148047003a001c00b800520163a0c7fa89410966082478e40478052001c006801d008e3f140028e83202603ec0cb8fe50826037478e4047803a0014af68428803b) (ReplayFast.packedGroup 6 0x120c0bb8c47188a070414580828087125402140e58896129a06fc7b907c1036601993ca81a75df40d1400f8622003a064c5730285031e24c828080c312c4362405b80b620740c1405b802e060c0ab80470bae14c40188045028a12c4086805b00a64834030800305d620440c484b31aae168491c84f70d1653b413f408d801a02341108058811b003402c810100b20a3c23481ff0119030629085ad029101fe08680678f0205cc2a988d911ba216c41b801301b1014e0868aec801b00ac006800700a6016401b806702e2137ca1a881b103e419c41b807f03be021c1ab810d01be1a1c069407f819249c405740678132069c5b580e480a7001c01b8053001a0334033807f011e1b4c26f817103be13ac16683570be60b642728c1b0de61ad2047c4df02e2077c06782cd06ae208c40f8b85113e20dc04384f301be043408b80c10372063429e8781035203cc1f6407f89be01fc36981df09ca0b341ab82d925ea55b460d407f89be077c067881b103e2084458883711be021c07f808f08ce000c0af94b70a160892033c00d008d014e00680c700b2014c033819500fe03d440e810681eb069c49f80e480ff026440e80ae80a7014c03f40c7801a001c06680c702ae011c26f817109ca00dc0ef80cf09d60b341ab8823103e218c41b840705b218fc60d954b186d033e000828703bd031e0fe80cc810f00043e381de80c300c49ee400d801a01840668183021a054c00b400d80c2021c00680cd018e125436982d920b2077c98482cd06ae2aa2063c1830616057a05ac0c1018a483c0974061832e033418882a7010e0034030802b0da60a7405a867320e65e0c06780c70341033e16c824e816b1b4c23380b50a6e05e498a80050286175c07a40b588ce000c0ef82cd0da6125409786a3259a072416c90590506056c18180050cbe42cc2eb837880c3033418882a7010e003401580b500c2000a05ac05d08ce033c0638bc1053a119c046803903be198c1ab8b9303da044a030c05103be02d42eb8060816b077c02880b501ea01860af815b2b160182089cc5b025e057c0d5932700c102d60ef835702de014401c829d0962024c097815f018a07c403080051036207c21e86d72e4e265461390671162534c41b82eb05560d8c05a93d30256313a083c0af2b96034a043c087019a003410384b1020e044c08681df0c62206c40f9067106e48fc0fb81890405081e04380cd001a060c02290891022355c31881de83ef00e40fb4203818203149078132810f021c0cbc0590055021e04380cd001a080c015853702f20cc40cb4203801a07f60ab81df02be05bc280419783be0b340b78b7c8317056c097800309e216c2043c0cd001a2f040c5849503be0b340978197039257b4002808702b5065e0ef835708d2198c16c8c188317055c280815e82f71084160831880cb07e4003804f00c9054e01a804504d2209a032c1fd02f6072c08d810914ba05940ef404f94da00f4027805583be057c00b932b02f604bc0848054809f00f453681df0962125c00b83a105ea10843ca8aa3000606240cb818b02b604bc032804e8037080c00d40558842062c0a980548407010427a4201892e36540bd81fd825e4cfc0c14055a3c64e3a00dc155003601540fe40679f2a019c7e041fd854a06542388a9680ab00f4968801b02ae033400b805502bd079659f8332805f065cbfd93432a71006e00d81550962515c17280cd030600d4017817b2232586c3cf402f806a4ccc0c5812e8037006c76c8a6d1d82048c9cf81cb0236371c087826f167654440f28b4a803729b4258812305ae07f40bd8623003600bc0ef879f031203341018201037204349ee4203a666044a0fec1cb0236048c23880cd03fa057c2fb810916b10806167820083fb07f4089420188e2151a0fed33f026507ee1bf862f28e5015613582c500a9007e49191db0776007a0fcc047001b003401541f584d2026a006c007001a0552014d185002d003600691850051021e2db8086800300043334195800206520e3c001038d07ce000961483df0004b8541e9800252120f1c00120890786000904083bf00047ed41db80023a520ebc0011d25074e0008f68839b00046d941c5800239020e1c0011d2d06f60008d9a837700046cb41b9800238620dbc0011f4506d600090288367000481d41af80023d9a0d3c0011f95067e0008e8c833700047474193800240fa0c7c0011ec506360008e1483070004700417d8002358a0b3c0011acd057e0008ffe82b700047fd415780023ff20aac0011da5051e0008d64828b00046b4413b8002400209cc001207904de0008f4082670004793413180023daa097c0011e2904a60008f28824b0004795412180023c0a08cc0011e49045e0008dd4822b000479041138002385a088c0012071041e0008f648207000482140fd800240aa07dc001204903c60008f9c81df000481340ed80023a1a074c001205903960008e1281c7000470d40d580023772069c0011bdd03360008f8e819700047d040c980023dea059c0011f4d02be0008de28137000479b409980023e7a045c0011cb902260008fa4810b0004731407f80023a42039c5d70a6205e4a8981a92519019e5b58e0680b7012cacb405585ea00ec0de831d0016026443d40538002398c02c81831b65013e25985310925011e0008ff88087)))) (q (q (ReplayFast.packedGroup 6 0x6da00dc0470276001c00b815f230e59dc3c0812f120a242c04a852702c2237ca698551000616b4a6f815a803300648588007008e077c272801705ba0b1c00d4019807200d402c846b000e12648c381df0d120b7c1ff832f050a028c96880a92e964c2437c95f9004a006432c913b09f6177488d8b5503d60f7201ac035014a022a01ac035014a067a01ac059006a02940e64035806a077c0528085058209a408684df06ae021c41d883910c620548e7821c8073033404b81df019e207c41b804700a6043426f85ca805f59dc3c084210052242c130889d042245c2014d677084258ba013c1df030e108453a91c314b90086ac781b4803b5654001400daf22422c2a5400982760034004802a8037137c5584009804200240c1801b003a00f40138055008d009e00480170b8a077c3e2885301d6214200ec01b02be0424004801705ea00840c1800d015a001c0b18027008e00a40ab8b1b000600bc00e402982c600dc00b8029000625344148d572b9e2dfc04f402983a2033416195ed013e056c349881a804f150c26f84e5157e009c533401b82ce05f40048017015a090c0038029008e006c01480470012005c0be81670486001c0108183015a01a402740298012005c03d81de804f58a4187837b2cc100860048028803b57b40ad40098012060c00e93ef004d007e08d8a60801301ac004801f0042573c0af401f8042055c00e83110dfe009c258815f028a4a848ed80450762000c124801f025d0086a9985f3004e007433c8163121a0b4c0ef40098042016c00e802702ae033401c800902be125434482d90da61adc2f981df02d20b3404f8823103e218c41b81ac8013060c0ab8027003a12c4028800300ba119c00e80270212077ca0a881f106e206c833814506220a9c0f881f7000a0024026933b02b50146a0a881b20ce2af4410917b103e20dc458882310c60b4401c816702fa014483581df03de0d5c08480d701b600449b9821d0c025a4202dc05b00430074013800d019a011c0b5809709ca042426f802080b7016c03095ed002a00342f1802702b6037c002406180c2007401b806d00ca000a030c05b00c218dc234801d05b2077c1668aae80cb007419988b31aae0192036c01d01e20264115833280cb52a40ef4061804e03c403083330a6e22dc24e917b0166077c2e8835080c3009c07881e50241016e00e802702be116c0664045a5d20cca021d07b0229007600e8027021e01ac006811b0086150c58b4043803a009c003806b015a011c1008064804f0034015402183be061c1ab8b3311ee2e5200ec01d0306001c110800d004e047200ec01d03060034003802b019a515c2e2815f01a2077a00ec0ad00ca011a006c1cb015a008404b800d003a150c02284b12542010c01891591052355c046404380a601140e580ad0042025c006801d0962426c17580432a2e4562021d09b06060c4415382e30306051414795cf004e03da010c04300b6001c0208045015a008202dc05b0086020c00b405b8086014e02c81828087011402190b1000d010e02281cb015a003424c8258803b00740e580ad03f2025c0c18045001a4a84258805280431a2416e930c803b01840e580ad03f2025c006804500b6011c0a3805905c60a3c10a801d000a00842db804300ba01b49234043828a02b425c818b08d201e4021406180b6056a022c0ad0396011404b81f900b601cc0ad815f002e1484030890501e501ce03b80450306057c03f80cd00e6077a03fc07f03bd01de05681cb008a025c0fc805b096201640ad815f0cf201dc066929501c20534097944b03d2146a03bc1df015a072c04b81f90f0219e402d815b012616b429084df02e600ec1ab847d002608c2022c045062201640af800702ce05f403b8182808b005c055818303be072c0568007006201140af817d02ce016c0ad800d09620b4c399915f0b2a04bc411881b103e169c833881323fe360c16a8005033a10f4192810d02de011c0378179085e2e02055c15f000e016c0ad80ab008e03040ef40ab839602b4006800700b6056c0af81df05a624440f8812f01560012051c68905be0cbc94f408396d6033202dc08300b6028c0c18045015a072c04b81f901f254f409740f983060d3c41c8815241a060a07ad6770f025c4a051c0a3015a072c02d809703f2020c0c1815f24e220a487e80f3acee077a051c0830306005c0ef805b00e6057c066807f859e00d433c80ad0396025c0fc85430962024c27284df02e604340338527025e05dc16b8b8280e702b40e5809703f212c404980e1025e057c293867909be00cc03f405b800e020c02d818324e200c44148d5700e60236a19804680e7060c01881df1dee01cc097405b854e072c0568007001a020c02d81450306005c04680a3008e00c431b817d02ce08340b881e681470b8c30586d326ae12542eb92f30f161e4434286b706e213dc235408d839602b40038083001a057c0c1863702fa059c10681df05a603e2041c0ad03960234041803d00b2428c07080a3029e0b8494a828f08fe11a402e86330381020e05681cb011a025c0fc803d0962024c02c945703be057c33c80830d7e5f1c001812f00a205841d94083839602b4046803d00b2077c04b81f928ae057c3c080cd059e19e40a292150246055c2fb8699120a22c41998003270e56fc16b84b300ba) (q (ReplayFast.packedGroup 6 0x60c0188023104652c40ef40238026005c013802310fe06440ef40278026005c0008183006200140ef94b11046246443f85a70026005c163813b004600940ad80010306016c01c812f02ba0134391854902be1e849b28679004e486c849831d0d921c3c25480be807300940ad85d902de013409d802502b6004c00b805b0e4605e40af856b0eea009a011c13b0026005c0008183007248f441185a71036016c1759421000600c404894d328d2147c3ba803d0046011c49081de804700940ad8013002e016c2ea856b0ace0534242800f00565b1c2a48179004647ca01ec013002e00040c18039247a208c2d3800523fe077a01cc02502b600f402d40258026005c000818300b600940af923d1046206c48c88b12b1e000c25a8063027619e402e96bf00710176256857308ca117c30d980b0d8e1e8c0cc40398026005c012815f009a15cc165910d0072004c00b805b03de5a9c007802a8073490c0974025807204bc0268013002e009401581df058e00040c1803102de027c411887f02f2017201cc52d002600e400b8001030600c40ef8ef71036207c8318837018a49341d891db019a04340fb405d8026005c0ef82c7004a00ac00081832fe601840028295019900e60ae81de804b004c00b8069001d004e02d813b002601c491d80028043016c0288723008d004e01c812f0276016c010815f0cf2077c0ae802510360174831805b2d965b7400980032d7e4d32010c02100b500e609d80010306016c01c815f00da097c015406d8002060c09d803902be016cbe78003096a2714028972d028215d4023406982d2077a01cc09700b60124015803900bb5c640ad403980b65f2c00e400f801e006e16381de801f00040c1803100b6496c411881f10fe204c00d805d00d203340ef800f007101a618e8067a542057a02ec01b02be00040c1925b104621fc13480cd00ba4a8418f405d8842077a00dc0010306496c40f88130062016c082805d2842000c025806f00ce0c5400d406780b65084001882122f6206c04881d503ba062405e813b096e534c2bb815a80bb0baca8c82eb003700040c1827304d2098c138925b104621fcaf389190b4e207c09f831f0836017496a801a80bb059c0be815b0276009c9b296950e1e179c0e785ff01860d9a00dc10524b6207c41b881b20c600c402d960b2a0a04bc0c480c5267a04b448b848d04361c5c23d83592256202c05c400f85d6508483880028013002476e400180120004007800700ba053400d806903be0b1c01b809f104621fc007805b010201640bf805700da057c09f82eb04ee056c163806680db01740a6801b00d2077c163805b0e4617ac2dc815a80d3016c040819680cf16e42f5405d801e0174003406185ba29ba02ec01b03be0b1c02d808100b207bc015813b084200dc04f88230b4e21fc03080cd007e013402e835300cb0b1c1d2832305d6098484d91b32b3a057a030c00903be0d5c000805d83be006c02d808100b200ac21082c703de00dc04f8823113e0fbc3ba882122f615ac2d587c4807b0134391815e8037016c0408016801f017401e805b0102016402b802b002e033409d804d271a04bc0ef80c525a618e40ad84ad0ee2006c42280a7001e20dcaaf80ff06110176004965b0001016e004815480ab0494038811480a3150c026404f8306056c420812e804f0b2c013404d80120002017c02f17ad011698486f3018d00e6134817a806b4cb424c82df0d12535c017c6f326121aea013c09d20be51a2012cf7502bd006e2df82b4800305540008046803314b407240018032497400c8007000200940b5810909be006a012c0010102035426f810d02e2006e040811b030e1394599400d89c6074a000c01b001a5f2cb8c8001010200940e6819b2fae03b2012c1df010200940dc80c103190096040922d0062077c01282d3170a023c065400d8002006cb8c81df010207cc00681d703b607340e2819b09be04340198679012a12b4033401b84be00040c297192476020405d86d50da6446c2ee846f174500360f981df01020c14916923b004e006c0dc818d001a02ba013c1e302720224006c5ad0019006e77e8091003606cc08c80fb0cf200d200dc09103e616b40138f3b253a19e40c4801b0251009e0da800d01e1006e0188091017a02dc2458023057a0adc1d882bf013e206c831801b00264aa2010d22d01760b644e2975f048e1b4c01181a503b100660238019002e009c0ef80210b8a057c02280388053077c0178028808b44cc112402183a606bc01089051216137c0b99063116222fc46f80f50a2e08942398527031e16ac77c84d518124e048a987a101aa13b490d82eb22a250c41c1402f82da057c09d82c9005d00a60ef815f0306083c066813b04d200a2013c0170056009c96981df084205b40c384df0212139459980b11739009e01581df02da0424013811b08421714026810903be10840b685c503ba215440990b1008a060a026c2df18a2077c25a95f70e5a013429e85df166a2d445a19085027a11143c68b4d07a22d92026c2df030209b42844045819a000c134804b043d00e60af9677027500860e99677035d006e4588efd10b619e401081b28033006402381df003604ec00b81df02ea01640738039037219e43c08b608073457c41185a72cee057a01ac04b0765009601b8097011e) (ReplayFast.packedGroup 5 0xcf2018c05b00320004007813902be02040c18111247648b407d8d130195003601a800c8033016c0af8025004200c404880810306000c00c8679027500c6014812e805b016c0408183004a00c40164035a6a20096012805a805f016c0148054805b098414d828900ea444c8de402b8f6e1db415c4029809a016c5948000804f016c09a80710379008691d805a803f1c8c02d401b8dfa1bac273400f80b6537c026801f223e006c25b805f24da003a00fc5490099006e010801f1982006a010c1b10bb25ad425b801f0036537caf886ef29d5007e0d884b7009a45dc011401b836217649f9804c8027038c00580110261003e3d881bf001d00460088058801342c400582df00125294026400983be0114004925d05be1a249698013093204dc77c80d50136056400d803506ae0b040c0802f054a2db431e81c7182d006e0fa813680270374026400f882a02f2004c00f00110046040805a801f0144005809703f1002e0e58001809a002c066800f000e0b6c015800f000e002c06681df00b6125c85180170842010400084d9028e2d4c31197fd029a157c2ac812f009e060c08280332b4a12dc499883723621a341028855258a07542478189221d003e007802b012e04ec00580cd00360042007c00f030600ac0b1925b103e204c082800109b25f52008c05b002e0124957815e801f00ac02d8081002e002c066800f0d1e019c0ef84210749003e015805b0102005c00580cd0276000426c815f2432208c40f85a710fe20dc0ef803702c6016c0408017007e015c210820500ca09d4016400b80b6002c00b80810306077c00084d90056003c00382cd0459003e02d8021001700ac00084d90212077c005818306ae059406d883b106e21fc42a805b084207540c48a7905d61c2a005c35702ca00ec1608269020a00e406d821d1072002c40a806e800300ac000800f0306001c0098033020a077c0138017003e00a4066826906ae00e410e800b002201bc8df83088073041443088631072205c0854029801e001c0ef8001030604140ad80170842047c097804105b642c43118029008d007e00b82c90582057c85880cc8027003c0038027002e007c009805b096e14f40ef801705921cb40af402780b6003c012d25d000d007e01580010306041400f805b001e001c010801300b6003c00388a30a7a12dc0508493056247ba011c00f000d008692e8016802700ac0978311001e001c000818303be1084010815f00520b2402384970a62041400980cd02360b6c5a28b3d266e1b72009c42104d20c8c4af887a801f016c0098017004a056c011802b001e05340a888a3025d008e00980170002))) (q (ReplayFast.packedGroup 4 0x7e00f818e8027004c0e180310206070c0b7803e8043011c01085db006a010c0868a6a80431e4424a840b0ff2008400f802a80431e4424a80210912187403e85670e4e5bf2023c01f000b050c002404580d611c2021c06b0235010605a8000807f174c00b403d803207ea01dc4e9002d00d601a80008073005400c8464802300440c1800f02be005c0ad8487000d00de007815a801b003402e4035801a014a018c00d0edd00be1ad805a805b532402d4029ad4e016a013d18700b50096498805a802f003400b4021896e016a00cc4b500b50056031805a801b016c00c804d0e46016c00c80150da602ec00c8015009a009c006848901a5003602d801902b6013424a8021092612d400640218d12006200ac05b2476016c0ad80210a5a009400c804d0102060c014808901e21f7c00a80b28053016c0ad80210a5a00640268081030600a40f080ef0fbe0054081402980b6056c040818304de00a431080fc8053016c040846f02b600640268183021a215c4e28015257a54ec074402180b6009401480810306049409981210042010a012c05b255e0062006c02f001a016a00cc05b00620064000800f027201340dd802902320c44153802502be02040c18305247648b407d80cb0096077c4768823103e169c40991ff032610f42ed86d7005a) (q (ReplayFast.packedGroup 3 0x6240128002801300d400b80cd25c2001a002c001006a003c00280032b2a056a002c0050016003c004802f004653a4012400b801e00d4004800702ae01140118031005a4ad400d803c800b002c0028037003d001600985730002176c00240138056004c010801d0cbe194cb1091410072049c01a401d8012008c01a9141005a0072009c0c90ae6004a018c13b006a00ec0014013801200ac24a8013006200fc374860f00fa56143a58c98807f125401f80432fd601f2021c6f90a6a333201fcc4d092a200c3ff875506d20dac0a587b72dfa159a018d60d2bf201f438d875506d60e9c96140138026077a015c791008d) (ReplayFast.packedGroup 2 0x4d00020024bd7800f000a057c0ad8035002e001c0118011247a13640018823103e246441b800b221a53a4014804117820362005c019002a057c09d86790019002601a800f0012009c019815b019a077c097810d02b20d5c06280d71066418c458934d2b1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37671 : (runProg 6 (evenMask 217) (s37671,get4 s37671 0) p37671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h94 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s37671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3315,(R (R (R (R Z7746 u34 34) u98 98) u104 104) u119 119),(R u1 Z3 1)⟩,⟨(R Z852 u21 21),Z4524,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1571 27),(R Z5375 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u34 34),(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨Z183,Z3551,Z183,Z183⟩,⟨Z1016,(R (R Z4765 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1890 101),(R Z5747 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2714 37),(R (R Z6998 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z566 10),Z3800,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u85 Z1175 85),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2221 u108 108),(R (R Z6129 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4060,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u91 Z1391 91),Z5091,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2395,(R (R Z6557 u34 34) u98 98),Z2395,Z2395⟩,⟨Z3178,(R Z7510 u119 119),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R (R (R Z7768 u34 34) u98 98) u119 119),(R u65 Z25 65)⟩,⟨Z906,Z4596,Z906,Z906⟩,⟨Z1620,(R Z5439 u56 56),Z1620,Z1620⟩,⟨Z2604,Z6875,Z2604,Z2604⟩⟩,⟨⟨Z293,Z3604,Z293,Z293⟩,⟨Z1036,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1960 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2781,Z7026,Z2781,Z2781⟩⟩,⟨⟨(R Z616 u108 108),Z3835,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4897 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),(R (R Z6311 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R Z7362 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,Z4264,Z747,Z747⟩,⟨(R u91 Z1424 91),(R Z5149 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,(R Z6627 u104 104),Z2430,Z2430⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,(R (R Z7813 u104 104) u119 119),(R u65 Z67 65)⟩,⟨Z931,(R Z4680 u56 56),Z931,Z931⟩,⟨(R Z1654 u94 94),Z5492,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6924 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z406,Z3665,Z406,Z406⟩,⟨Z1106,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1106,Z1106⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5869 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2819,(R (R Z7085 u34 34) u98 98),Z2819,Z2819⟩⟩,⟨⟨Z660,Z3881,Z660,Z660⟩,⟨Z1254,Z4957,Z1254,Z1254⟩,⟨(R u101 Z2322 101),(R (R Z6454 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3066 44),(R Z7426 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z771,Z4312,Z771,Z771⟩,⟨Z1501,Z5201,Z1501,Z1501⟩,⟨(R u44 Z2446 44),Z6732,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3270,(R (R Z7648 u34 34) u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z4736 u8 8) u72 72),Z989,Z989⟩,⟨Z1814,(R Z5621 u56 56),Z1814,Z1814⟩,⟨Z2688,(R (R Z6972 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u10 Z485 10),Z3747,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1133,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1133,Z1133⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6042,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R Z2911 u104 104),Z7139,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z681,(R (R Z4008 u8 8) u72 72),Z681,Z681⟩,⟨(R Z1357 u74 74),Z5023,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2369,(R (R Z6536 u34 34) u98 98),Z2369,Z2369⟩,⟨(R u57 Z3117 57),(R Z7462 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z806,Z4436,Z806,Z806⟩,⟨Z1517,Z5345,Z1517,Z1517⟩,⟨(R Z2485 u104 104),(R (R Z6796 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3298,(R (R (R Z7693 u34 34) u94 94) u98 98),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R (R Z7756 u34 34) u98 98),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4540 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z5400,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2578,(R (R Z6845 u34 34) u98 98),Z2578,Z2578⟩⟩,⟨⟨(R Z190 u72 72),Z3570,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1022,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1895 101),(R Z5758 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7003,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3813,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1182,(R (R Z4882 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z2229 44),(R Z6162 u119 119),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2948 57),Z7338,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R Z4108 u56 56),Z724,Z724⟩,⟨(R u27 Z1395 27),Z5097,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,(R (R (R Z6562 u34 34) u98 98) u119 119),Z2404,Z2404⟩,⟨Z3187,(R Z7519 u94 94),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,(R Z7773 u104 104),(R u65 Z32 65)⟩,⟨Z910,Z4616,Z910,Z910⟩,⟨Z1624,Z5457,Z1624,Z1624⟩,⟨Z2623,(R Z6890 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3616,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1041,(R (R Z4800 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1970 37),(R Z5803 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2792,Z7031,Z2792,Z2792⟩⟩,⟨⟨Z628,Z3859,Z628,Z628⟩,⟨Z1234,(R (R Z4901 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z2287 37),(R Z6342 u119 119),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),(R Z7374 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,Z4271,Z754,Z754⟩,⟨(R u91 Z1428 91),(R Z5168 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6715,Z2434,Z2434⟩,⟨Z3234,Z7552,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3447,(R (R Z7817 u104 104) u119 119),(R u1 Z91 1)⟩,⟨Z935,(R Z4696 u56 56),Z935,Z935⟩,⟨(R Z1658 u94 94),(R Z5503 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2676,Z6929,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z443 65),Z3689,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1110,(R (R Z4831 u8 8) u72 72),Z1110,Z1110⟩,⟨Z2086,Z5966,Z2086,Z2086⟩,⟨(R Z2828 u56 56),(R (R Z7108 u34 34) u98 98),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z3886,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4981 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,Z6470,Z2345,Z2345⟩,⟨Z3089,(R Z7438 u94 94),Z3089,Z3089⟩⟩,⟨⟨Z775,Z4348,Z775,Z775⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨Z2450,Z6742,Z2450,Z2450⟩,⟨Z3277,(R Z7658 u119 119),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z139,Z3509,Z139,Z139⟩,⟨Z1001,(R (R Z4744 u8 8) u72 72),Z1001,Z1001⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5656,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2693,Z6978,Z2693,Z2693⟩⟩,⟨⟨Z534,Z3754,Z534,Z534⟩,⟨(R Z1147 u94 94),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6061 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2931 121),(R Z7151 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z685,(R (R Z4020 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1378 91),(R Z5069 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2377,Z2377⟩,⟨(R u121 Z3137 121),(R (R Z7466 u104 104) u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z813,Z4460,Z813,Z813⟩,⟨Z1521,Z5352,Z1521,Z1521⟩,⟨(R u57 Z2503 57),Z6803,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3303,(R (R Z7703 u94 94) u119 119),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R (R Z7760 u34 34) u98 98),(R u1 Z15 1)⟩,⟨Z887,(R Z4556 u36 36),Z887,Z887⟩,⟨(R u91 Z1592 91),Z5416,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2588 u98 98),(R Z6854 u119 119),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3577,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1028,(R (R Z4786 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1901 101),(R Z5763 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,(R Z7012 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u44 Z584 44),Z3818,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1201,(R (R Z4886 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u44 Z2236 44),(R (R Z6254 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),(R Z7350 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z729,Z4148,Z729,Z729⟩,⟨(R u27 Z1399 27),Z5116,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,(R (R Z6567 u34 34) u98 98),Z2414,Z2414⟩,⟨Z3198,(R (R Z7525 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R Z7785 u119 119),(R u1 Z36 1)⟩,⟨Z918,Z4644,Z918,Z918⟩,⟨Z1640,(R Z5467 u36 36),Z1640,Z1640⟩,⟨Z2644,Z6896,Z2644,Z2644⟩⟩,⟨⟨(R Z323 u8 8),Z3642,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1077 85),(R (R Z4804 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1974 37),Z5820,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2799,(R Z7036 u119 119),Z2799,Z2799⟩⟩,⟨⟨Z642,Z3866,Z642,Z642⟩,⟨Z1242,Z4908,Z1242,Z1242⟩,⟨(R u101 Z2304 101),(R (R Z6363 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7390 u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨Z2438,(R (R Z6721 u34 34) u98 98),Z2438,Z2438⟩,⟨(R Z3259 u119 119),(R Z7564 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3469,(R Z7846 u119 119),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),(R Z4712 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5594 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2680,Z6940,Z2680,Z2680⟩⟩,⟨⟨(R u10 Z472 10),Z3694,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1114,(R (R Z4840 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u121 Z2102 121),(R (R Z5989 u34 34) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2896,(R (R Z7128 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨Z673,(R (R Z3977 u8 8) u72 72),Z673,Z673⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5005,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R (R (R Z6495 u34 34) u94 94) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3100,(R (R Z7447 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z784,Z4360,Z784,Z784⟩,⟨Z1509,Z5282,Z1509,Z1509⟩,⟨(R u44 Z2454 44),Z6767,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3288 u56 56),Z7673,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3539,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1006,(R (R Z4755 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5691,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2697,(R Z6986 u94 94),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z548 91),Z3775,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1156,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1156,Z1156⟩,⟨(R u44 Z2175 44),Z6066,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2935 121),(R Z7165 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4028 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1382 91),Z5077,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R (R Z6548 u34 34) u98 98),Z2381,Z2381⟩,⟨(R u121 Z3144 121),Z7480,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z822,Z4480,Z822,Z822⟩,⟨(R u27 Z1554 27),Z5361,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,Z6823,Z2537,Z2537⟩,⟨Z3307,(R (R Z7737 u34 34) u98 98),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R (R Z7764 u34 34) u98 98) u119 119),(R u65 Z19 65)⟩,⟨Z899,(R (R Z4576 u36 36) u56 56),Z899,Z899⟩,⟨Z1606,(R Z5433 u36 36),Z1606,Z1606⟩,⟨(R Z2593 u98 98),(R Z6860 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3596,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1032,(R (R Z4790 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1941 101),(R Z5771 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7022,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z612 u74 74),Z3824,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1222 u8 8),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2246 44),Z6291,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2973 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z734,Z4220,Z734,Z734⟩,⟨(R u27 Z1403 27),Z5126,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z6618 u104 104),Z2418,Z2418⟩,⟨(R Z3207 u94 94),(R (R (R Z7529 u34 34) u98 98) u119 119),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R Z7808 u104 104),(R u1 Z41 1)⟩,⟨Z925,(R Z4660 u56 56),Z925,Z925⟩,⟨Z1650,Z5479,Z1650,Z1650⟩,⟨Z2649,Z6900,Z2649,Z2649⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3649,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4811 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z2009 u104 104) u119 119),(R Z5849 u56 56),(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,⟨Z2803,(R (R Z7072 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z648,Z3875,Z648,Z648⟩,⟨(R Z1250 u72 72),(R Z4942 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2313 101),Z6381,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7406,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z764,Z4304,Z764,Z764⟩,⟨(R Z1473 u21 21),Z5190,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2442 44),Z6727,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3264,(R (R Z7643 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z4728,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1786 u36 36),(R Z5608 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,(R Z6948 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u10 Z481 10),Z3742,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1125 85),(R (R Z4847 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2117,Z6006,Z2117,Z2117⟩,⟨(R (R Z2906 u104 104) u119 119),(R (R Z7133 u34 34) u98 98),(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z3991 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1329,(R Z5015 u36 36),Z1329,Z1329⟩,⟨Z2362,(R (R Z6526 u94 94) u119 119),Z2362,Z2362⟩,⟨(R u57 Z3106 57),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4416,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,Z5315,Z1513,Z1513⟩,⟨Z2471,(R Z6777 u119 119),Z2471,Z2471⟩,⟨Z3292,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z175,Z3545,Z175,Z175⟩,⟨Z1012,(R (R Z4759 u8 8) u72 72),Z1012,Z1012⟩,⟨(R u37 Z1883 37),(R Z5734 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2703 37),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3786,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1168,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨Z2214,(R Z6093 u119 119),Z2214,Z2214⟩,⟨(R u121 Z2940 121),(R (R Z7297 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z701,(R (R (R Z4036 u8 8) u56 56) u72 72),Z701,Z701⟩,⟨(R u91 Z1387 91),Z5086,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R Z6553 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3172,Z7503,Z3172,Z3172⟩⟩,⟨⟨(R Z827 u72 72),Z4508,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1564 27),Z5370,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2559,(R Z6827 u119 119),Z2559,Z2559⟩,⟨Z3311,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3316,(R (R (R Z7747 u34 34) u98 98) u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z859 65),Z4528,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R Z5376 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2568,(R (R Z6842 u34 34) u98 98),Z2568,Z2568⟩⟩,⟨⟨Z187,Z3563,Z187,Z187⟩,⟨Z1018,(R (R Z4766 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1891 101),(R Z5748 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2722 u21 21),(R (R (R Z6999 u34 34) u98 98) u119 119),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u44 Z574 44),Z3803,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u85 Z1176 85),(R (R Z4874 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2222,(R (R Z6130 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z7312 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4080,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1392 91),Z5093,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2398,(R (R Z6558 u34 34) u98 98),Z2398,Z2398⟩,⟨Z3180,(R (R (R Z7512 u34 34) u94 94) u98 98),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,(R Z7770 u104 104),(R u65 Z26 65)⟩,⟨Z907,(R Z4607 u56 56),Z907,Z907⟩,⟨Z1621,Z5441,Z1621,Z1621⟩,⟨Z2606,(R Z6881 u119 119),Z2606,Z2606⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3613,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1037,(R (R Z4796 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1961 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,Z7027,Z2784,Z2784⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3841,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),(R (R Z6312 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),(R Z7371 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,Z4265,Z751,Z751⟩,⟨(R u91 Z1425 91),(R Z5150 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6654,Z2431,Z2431⟩,⟨Z3219,(R Z7543 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3443,(R Z7814 u104 104),Z88⟩,⟨Z932,Z4684,Z932,Z932⟩,⟨(R Z1655 u94 94),Z5493,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6926,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3666,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1107,(R (R Z4826 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5870 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2821,Z7089,Z2821,Z2821⟩⟩,⟨⟨(R Z665 u69 69),Z3882,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4959,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R (R Z6455 u34 34) u98 98),Z2329,Z2329⟩,⟨(R u44 Z3069 44),Z7428,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z772,Z4316,Z772,Z772⟩,⟨Z1502,Z5206,Z1502,Z1502⟩,⟨(R u44 Z2447 44),Z6734,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3271,(R (R Z7649 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R (R Z4740 u8 8) u72 72),Z995,Z995⟩,⟨Z1815,(R Z5634 u56 56),Z1815,Z1815⟩,⟨Z2690,(R Z6974 u104 104),Z2690,Z2690⟩⟩,⟨⟨(R u27 Z518 27),Z3749,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1134,(R (R Z4856 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R Z2164 u98 98) u108 108),Z6053,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2916 57),Z7140,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z682 10),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z5038 u56 56),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2371,(R (R (R Z6537 u34 34) u98 98) u104 104),Z2371,Z2371⟩,⟨(R u57 Z3118 57),(R Z7463 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z807,Z4444,Z807,Z807⟩,⟨Z1518,Z5349,Z1518,Z1518⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6798 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3299,(R (R (R Z7694 u34 34) u94 94) u98 98),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R (R (R Z7757 u34 34) u98 98) u119 119),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4544,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),Z5401,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2580,(R (R (R Z6846 u34 34) u98 98) u119 119),Z2580,Z2580⟩⟩,⟨⟨Z191,Z3572,Z191,Z191⟩,⟨Z1025,(R (R Z4781 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1896 101),(R Z5759 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7008,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z579 10),Z3814,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u85 Z1186 85),(R (R Z4883 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2230 44),Z6234,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),Z7340,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,Z4112,Z726,Z726⟩,⟨(R u27 Z1396 27),(R Z5098 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,(R (R (R Z6564 u34 34) u98 98) u119 119),Z2406,Z2406⟩,⟨Z3192,(R (R Z7520 u94 94) u119 119),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R (R Z7774 u104 104) u119 119),(R u65 Z33 65)⟩,⟨Z911,Z4620,Z911,Z911⟩,⟨Z1626,(R Z5460 u56 56),Z1626,Z1626⟩,⟨Z2630,(R (R Z6891 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R Z298 u69 69),Z3617,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1070 85),(R (R Z4801 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1971 37),Z5817,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2794,(R Z7032 u119 119),Z2794,Z2794⟩⟩,⟨⟨Z634,Z3860,Z634,Z634⟩,⟨Z1236,(R (R Z4902 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u37 Z2290 37),(R Z6358 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),(R (R Z7375 u104 104) u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4272,Z755,Z755⟩,⟨(R u91 Z1429 91),(R Z5174 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z6717,Z2435,Z2435⟩,⟨Z3240,(R Z7555 u119 119),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3449,(R Z7835 u119 119),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),Z4700,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5505 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,Z6931,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z450 65),Z3690,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1111,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1111,Z1111⟩,⟨(R u121 Z2093 121),Z5970,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2829 u56 56),Z7113,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3890,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4985,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R Z6486 u119 119),Z2348,Z2348⟩,⟨Z3091,(R Z7441 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z777,Z4352,Z777,Z777⟩,⟨Z1506,(R Z5218 u56 56),Z1506,Z1506⟩,⟨Z2451,Z6743,Z2451,Z2451⟩,⟨Z3280,(R Z7661 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z141,Z3510,Z141,Z141⟩,⟨Z1002,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1002,Z1002⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5659 u56 56),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2694,Z6979,Z2694,Z2694⟩⟩,⟨⟨(R u91 Z541 91),Z3756,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1148,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6062 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z7158,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z686,(R (R Z4021 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1379 91),Z5073,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R (R Z6545 u34 34) u98 98),Z2378,Z2378⟩,⟨(R u121 Z3138 121),(R Z7467 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z815,Z4464,Z815,Z815⟩,⟨Z1523,Z5354,Z1523,Z1523⟩,⟨(R u121 Z2516 121),(R Z6804 u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R (R (R Z7761 u34 34) u98 98) u119 119),(R u1 Z16 1)⟩,⟨Z894,(R Z4564 u36 36),Z894,Z894⟩,⟨(R u91 Z1596 91),Z5417,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2590 u98 98),(R Z6857 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1029,(R (R Z4787 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5764 u36 36) u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2762,(R Z7013 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u44 Z585 44),Z3820,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1202,(R (R Z4887 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u44 Z2239 44),(R (R Z6256 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2953 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z731,(R Z4176 u56 56),Z731,Z731⟩,⟨(R u27 Z1400 27),(R Z5117 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,(R (R Z6568 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3201,(R (R Z7526 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3412,(R Z7803 u104 104),(R u10 (R u1 Z37 1) 10)⟩,⟨Z920,Z4652,Z920,Z920⟩,⟨Z1641,(R (R Z5469 u36 36) u56 56),Z1641,Z1641⟩,⟨(R Z2645 u119 119),Z6897,(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨(R Z324 u8 8),Z3644,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1083 85),(R (R Z4806 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1995 101),(R Z5843 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2800,(R (R Z7058 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨Z643,Z3868,Z643,Z643⟩,⟨Z1245,Z4912,Z1245,Z1245⟩,⟨(R u101 Z2307 101),(R (R Z6364 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7401 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z760,(R Z4300 u56 56),Z760,Z760⟩,⟨(R Z1469 u21 21),(R Z5183 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2439,(R Z6723 u104 104),Z2439,Z2439⟩,⟨Z3260,(R Z7566 u119 119),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3470,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z971 91),(R Z4716 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5596,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2681,Z6941,Z2681,Z2681⟩⟩,⟨⟨(R u10 Z475 10),Z3696,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1115,(R (R Z4842 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R (R Z5990 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2898,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2898,Z2898⟩⟩,⟨⟨Z674,(R (R Z3979 u8 8) u72 72),Z674,Z674⟩,⟨Z1307,(R Z5012 u36 36),Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R (R Z6496 u34 34) u94 94) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3101 u108 108),(R (R Z7448 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z787,Z4364,Z787,Z787⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨Z2455,(R (R Z6769 u34 34) u98 98),Z2455,Z2455⟩,⟨(R Z3289 u56 56),Z7675,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3540,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1008,(R (R Z4756 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u37 Z1879 37),(R Z5708 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2698,(R Z6988 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z550 91),Z3776,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1157,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1157,Z1157⟩,⟨(R u44 Z2179 44),Z6081,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2936 121),Z7166,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4032 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1383 91),(R Z5078 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R (R Z6549 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7482,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4488,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5362,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z6824,Z2541,Z2541⟩,⟨Z3308,(R (R Z7738 u34 34) u98 98),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R (R Z7765 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z901,(R Z4580 u36 36),Z901,Z901⟩,⟨Z1614,Z5434,Z1614,Z1614⟩,⟨Z2594,(R Z6862 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3599,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1033,(R (R Z4792 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5773 u36 36),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7023,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3825,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1223 u56 56),(R (R Z4891 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6306 u94 94),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2974 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4244,Z739,Z739⟩,⟨(R u91 Z1421 91),Z5127,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2421,(R (R Z6624 u104 104) u119 119),Z2421,Z2421⟩,⟨(R Z3208 u94 94),(R (R Z7530 u34 34) u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3418,(R Z7809 u104 104),(R u10 (R u1 Z43 1) 10)⟩,⟨Z926,Z4664,Z926,Z926⟩,⟨Z1651,Z5481,Z1651,Z1651⟩,⟨Z2651,Z6917,Z2651,Z2651⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3651,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4812 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5850,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2804,(R Z7074 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z650,Z3876,Z650,Z650⟩,⟨(R Z1251 u72 72),Z4946,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2316 101),Z6390,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7407,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z765,Z4305,Z765,Z765⟩,⟨(R u85 Z1487 85),Z5191,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2443,Z6728,Z2443,Z2443⟩,⟨Z3265,(R (R (R Z7644 u34 34) u98 98) u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3483,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z4732,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1787 u36 36),(R Z5610 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2685,(R (R Z6949 u34 34) u98 98),Z2685,Z2685⟩⟩,⟨⟨(R u10 Z482 10),Z3743,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1127 85),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6018,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R (R Z2908 u104 104) u119 119),(R (R Z7134 u34 34) u98 98),(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z3992 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1348,(R (R Z5017 u36 36) u56 56),Z1348,Z1348⟩,⟨Z2365,(R (R Z6533 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u57 Z3110 57),(R (R Z7452 u34 34) u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4424,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1514,Z5316,Z1514,Z1514⟩,⟨Z2477,(R (R Z6783 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3293,(R (R (R (R Z7689 u34 34) u94 94) u98 98) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z176,Z3546,Z176,Z176⟩,⟨Z1013,(R (R Z4761 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u37 Z1885 37),Z5735,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),(R (R Z6995 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3789,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1169 u21 21),(R (R Z4868 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2217 u108 108),(R Z6095 u119 119),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),Z7298,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z706,(R (R Z4040 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1388 91),Z5088,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R (R Z6554 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3173,(R Z7504 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R Z828 u72 72),Z4512,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),Z5371,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2562 u34 34),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3312,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R (R Z7754 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4532,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2571,(R (R Z6843 u34 34) u98 98),Z2571,Z2571⟩⟩,⟨⟨(R Z188 u72 72),Z3564,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1019,(R (R Z4776 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1892 101),(R Z5754 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),(R (R Z7000 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z576 10),Z3810,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u85 Z1177 85),(R (R Z4876 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2224 44),(R (R Z6131 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2946,(R Z7318 u119 119),Z2946,Z2946⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4081 u36 36),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1393 91),Z5094,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R (R Z6559 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3181,(R Z7513 u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,(R Z7771 u104 104),(R u65 Z27 65)⟩,⟨Z908,(R Z4608 u56 56),Z908,Z908⟩,⟨Z1622,Z5443,Z1622,Z1622⟩,⟨Z2613,Z6885,Z2613,Z2613⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3614,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1038,(R (R Z4797 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1962 37),Z5790,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2790,Z7028,Z2790,Z2790⟩⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,⟨Z1231,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1231,Z1231⟩,⟨(R u37 Z2284 37),Z6316,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2979 121),(R Z7372 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,Z4267,Z752,Z752⟩,⟨(R u91 Z1426 91),(R Z5154 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6678,Z2432,Z2432⟩,⟨Z3225,(R (R Z7544 u104 104) u119 119),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3445,(R (R Z7815 u104 104) u119 119),(R u1 Z89 1)⟩,⟨Z933,Z4688,Z933,Z933⟩,⟨(R Z1656 u94 94),(R Z5495 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6927,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3668,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1108,(R (R Z4827 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5871 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2824,Z7090,Z2824,Z2824⟩⟩,⟨⟨(R Z666 u69 69),Z3883,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4962 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2333,(R (R Z6456 u34 34) u98 98),Z2333,Z2333⟩,⟨(R u44 Z3072 44),Z7429,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z773,Z4320,Z773,Z773⟩,⟨Z1503,Z5209,Z1503,Z1503⟩,⟨(R u44 Z2448 44),(R Z6737 u94 94),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3274,(R (R (R Z7650 u34 34) u98 98) u119 119),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,(R (R (R Z4741 u8 8) u36 36) u72 72),Z999,Z999⟩,⟨Z1817,Z5636,Z1817,Z1817⟩,⟨Z2691,Z6976,Z2691,Z2691⟩⟩,⟨⟨(R u27 Z522 27),Z3750,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1137,(R (R Z4857 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6054,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2929 57),(R Z7143 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z683 10),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1364 27),Z5040,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2374,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R Z7464 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z809,Z4448,Z809,Z809⟩,⟨Z1519,Z5350,Z1519,Z1519⟩,⟨(R (R Z2487 u104 104) u108 108),Z6800,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3301,(R (R (R (R Z7695 u34 34) u94 94) u98 98) u119 119),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R (R Z7758 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z883,Z4548,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z5404 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,(R (R Z6847 u34 34) u98 98),Z2582,Z2582⟩⟩,⟨⟨(R Z192 u72 72),Z3574,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1026,(R (R Z4783 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1898 101),(R Z5760 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7010 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3816,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u85 Z1188 85),(R (R Z4884 u8 8) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2233 44),Z6238,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z727,Z4116,Z727,Z727⟩,⟨(R u27 Z1397 27),Z5101,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2407,(R (R Z6565 u34 34) u98 98),Z2407,Z2407⟩,⟨Z3195,(R (R Z7522 u34 34) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R Z7775 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z4624,Z913,Z913⟩,⟨Z1629,Z5462,Z1629,Z1629⟩,⟨(R Z2641 u119 119),Z6892,(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨(R u85 Z1072 85),(R (R Z4802 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1972 37),Z5818,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2796,Z7033,Z2796,Z2796⟩⟩,⟨⟨Z639,Z3861,Z639,Z639⟩,⟨Z1238,(R (R Z4903 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u37 Z2291 37),(R (R Z6361 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,Z7383,Z2998,Z2998⟩⟩,⟨⟨Z757,(R Z4276 u36 36),Z757,Z757⟩,⟨(R u91 Z1430 91),Z5175,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2436 44),Z6719,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3247,Z7558,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,Z7836,(R u1 Z99 1)⟩,⟨(R u27 Z945 27),Z4704,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5587,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2678,(R Z6935 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R Z455 u74 74),Z3691,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1112,(R (R Z4836 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u121 Z2096 121),Z5974,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2830 u56 56),(R Z7116 u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z671,Z3891,Z671,Z671⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4995,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R (R (R Z6493 u34 34) u94 94) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3096,(R (R Z7444 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z778,(R Z4355 u56 56),Z778,Z778⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨(R u44 Z2452 44),Z6745,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3283,(R Z7663 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z149,Z3512,Z149,Z149⟩,⟨Z1004,(R (R Z4752 u8 8) u72 72),Z1004,Z1004⟩,⟨(R (R Z1867 u98 98) u104 104),Z5674,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2695,(R Z6980 u119 119),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z544 91),Z3757,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1154,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1154,Z1154⟩,⟨Z2170,(R (R Z6063 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7160,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,(R (R Z4023 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1380 91),Z5075,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R (R Z6546 u34 34) u98 98),Z2379,Z2379⟩,⟨(R u121 Z3142 121),Z7474,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z816,Z4468,Z816,Z816⟩,⟨Z1525,Z5356,Z1525,Z1525⟩,⟨(R u121 Z2525 121),(R (R Z6819 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3305,(R (R Z7735 u34 34) u98 98),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R (R Z7762 u34 34) u98 98),(R u1 Z17 1)⟩,⟨Z896,(R Z4568 u36 36),Z896,Z896⟩,⟨(R u91 Z1597 91),Z5431,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2591 u98 98),(R Z6858 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1030,(R (R Z4788 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1939 101),(R Z5765 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2771,(R (R Z7014 u104 104) u119 119),Z2771,Z2771⟩⟩,⟨⟨Z596,Z3822,Z596,Z596⟩,⟨Z1206,(R (R Z4888 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2242 44),Z6270,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2954 57),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z732,Z4204,Z732,Z732⟩,⟨(R u27 Z1401 27),Z5118,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2416,Z6590,Z2416,Z2416⟩,⟨Z3205,(R (R Z7527 u34 34) u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R Z7804 u104 104),(R u1 Z38 1)⟩,⟨Z922,Z4656,Z922,Z922⟩,⟨Z1642,(R Z5477 u56 56),Z1642,Z1642⟩,⟨(R Z2646 u119 119),Z6898,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z326,Z3645,Z326,Z326⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4807 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R Z5847 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2801,(R Z7060 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z645,Z3873,Z645,Z645⟩,⟨(R Z1248 u72 72),Z4914,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2310 101),Z6366,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7402,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z761,Z4301,Z761,Z761⟩,⟨Z1470,(R Z5187 u56 56),Z1470,Z1470⟩,⟨(R u44 Z2440 44),Z6725,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3262 u119 119),(R (R (R Z7633 u34 34) u94 94) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3471,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z973 91),(R Z4720 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5601,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2682,Z6943,Z2682,Z2682⟩⟩,⟨⟨(R u10 Z478 10),Z3701,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1122 85),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2109 121),(R (R Z5991 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2900,(R (R Z7131 u34 34) u98 98),Z2900,Z2900⟩⟩,⟨⟨Z675,(R (R Z3980 u8 8) u72 72),Z675,Z675⟩,⟨(R u10 Z1321 10),(R Z5013 u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2355 u38 38),(R Z6510 u94 94),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3102 u108 108),(R (R Z7449 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z798 u8 8),Z4368,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,(R Z5303 u56 56),Z1511,Z1511⟩,⟨Z2464,(R Z6771 u104 104),Z2464,Z2464⟩,⟨(R Z3290 u56 56),(R Z7676 u119 119),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3542,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1010,(R (R Z4757 u8 8) u72 72),Z1010,Z1010⟩,⟨(R u37 Z1880 37),(R Z5710 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2699,(R (R Z6990 u94 94) u119 119),Z2699,Z2699⟩⟩,⟨⟨(R u91 Z554 91),Z3780,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1158,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨Z2188,Z6085,Z2188,Z2188⟩,⟨(R u121 Z2938 121),(R Z7170 u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z691,(R (R (R Z4033 u8 8) u56 56) u72 72),Z691,Z691⟩,⟨(R u91 Z1384 91),(R Z5084 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2383,(R (R Z6550 u34 34) u98 98),Z2383,Z2383⟩,⟨Z3158,(R Z7501 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z825 u72 72),(R Z4500 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5363 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2548,Z6825,Z2548,Z2548⟩,⟨Z3309,(R (R (R Z7739 u34 34) u98 98) u119 119),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R (R (R Z7766 u34 34) u98 98) u119 119),(R u65 Z22 65)⟩,⟨Z904,(R Z4584 u36 36),Z904,Z904⟩,⟨Z1617,Z5436,Z1617,Z1617⟩,⟨Z2597,Z6869,Z2597,Z2597⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3602,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1034,(R (R Z4793 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1958,(R (R Z5775 u36 36) u56 56),Z1958,Z1958⟩,⟨(R Z2778 u38 38),Z7024,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3830,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6309 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2975 121),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,Z4248,Z742,Z742⟩,⟨(R u91 Z1422 91),Z5139,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2425,(R Z6625 u104 104),Z2425,Z2425⟩,⟨(R Z3209 u94 94),(R Z7531 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3420,(R (R Z7810 u104 104) u119 119),(R u65 Z62 65)⟩,⟨Z929,Z4668,Z929,Z929⟩,⟨Z1652,Z5487,Z1652,Z1652⟩,⟨Z2656,(R Z6921 u94 94),Z2656,Z2656⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3661,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5851,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2805,Z7083,Z2805,Z2805⟩⟩,⟨⟨Z654,Z3879,Z654,Z654⟩,⟨(R Z1252 u72 72),Z4955,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2317 101),(R Z6396 u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7409 u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,Z4307,Z768,Z768⟩,⟨(R u85 Z1493 85),Z5192,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2444,(R Z6729 u119 119),Z2444,Z2444⟩,⟨Z3267,(R (R Z7646 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),(R (R Z4733 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1788 u36 36),(R Z5612 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,(R Z6951 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u10 Z483 10),Z3745,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 Z1128 85),(R (R Z4852 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u10 Z2124 10),(R Z6022 u119 119),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R (R Z2909 u104 104) u119 119),(R (R (R Z7135 u34 34) u98 98) u119 119),(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨Z679,(R (R Z3996 u8 8) u72 72),Z679,Z679⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z5018 u36 36),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2367,(R (R Z6534 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R Z7453 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4428,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1515,Z5340,Z1515,Z1515⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6785 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3294,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z181,Z3548,Z181,Z181⟩,⟨Z1014,(R (R Z4762 u8 8) u72 72),Z1014,Z1014⟩,⟨(R (R u37 Z1888 37) u38 38),Z5736,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2708 37),(R (R Z6996 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z560,Z3795,Z560,Z560⟩,⟨(R Z1170 u21 21),(R (R Z4869 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2219 u108 108),Z6112,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),Z7301,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z712,(R (R Z4044 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1389 91),Z5089,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R (R Z6555 u34 34) u98 98),Z2392,Z2392⟩,⟨Z3174,Z7507,Z3174,Z3174⟩⟩,⟨⟨(R Z829 u72 72),(R Z4516 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),Z5372,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2564 u34 34),(R Z6833 u94 94),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3313,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R (R Z7755 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R u65 Z866 65),Z4536,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5390,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,(R (R Z6844 u34 34) u98 98),Z2574,Z2574⟩⟩,⟨⟨(R Z189 u72 72),Z3568,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1021,(R (R Z4777 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1894 101),(R (R Z5757 u36 36) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R Z7001 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 Z577 10),Z3811,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1180,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1180,Z1180⟩,⟨(R u44 Z2226 44),(R (R Z6132 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),(R (R Z7333 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4096,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1394,Z5095,Z1394,Z1394⟩,⟨Z2403,(R (R Z6560 u34 34) u98 98),Z2403,Z2403⟩,⟨Z3186,(R Z7516 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7772 u104 104),(R u65 Z31 65)⟩,⟨Z909,Z4612,Z909,Z909⟩,⟨Z1623,Z5452,Z1623,Z1623⟩,⟨Z2618,Z6889,Z2618,Z2618⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3615,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1040,(R (R Z4798 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1969 37),(R Z5798 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2791,(R Z7029 u119 119),Z2791,Z2791⟩⟩,⟨⟨Z621,Z3858,Z621,Z621⟩,⟨Z1232,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1232,Z1232⟩,⟨(R u37 Z2285 37),Z6326,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z7373 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4269,Z753,Z753⟩,⟨(R u91 Z1427 91),(R Z5161 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,Z6713,Z2433,Z2433⟩,⟨Z3233,(R Z7545 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3446,(R Z7816 u104 104),(R u1 Z90 1)⟩,⟨Z934,Z4692,Z934,Z934⟩,⟨Z1657,Z5497,Z1657,Z1657⟩,⟨(R (R Z2673 u36 36) u56 56),Z6928,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3670,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1109,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1109,Z1109⟩,⟨(R u57 Z2083 57),Z5954,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R Z2827 u56 56),(R Z7093 u119 119),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z668 u69 69),Z3884,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4963,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2339,(R Z6462 u104 104),Z2339,Z2339⟩,⟨Z3074,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z774,Z4328,Z774,Z774⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨Z2449,(R (R Z6738 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3276,(R (R Z7651 u34 34) u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,(R (R Z4742 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1854,(R Z5648 u56 56),Z1854,Z1854⟩,⟨Z2692,Z6977,Z2692,Z2692⟩⟩,⟨⟨(R u27 Z531 27),Z3752,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1140,(R (R Z4858 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6055,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7147 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4016 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1377 27),Z5058,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R (R (R Z6539 u34 34) u98 98) u104 104),Z2376,Z2376⟩,⟨(R u121 Z3136 121),(R Z7465 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z810,(R Z4456 u56 56),Z810,Z810⟩,⟨Z1520,Z5351,Z1520,Z1520⟩,⟨(R u57 Z2490 57),Z6801,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,(R (R (R Z7696 u34 34) u94 94) u98 98),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,(R (R Z7759 u34 34) u98 98),(R u1 Z13 1)⟩,⟨Z884,Z4552,Z884,Z884⟩,⟨(R u91 Z1591 91),Z5415,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6851,Z2585,Z2585⟩⟩,⟨⟨(R Z193 u72 72),Z3575,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1027,(R (R Z4784 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1899 101),(R Z5761 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,(R Z7011 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u44 Z583 44),Z3817,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1199 u119 119),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u44 Z2235 44),(R Z6250 u94 94),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),(R Z7347 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,Z4120,Z728,Z728⟩,⟨(R u27 Z1398 27),Z5115,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,(R (R Z6566 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3196,(R (R (R Z7523 u34 34) u98 98) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3388,Z7782,Z35⟩,⟨Z914,(R Z4636 u56 56),Z914,Z914⟩,⟨Z1631,(R Z5464 u36 36),Z1631,Z1631⟩,⟨(R Z2642 u119 119),Z6895,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R Z322 u8 8),Z3620,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1073 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1973 37),(R Z5819 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2797,(R Z7034 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z640,Z3862,Z640,Z640⟩,⟨Z1240,Z4906,Z1240,Z1240⟩,⟨(R u37 Z2296 37),(R (R Z6362 u34 34) u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7387,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z758,Z4280,Z758,Z758⟩,⟨Z1446,Z5176,Z1446,Z1446⟩,⟨Z2437,(R Z6720 u94 94),Z2437,Z2437⟩,⟨(R Z3258 u119 119),(R Z7559 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7840 u119 119),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),(R Z4711 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5591,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2679,(R (R Z6936 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨(R u10 Z471 10),Z3692,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1113,(R (R Z4838 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u121 Z2100 121),(R Z5986 u94 94),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2831 u56 56),(R (R (R Z7118 u34 34) u94 94) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z3976 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5002 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R (R (R Z6494 u34 34) u94 94) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3099 u108 108),(R (R (R Z7445 u34 34) u98 98) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z783,(R Z4356 u56 56),Z783,Z783⟩,⟨Z1508,Z5261,Z1508,Z1508⟩,⟨(R u44 Z2453 44),(R Z6746 u119 119),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3285 u56 56),(R Z7664 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3536,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1005,(R (R Z4753 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1869 u104 104) u108 108),Z5677,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2696,(R (R (R Z6982 u34 34) u94 94) u98 98),Z2696,Z2696⟩⟩,⟨⟨(R u91 Z546 91),Z3763,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1155,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1155,Z1155⟩,⟨(R u44 Z2172 44),(R (R Z6064 u34 34) u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2934 121),Z7164,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4024 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1381 91),Z5076,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R (R Z6547 u34 34) u98 98),Z2380,Z2380⟩,⟨(R u121 Z3143 121),Z7478,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z819,Z4472,Z819,Z819⟩,⟨Z1526,Z5360,Z1526,Z1526⟩,⟨(R u121 Z2529 121),(R Z6821 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R (R Z7736 u34 34) u98 98),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7763 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z898,(R Z4572 u36 36),Z898,Z898⟩,⟨(R u91 Z1598 91),Z5432,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2592 u98 98),(R Z6859 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z247,Z3593,Z247,Z247⟩,⟨Z1031,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1940 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7015 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z608,Z3823,Z608,Z608⟩,⟨Z1212,(R (R Z4889 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6282,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2956 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z733,Z4212,Z733,Z733⟩,⟨(R u27 Z1402 27),(R Z5123 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2417,(R Z6612 u104 104),Z2417,Z2417⟩,⟨(R Z3206 u94 94),(R (R Z7528 u34 34) u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3415,(R Z7807 u104 104),(R u10 (R u1 Z40 1) 10)⟩,⟨Z924,(R Z4659 u56 56),Z924,Z924⟩,⟨Z1649,Z5478,Z1649,Z1649⟩,⟨Z2647,(R Z6899 u119 119),Z2647,Z2647⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3647,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z5848 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2802,Z7070,Z2802,Z2802⟩⟩,⟨⟨Z647,Z3874,Z647,Z647⟩,⟨Z1249,Z4939,Z1249,Z1249⟩,⟨(R u101 Z2311 101),Z6378,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7403 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z763,Z4303,Z763,Z763⟩,⟨(R Z1472 u21 21),(R Z5189 u56 56),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u44 Z2441 44),Z6726,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3263 u119 119),(R Z7640 u94 94),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z4724,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,(R Z5604 u56 56),Z1765,Z1765⟩,⟨Z2683,Z6945,Z2683,Z2683⟩⟩,⟨⟨(R u10 Z480 10),Z3727,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1124 85),(R (R Z4846 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2112,(R (R Z5992 u34 34) u98 98),Z2112,Z2112⟩,⟨Z2903,(R (R Z7132 u34 34) u98 98),Z2903,Z2903⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z3988 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u10 Z1324 10),(R Z5014 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2358,(R Z6512 u94 94),Z2358,Z2358⟩,⟨(R Z3103 u108 108),(R (R Z7450 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z799 u8 8),Z4412,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,Z5314,Z1512,Z1512⟩,⟨Z2465,Z6774,Z2465,Z2465⟩,⟨Z3291,(R Z7680 u119 119),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3543,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1011,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1011,Z1011⟩,⟨(R u37 Z1881 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2700,(R (R Z6992 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3784,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1167,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1167,Z1167⟩,⟨Z2207,Z6087,Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7296 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z699,(R (R (R Z4035 u8 8) u56 56) u72 72),Z699,Z699⟩,⟨(R u91 Z1385 91),Z5085,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2386,(R (R Z6552 u34 34) u98 98),Z2386,Z2386⟩,⟨Z3166,(R (R Z7502 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z826,Z4504,Z826,Z826⟩,⟨(R u27 Z1560 27),Z5366,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z6826,Z2554,Z2554⟩,⟨Z3310,(R (R Z7740 u34 34) u98 98),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R (R Z7767 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z905,(R Z4588 u36 36),Z905,Z905⟩,⟨Z1618,Z5437,Z1618,Z1618⟩,⟨Z2600,(R Z6872 u119 119),Z2600,Z2600⟩⟩,⟨⟨(R Z272 u38 38),Z3603,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1035,(R (R Z4794 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1959 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7025 u119 119),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3833,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4895 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2276,(R (R Z6310 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,Z4256,Z744,Z744⟩,⟨(R u91 Z1423 91),(R Z5144 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R Z6626 u104 104),Z2429,Z2429⟩,⟨(R Z3210 u94 94),(R Z7540 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3425,(R Z7811 u104 104),(R u65 Z64 65)⟩,⟨Z930,Z4672,Z930,Z930⟩,⟨(R Z1653 u94 94),(R Z5490 u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2662,(R (R Z6922 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R Z352 u69 69),Z3663,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1095,(R (R Z4817 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5852,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2817,(R Z7084 u94 94),Z2817,Z2817⟩⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,⟨(R Z1253 u72 72),(R Z4956 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2320 101),(R (R Z6453 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R (R Z7424 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z770,Z4308,Z770,Z770⟩,⟨(R Z1496 u94 94),Z5199,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2445,Z6730,Z2445,Z2445⟩,⟨Z3268,(R (R Z7647 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,(R (R Z4734 u8 8) u72 72),Z985,Z985⟩,⟨Z1813,(R (R Z5613 u36 36) u56 56),Z1813,Z1813⟩,⟨Z2687,Z6954,Z2687,Z2687⟩⟩,⟨⟨(R u10 Z484 10),Z3746,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1131 85),(R (R Z4853 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6030,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R (R Z2910 u104 104) u119 119),(R (R Z7136 u34 34) u98 98),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨Z680,(R (R Z4000 u8 8) u72 72),Z680,Z680⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5019 u36 36),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2368,(R (R Z6535 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u57 Z3116 57),(R Z7459 u119 119),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z804,(R Z4431 u36 36),Z804,Z804⟩,⟨Z1516,Z5341,Z1516,Z1516⟩,⟨(R (R Z2483 u104 104) u108 108),Z6794,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3295,(R (R (R Z7692 u34 34) u94 94) u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z182,Z3550,Z182,Z182⟩,⟨Z1015,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1015,Z1015⟩,⟨(R u101 Z1889 101),Z5737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2712 37),(R (R Z6997 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z565,Z3799,Z565,Z565⟩,⟨(R Z1174 u21 21),(R (R Z4870 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2220 u108 108),Z6114,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),Z7304,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4048 u8 8) u72 72),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u91 Z1390 91),Z5090,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2394,(R (R Z6556 u34 34) u98 98),Z2394,Z2394⟩,⟨Z3175,Z7509,Z3175,Z3175⟩⟩,⟨⟨Z830,Z4520,Z830,Z830⟩,⟨(R u27 Z1570 27),(R Z5373 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u34 34),(R (R Z6839 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3314,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3314,Z3314⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37671 ok37671)
