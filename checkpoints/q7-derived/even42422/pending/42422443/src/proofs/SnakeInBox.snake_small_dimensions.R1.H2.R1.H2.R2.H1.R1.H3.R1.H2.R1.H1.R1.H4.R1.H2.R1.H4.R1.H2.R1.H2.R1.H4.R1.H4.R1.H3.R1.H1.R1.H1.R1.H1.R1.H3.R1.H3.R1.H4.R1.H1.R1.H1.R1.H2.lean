import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s36505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 8117504218126684389388) (lf 57349)) (node (lf 3825606697) (lf 126457260564582) (lf 8781650092559614853200) (lf 3825606697)) (node (lf 1794253) (lf 7084360464600666636328) (lf 1794253) (lf 1794253)) (node (lf 128108608659657) (lf 882783600276701198) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1188972292462395396) (lf 3293521) (lf 8560181040999756775438) (lf 1188972292462395396)) (node (lf 16174817457) (lf 6641530511643681980440) (lf 16174817457) (lf 16174817457)) (node (lf 14698569875) (lf 1135012670757371968) (lf 14698569875) (lf 14698569875)) (node (lf 13503516619794991923246) (lf 135802840416324) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 878300893584719896) (lf 122057602613296) (lf 1237015)) (node (lf 1548349) (lf 8412724187497681911832) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 9298185932829023305780) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549861) (lf 639585922467348488) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 131952670171176) (lf 8560280138883256778800) (lf 1302559)) (node (lf 869299194305118384) (lf 8486466129995403804700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 9298276032309361573990) (lf 6913040483) (lf 6913040483)) (node (lf 1139548160517701820) (lf 1044909888931430408) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597573) (lf 3244337) (lf 8781695091172493295628) (lf 1597573)) (node (lf 8560118009301034123400) (lf 1117009268907638868) (lf 8707908159957497610334) (lf 8560118009301034123400)) (node (lf 15906480325) (lf 1008916278968844328) (lf 15906480325) (lf 15906480325)) (node (lf 136904835670185) (lf 999883785980239898) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 147336437276682) (lf 3408231) (lf 8781650056275731136526) (lf 147336437276682)) (node (lf 516147) (lf 7895918115857467949080) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 131956697563236) (lf 1761367) (lf 1761367)) (node (lf 9372026984762097385646) (lf 1062963869255565392) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410057) (lf 1116976279800709144) (lf 129755526299716) (lf 3825410057)) (node (lf 103916399665325) (lf 8264852999531353325596) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811278492) (lf 9150620990736868098106) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8121131113) (lf 122054918258696) (lf 8121131113) (lf 8121131113))) (node (node (lf 14966841503) (lf 131953073414190) (lf 8117459212916736180292) (lf 14966841503)) (node (lf 117111478853765) (lf 8264898036627138740254) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 882803942382665736) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 84671790792716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 103363622961166) (lf 4630618117)) (node (lf 61026049777679) (lf 131956428505155) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 8486511172588747358248) (lf 7449731087) (lf 7449731087)) (node (lf 16846282987) (lf 14765416540) (lf 16846282987) (lf 16846282987))) (node (node (lf 14026924173) (lf 3211631) (lf 7231916395095520575514) (lf 14026924173)) (node (lf 2023591) (lf 954857689203769368) (lf 2023591) (lf 2023591)) (node (lf 5839167513) (lf 9150422825756193669166) (lf 5839167513) (lf 5839167513)) (node (lf 1085498367650955440) (lf 1071984266676387944) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6862900449933387776138) (lf 1008892087766876188) (lf 122060555403356) (lf 6862900449933387776138)) (node (lf 9298023808193998979228) (lf 810742501396086812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202833862871) (lf 1144037464077221984) (lf 140202833862871) (lf 140202833862871)) (node (lf 8255266875) (lf 8560136001704948105224) (lf 8255266875) (lf 8255266875))) (node (node (lf 1843353) (lf 878307492936286266) (lf 990899678751719492) (lf 1843353)) (node (lf 118210990497927) (lf 8486340030305348829214) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 806222408020246540) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 122055186694156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 8707655914397899292686) (lf 4764917767)) (node (lf 1450033) (lf 1117019164512288870) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 9372080988917983051816) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057627309) (lf 1112503468981616688) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237139) (lf 3375485) (lf 8191291202118238208026) (lf 1237139)) (node (lf 12953526441) (lf 8412553050711841521688) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 9150620984139798331438) (lf 16846135515) (lf 16846135515)) (node (lf 1859795) (lf 8559919828922833928200) (lf 1859795) (lf 1859795))) (node (node (lf 12684861595) (lf 1134993976845107230) (lf 8191237171017337569328) (lf 12684861595)) (node (lf 12819325087) (lf 6862999529118679597084) (lf 12819325087) (lf 12819325087)) (node (lf 6510338141) (lf 9150593984532266614870) (lf 6510338141) (lf 6510338141)) (node (lf 68727329235005) (lf 8191291192222633558024) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6912548903) (lf 1026926277485690944) (lf 8781641079862801956934) (lf 6912548903)) (node (lf 128106595131529) (lf 109962706878504) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143297191) (lf 999876089398845452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293453) (lf 8560136003903971360780) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 8781587004781436207116) (lf 90119)) (node (lf 7046897705) (lf 136352864755832) (lf 8781713142954398154832) (lf 7046897705)) (node (lf 1794255) (lf 7084387486198430908456) (lf 1794255) (lf 1794255)) (node (lf 132506789404841) (lf 1112503466699915278) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13490135177) (lf 3244381) (lf 8117504219226196017166) (lf 13490135177)) (node (lf 483379) (lf 8264843990133075312664) (lf 483379) (lf 483379)) (node (lf 5704933445) (lf 123158725492832) (lf 5704933445) (lf 5704933445)) (node (lf 140203907735783) (lf 999907980940656710) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563219) (lf 878307490654584856) (lf 11812208688) (lf 2080563219)) (node (lf 33539064504349) (lf 9298167903037351002136) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 1080969476167958586) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443547829) (lf 8117261021547782684680) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030431759) (lf 1135014319756378152) (lf 8560289146082511536176) (lf 52231030431759)) (node (lf 811075) (lf 8486511165991677591580) (lf 811075) (lf 811075)) (node (lf 15504023779) (lf 135804450734131) (lf 15504023779) (lf 15504023779)) (node (lf 70927023824991) (lf 78074720927756) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1071933685718958092) (lf 1204363)) (node (lf 130304007577741) (lf 1008923977362178134) (lf 1062971566440939614) (lf 130304007577741)) (node (lf 15906480269) (lf 1117002670025932840) (lf 15906480269) (lf 15906480269)) (node (lf 9150634525732254580904) (lf 11812134960) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13758734477) (lf 3539303) (lf 8781713106670514438158) (lf 13758734477)) (node (lf 1515699) (lf 9150296712871999160344) (lf 1515699) (lf 1515699)) (node (lf 6376054807) (lf 139654084264062) (lf 6376054807) (lf 6376054807)) (node (lf 132507192107185) (lf 114357799878707) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253513) (lf 711654512359882780) (lf 120959567364166) (lf 1253513)) (node (lf 139101174472885) (lf 774711505353768988) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701911) (lf 1080987068756918336) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 9127854088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302685) (lf 878307492533633076) (lf 8781541999571487998020) (lf 1302685)) (node (lf 8412670172896167502018) (lf 1116987276192055326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132963) (lf 891787500996575240) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 7305604284502109274124) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 120955809267726) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1135030259721961483) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 9371954888128416448552) (lf 14966972615) (lf 14966972615)) (node (lf 200119438647402) (lf 15839158380) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1712271) (lf 3482023) (lf 8560081968405024210970) (lf 1712271)) (node (lf 3825639465) (lf 1116987275789402136) (lf 3825639465) (lf 3825639465)) (node (lf 8120967253) (lf 9371810776238875213870) (lf 8120967253) (lf 8120967253)) (node (lf 1007667) (lf 129754385612908) (lf 1007667) (lf 1007667))) (node (node (lf 8043618172539877081226) (lf 1116978478823964700) (lf 14764998748) (lf 8043618172539877081226)) (node (lf 8523358271) (lf 954857689472204828) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612375) (lf 131956832010342) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 8191237149027105013768) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 1008913531397734458) (lf 999906878006476868) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1117002669354844190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 16577036300) (lf 61029808365639) (lf 61029808365639)) (node (lf 3514795) (lf 9396289548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8560136005003482988558) (lf 11208302727)) (node (lf 167130062790702) (lf 136355549569144) (lf 167130062790702) (lf 167130062790702)) (node (lf 16174948557) (lf 1144009974407479342) (lf 16174948557) (lf 16174948557)) (node (lf 139104127393965) (lf 1044931877552939056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295441555) (lf 3539325) (lf 936833393478991898) (lf 14295441555)) (node (lf 16711622825) (lf 963880281621315608) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 900822192135553076) (lf 14967070875) (lf 14967070875)) (node (lf 2007157) (lf 5682236760618164142088) (lf 2007157) (lf 2007157))) (node (node (lf 14832345243) (lf 878307491728326696) (lf 7674737344151785357360) (lf 14832345243)) (node (lf 1581121) (lf 8486313007608072929308) (lf 1581121) (lf 1581121)) (node (lf 8657838175) (lf 1080990369439334496) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672658288700) (lf 936823497874341896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11342766215) (lf 1116998270033264704) (lf 8781650087062056714310) (lf 11342766215)) (node (lf 1044945627757707400) (lf 131952939434024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870067985174806694) (lf 1071955127001006092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244303) (lf 8191237151226128269324) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 8707854071681992327180) (lf 286739)) (node (lf 128104984289447) (lf 139651400097918) (lf 8707863122861712195676) (lf 128104984289447)) (node (lf 1925339) (lf 8486340035802906968104) (lf 1925339) (lf 1925339)) (node (lf 136905372803301) (lf 1112516660839645198) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 122891) (lf 3211615) (lf 936826796409225230) (lf 122891)) (node (lf 1532083) (lf 9150287705672744402968) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 1008922876307046484) (lf 121510330785989) (lf 121510330785989)) (node (lf 131407411994799) (lf 108863664685126) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 122058407919676) (lf 10268893319)) (node (lf 68723839311925) (lf 9150620972045170425880) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928845) (lf 8265105217603160948794) (lf 123709890928845) (lf 123709890928845)) (node (lf 1040503) (lf 8781343808202534502408) (lf 1040503) (lf 1040503))) (node (node (lf 10671579287) (lf 16107536523) (lf 8781695110963702595632) (lf 10671579287)) (node (lf 1859779) (lf 8486529180390187106332) (lf 1859779) (lf 1859779)) (node (lf 15772442787) (lf 806222407751811080) (lf 15772442787) (lf 15772442787)) (node (lf 115457138711704186634616894) (lf 7305550241306580729868) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3522869) (lf 7231817309306648477710) (lf 1597587)) (node (lf 129754184654988) (lf 1135024766928781398) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376005711) (lf 8265096200508301541416) (lf 6376005711) (lf 6376005711)) (node (lf 7449976939) (lf 13288128563) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 3309929) (lf 107762474844186) (lf 9961448981879698046982)) (node (lf 2023609) (lf 6862945483724127797272) (lf 2023609) (lf 2023609)) (node (lf 122609976533143) (lf 6862999539014284247086) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 999920069864292403) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044376608787) (lf 810733704162213916) (lf 130855172161606) (lf 17044376608787)) (node (lf 139100905971885) (lf 900812294920142876) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451359) (lf 1135039060378615872) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933496) (lf 8117360100739585015816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1581215) (lf 963877534721294388) (lf 8560226106682844512324) (lf 1581215)) (node (lf 8412670172895966150788) (lf 8264952079822667284510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 990866690986631176) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590849) (lf 8707556834106585333772) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1105927) (lf 3473729) (lf 130851414065166) (lf 1105927)) (node (lf 131403384938639) (lf 1144037459983581280) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 9371972902526925963304) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091627) (lf 1048627) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1712269) (lf 3252619) (lf 8560136011600552755226) (lf 1712269)) (node (lf 4362543129) (lf 7896017195049270280216) (lf 4362543129) (lf 4362543129)) (node (lf 1549304248956272664) (lf 131954818531374) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2007251) (lf 76974940848136) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569883) (lf 864777999202385950) (lf 129757942218856) (lf 51131384569883)) (node (lf 4228243487) (lf 1135001674567352348) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 139654084493438) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 882780302345797640) (lf 16846250171) (lf 16846250171))) (node (node (lf 6778429481) (lf 1116999922454822970) (lf 8191291226307494019142) (lf 6778429481)) (node (lf 114912455614661) (lf 8486511167091189219358) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118569510) (lf 882803942651101196) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211529) (lf 8117360102938608271372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 8191237152325639897102) (lf 13355835527)) (node (lf 132504104607919) (lf 1135043454868357240) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079633) (lf 1135006073687605300) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368015970476) (lf 1071953476324278320) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670937) (lf 3473791) (lf 8707908122574102265882) (lf 14295670937)) (node (lf 94905178124558541550665754) (lf 1135017067461705752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1080966177230372916) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 7231763262812585050120) (lf 8389566549) (lf 8389566549))) (node (node (lf 1810589) (lf 954855489308098600) (lf 8707755012281399296048) (lf 1810589)) (node (lf 70922862567473) (lf 9297996768450533867548) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313297) (lf 1144046261780856928) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067049149) (lf 8781641045777941495816) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11745419399) (lf 1144021520621748288) (lf 1062958372301406278) (lf 11745419399)) (node (lf 745551) (lf 6862972514117985091624) (lf 745551) (lf 745551)) (node (lf 66527500754985) (lf 806229005224329230) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391763) (lf 882782501369053196) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 8707863078881247084556) (lf 1106053)) (node (lf 828759099802173576) (lf 1026937272601968724) (lf 1044956068419797084) (lf 828759099802173576)) (node (lf 14027432133) (lf 1080969474959999016) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 10335182874) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1269899) (lf 3408225) (lf 8781641049076476379150) (lf 1269899)) (node (lf 11363716799950966136882) (lf 6420178589958019465240) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 131956429127776) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762366017742) (lf 999913474472263760) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 1026904287253135384) (lf 114362363281476) (lf 14429642887)) (node (lf 11658900736126696767540) (lf 9298275989428408090648) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053717661) (lf 9150593969139103825978) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089207) (lf 107761266884616) (lf 2089207) (lf 2089207))) (node (node (lf 10671546511) (lf 864786795295408174) (lf 8560181066288524214332) (lf 10671546511)) (node (lf 11953940565910645915652) (lf 1117024659453181980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258211) (lf 16577003528) (lf 7047258211) (lf 7047258211)) (node (lf 1148555360443678942) (lf 8559928838321111941132) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3473719) (lf 8707556835206096961550) (lf 872488965)) (node (lf 1433647) (lf 1026943873429831776) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8265105207707556298792) (lf 7449731143) (lf 7449731143)) (node (lf 16040960235) (lf 13960110160) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044522893318) (lf 3260781) (lf 122056126218266) (lf 81605370723245044522893318)) (node (lf 1564839) (lf 9150341748868272947224) (lf 1564839) (lf 1564839)) (node (lf 1108007568553853078) (lf 8264979110216524578862) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1085498367919587536) (lf 1062971569863491678) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85232590831888008332066826) (lf 878307490923020316) (lf 127557308317776) (lf 85232590831888008332066826)) (node (lf 9298023808194401697964) (lf 1080956280014962716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424664121374) (lf 1117010368754810966) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615723) (lf 8781442887394336833544) (lf 8389615723) (lf 8389615723))) (node (node (lf 1581213) (lf 1116991672963498036) (lf 8191345268403510935620) (lf 1581213)) (node (lf 12027736546106338197510) (lf 9297969747952281223198) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1062977070778040516) (lf 1062947927477813256) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 14167680482238421467200) (lf 107761535320076) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 7674638246268285353998) (lf 4764803079)) (node (lf 1071953480082833550) (lf 1117018061242564708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580942) (lf 1135039058768003112) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091621) (lf 891809491229130800) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027202697) (lf 3473785) (lf 7674737332057157451802) (lf 14027202697)) (node (lf 12953526453) (lf 9297969744653746339864) (lf 12953526453) (lf 12953526453)) (node (lf 6241869851) (lf 1080981569990737966) (lf 6241869851) (lf 6241869851)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 10478164998020038606860) (lf 1035935127282958366) (lf 15838740588) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 7895990175650529263644) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 9150593983432754987092) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727732019293) (lf 8560181037701221892104) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1315106070263513092) (lf 954870336271843392) (lf 936857582734803014) (lf 1315106070263513092)) (node (lf 114912455614601) (lf 9150611968144450551838) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777095) (lf 1112497969007476748) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 8781442889593360089100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3342667) (lf 882783600880680974) (lf 1122313)) (node (lf 132504104607917) (lf 5829873772398985314328) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 1116994973712973882) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 990899682174271556) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954862087519273106) (lf 3309953) (lf 107763951239216) (lf 954862087519273106)) (node (lf 1126004373065261234) (lf 8265105198911463276568) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555767837) (lf 8486511179185817124916) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980582645) (lf 8190993954647226564616) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861581) (lf 1008913530189774888) (lf 8560226095687728234544) (lf 12684861581)) (node (lf 11806492703664705568816) (lf 1080980469271134236) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15101321437) (lf 9150621013826612281444) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 8781650052977196253192) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1384489) (lf 123158725222496) (lf 8781641085360360095824) (lf 1384489)) (node (lf 745483) (lf 1080959579355201576) (lf 745483) (lf 745483)) (node (lf 1621361843598311464) (lf 806241099852414990) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3424537) (lf 8560181039900245147660) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 8191291194421656813580) (lf 155653)) (node (lf 3288670217) (lf 16107765899) (lf 999913475076243536) (lf 3288670217)) (node (lf 1925325) (lf 8412526037910170271784) (lf 1925325) (lf 1925325)) (node (lf 128108608659625) (lf 891811142040076302) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1188972293469052934) (lf 3342673) (lf 8707754993589701623822) (lf 1188972293469052934)) (node (lf 8855301943827497320616) (lf 6862891440528599253016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8043744303020015894674) (lf 1144019870012129344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538449985582) (lf 1112503470458011718) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080579607) (lf 837753102903230488) (lf 127555160834096) (lf 2080579607)) (node (lf 35738222026805) (lf 8486511163792654336024) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 9150620987438333214772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549845) (lf 84671522357256) (lf 16980549845) (lf 16980549845))) (node (node (lf 17044242358287) (lf 131954482937896) (lf 8707854091473201627184) (lf 17044242358287)) (node (lf 565315) (lf 9150548916650155622428) (lf 565315) (lf 565315)) (node (lf 7181475939) (lf 1135043461646352504) (lf 7181475939) (lf 7181475939)) (node (lf 9335178535360133824700) (lf 1062924287440945160) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1138823) (lf 3260721) (lf 1044912087954685964) (lf 1138823)) (node (lf 1044936280432255112) (lf 1135023663659057236) (lf 8781695136252470034526) (lf 1044936280432255112)) (node (lf 13758931085) (lf 1026930677478359080) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063176) (lf 84670985691162) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1206980094170578948) (lf 3424615) (lf 8707908115977032499214) (lf 1206980094170578948)) (node (lf 417831) (lf 8264852997332330070040) (lf 417831) (lf 417831)) (node (lf 6376054867) (lf 1117018063457157220) (lf 6376054867) (lf 6376054867)) (node (lf 9372022478413690945710) (lf 1112518864292118608) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218440) (lf 1116999920173121560) (lf 130855037943876) (lf 1261038683667218440)) (node (lf 139100906021045) (lf 8412426952121298173980) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298154428528259072156) (lf 1135039059975962682) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658034793) (lf 127552476479496) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606218076303) (lf 131954482987054) (lf 8191246189211708604484) (lf 122606218076303)) (node (lf 125907571875973) (lf 1080956280149180446) (lf 125907571875973) (lf 125907571875973)) (node (lf 64328745918533) (lf 882780301741817864) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 6493947545257412608012) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 565253) (lf 3506491) (lf 107761669537806) (lf 565253)) (node (lf 61027123585039) (lf 131956429316192) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448519) (lf 1080987067146305576) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 14898937907) (lf 1941613) (lf 1941613))) (node (node (lf 1171593) (lf 3260783) (lf 7305703371390492999706) (lf 1171593)) (node (lf 9076653869361316282518) (lf 963864888458526744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120967255) (lf 900825490267832366) (lf 8120967255) (lf 8120967255)) (node (lf 1085497268139327664) (lf 127555362357352) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8043492070650799079562) (lf 1026906486276390940) (lf 127558113624156) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 837764099160358940) (lf 4362592315) (lf 4362592315)) (node (lf 123710025162911) (lf 1035953272043389028) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114833147) (lf 7305793433487435923464) (lf 17114833147) (lf 17114833147))) (node (node (lf 15101075609) (lf 109963646165050) (lf 8560289157077627813956) (lf 15101075609)) (node (lf 127007083520135) (lf 9150422816960100646942) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273482311) (lf 9395658764) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227907) (lf 127552744914956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 8781442890692871716878) (lf 4765048839)) (node (lf 35737416622121) (lf 1135033563021803622) (lf 35737416622121) (lf 35737416622121)) (node (lf 22549364817) (lf 109962841129006) (lf 22549364817) (lf 22549364817)) (node (lf 139104127590605) (lf 999895880608145456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269907) (lf 3391869) (lf 8560226083593100328986) (lf 1269907)) (node (lf 12953526425) (lf 8486340027006813945880) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 9298194936729743179822) (lf 14832853147) (lf 14832853147)) (node (lf 1859763) (lf 8707493781512778776584) (lf 1859763) (lf 1859763))) (node (node (lf 14832345243) (lf 1144001176099864606) (lf 8560172052492199690288) (lf 14832345243)) (node (lf 17114325179) (lf 7896017197248293535772) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051153) (lf 1080990368768245846) (lf 53332690051153) (lf 53332690051153)) (node (lf 68726792364093) (lf 8560226073697495678984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6912598055) (lf 1035935129564659776) (lf 990900778263347270) (lf 6912598055)) (node (lf 1044949476249747652) (lf 954857690277511208) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266394278) (lf 1044912086343639052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326221) (lf 7305793435686459179020) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 936825696897597452) (lf 155655)) (node (lf 7046766601) (lf 136352865214584) (lf 1062963869859545168) (lf 7046766601)) (node (lf 1925327) (lf 900822191330246696) (lf 1925327) (lf 1925327)) (node (lf 136904835915977) (lf 990890333842407438) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490266249) (lf 3277149) (lf 8191291195521168441358) (lf 13490266249)) (node (lf 417827) (lf 8412417942723020161048) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 16107765932) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192058031) (lf 1112511167039520838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080563207) (lf 109961364463640) (lf 107764756545596) (lf 2080563207)) (node (lf 68723570860085) (lf 8486529178191163850776) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 1008916280176803898) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443416757) (lf 8191047997842755108872) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551816850382935736334) (lf 105564660129856) (lf 8707863098672456384560) (lf 10551816850382935736334)) (node (lf 1614019) (lf 1080987066340999196) (lf 1614019) (lf 1614019)) (node (lf 15369789603) (lf 630578718045208584) (lf 15369789603) (lf 15369789603)) (node (lf 70927023726687) (lf 6493893502061884063756) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335435) (lf 3391797) (lf 84671925010446) (lf 1335435)) (node (lf 130304812884109) (lf 1026938375871692886) (lf 1071978765695696990) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 1135017068535447592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579047833768) (lf 16577331248) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 1062927585975828494) (lf 7527046286980775231620)) (node (lf 1564857) (lf 9297870665461944008728) (lf 1564857) (lf 1564857)) (node (lf 5839052823) (lf 1135043457082949752) (lf 5839052823) (lf 5839052823)) (node (lf 132507192074449) (lf 114361222824016) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1515673) (lf 756690503801831452) (lf 122059079008326) (lf 1515673)) (node (lf 106115557073053) (lf 6641584557038233780252) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690001951) (lf 9150593972437638709312) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905708437736) (lf 7231916385199915925512) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302681) (lf 109964250480692) (lf 891820486949388356) (lf 1302681)) (node (lf 7822338331541218279556) (lf 7895990176750040891422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 1112497968739041288) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808577) (lf 7674539165976971395084) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155205) (lf 3375425) (lf 122055320911886) (lf 1155205)) (node (lf 131403519221927) (lf 1135030260728823904) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1080989266169593896) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517284) (lf 16577822828) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155209) (lf 3391859) (lf 8707655920994969059354) (lf 1155209)) (node (lf 3825639449) (lf 1135001674298916888) (lf 3825639449) (lf 3825639449)) (node (lf 6510256153) (lf 1008916279371497518) (lf 6510256153) (lf 6510256153)) (node (lf 111830139851395718072385586) (lf 130853897240686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 127558247841886) (lf 1286173)) (node (lf 4228341807) (lf 1008900885000749084) (lf 4228341807) (lf 4228341807)) (node (lf 122610245099679) (lf 1117019164847833190) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 8560172030501967134728) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235080355) (lf 1026922978950807610) (lf 1062957272789778500) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 8265105202209998159902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 792710503654096908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7231916387398939181068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 7305793436785970806798) (lf 13355786375)) (node (lf 167130062790696) (lf 138554572365948) (lf 167130062790696) (lf 167130062790696)) (node (lf 132506252353737) (lf 837768498280611892) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 1044931878560006192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295670931) (lf 3383707) (lf 990876589007536154) (lf 14295670931)) (node (lf 16711622809) (lf 1008916277895102488) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 7822257255745224917044) (lf 14698569883) (lf 14698569883)) (node (lf 8389599349) (lf 78074452492296) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 109962438205480) (lf 8117459201921619902512) (lf 121508719730843)) (node (lf 35738356260913) (lf 9150395794262824747036) (lf 35738356260913) (lf 35738356260913)) (node (lf 70925010329681) (lf 9150621011627589025888) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852565098911132447113276) (lf 8191345235418162102280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503532199) (lf 1116999922857476160) (lf 999907977518104646) (lf 15503532199)) (node (lf 1044949476249747592) (lf 1116987276863143976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 1071933685114978316) (lf 1908841) (lf 1908841)) (node (lf 3260687) (lf 8560172032700990390284) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8781641047976964751372) (lf 548883)) (node (lf 128104447402121) (lf 963886881576763476) (lf 8781650099156684619868) (lf 128104447402121)) (node (lf 1794187) (lf 9150422822457658785832) (lf 1794187) (lf 1794187)) (node (lf 132506789388489) (lf 1062947927880466446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 221195) (lf 3277151) (lf 8191345238716696985614) (lf 221195)) (node (lf 1466531) (lf 9297861658262689251352) (lf 1466531) (lf 1466531)) (node (lf 14832804051) (lf 131955623821396) (lf 14832804051) (lf 14832804051)) (node (lf 140203773485231) (lf 990906273405468723) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 129754989428796) (lf 14429659287)) (node (lf 68723839311901) (lf 9298194924635115274264) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 8412724206189379584058) (lf 139103322218709) (lf 139103322218709)) (node (lf 974951) (lf 693629117995892744) (lf 974951) (lf 974951))) (node (node (lf 10671579279) (lf 136352529481848) (lf 7305793462074738245692) (lf 10671579279)) (node (lf 1613893) (lf 9150611967044938924060) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 9127223304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457101795695841518534718) (lf 7674485122781442850828) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597603) (lf 3359031) (lf 7674539167076483022862) (lf 1597603)) (node (lf 1062952877965025420) (lf 1144031962425442390) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 1080980470076440616) (lf 7449747535) (lf 7449747535)) (node (lf 7315742819) (lf 13289021510) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593097067773902854) (lf 3178861) (lf 108861986488346) (lf 9961593097067773902854)) (node (lf 1564851) (lf 8264898033328603856920) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 8264952088618760306734) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507057856689) (lf 999920071542030428) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437673631771) (lf 837755301926486044) (lf 13288603718) (lf 32437673631771)) (node (lf 139100905971869) (lf 7822176177757792567324) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825364418591) (lf 1144046259633373248) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905708339384) (lf 8191147077034557440008) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1843359) (lf 1008913530995081268) (lf 8707800059272789360708) (lf 1843359)) (node (lf 1630279) (lf 8412526032412612132894) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 990866692798906376) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889394241) (lf 8781343810401557757964) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 9530507278) (lf 1006706695)) (node (lf 131404458745999) (lf 1144037463741677664) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 1080990365681238056) (lf 16040714383) (lf 16040714383)) (node (lf 132507057873069) (lf 1466496) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14027202701) (lf 3375481) (lf 8781496940485470027802) (lf 14027202701)) (node (lf 8120705081) (lf 8264952076524132401176) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 1117002670428586030) (lf 1794139) (lf 1794139)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569869) (lf 878307491057238046) (lf 130857453863016) (lf 51131384569869)) (node (lf 8523341871) (lf 6641611578635998052380) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194702) (lf 8265105231896812109908) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 7674737322161552801800) (lf 16846119099) (lf 16846119099))) (node (node (lf 1315079681179140100) (lf 1144021520219095098) (lf 8560226107782356140102) (lf 1315079681179140100)) (node (lf 128106595147973) (lf 1080987066475216926) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563297027211302) (lf 891789696731340812) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227913) (lf 8191147079233580695564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 8560172033800502018062) (lf 13355901063)) (node (lf 11879686313) (lf 1135043458626453624) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906966728) (lf 864793394579767354) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298226494919463764140) (lf 1112519961656279088) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670941) (lf 3539327) (lf 1044919784536080410) (lf 14295670941)) (node (lf 105016045559963) (lf 7896161310237346398232) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 9150422829054728552500) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566517) (lf 7305550239107557474312) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861581) (lf 954870334661230632) (lf 8781541988576371720240) (lf 12684861581)) (node (lf 70922862534705) (lf 8265006121918684200988) (lf 70922862534705) (lf 70922862534705)) (node (lf 8657838161) (lf 9298276029010826690656) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527069) (lf 990866693402886152) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503581351) (lf 116561655914580) (lf 8191345275000580702288) (lf 15503581351)) (node (lf 876623) (lf 8264925063722461151272) (lf 876623) (lf 876623)) (node (lf 66527500738601) (lf 9529876494) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490067) (lf 7674737324360576057356) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 8781650055176219508748) (lf 1138821)) (node (lf 1044936280432255142) (lf 1026937276360065108) (lf 8781713149551467921500) (lf 1044936280432255142)) (node (lf 14832771277) (lf 9150449844055423057960) (lf 14832771277) (lf 14832771277)) (node (lf 136905372803273) (lf 846761400327438362) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3514795) (lf 990869991937769486) (lf 1155085)) (node (lf 12685090997) (lf 6641539518842936737816) (lf 12685090997) (lf 12685090997)) (node (lf 16443482325) (lf 1117015864433901664) (lf 16443482325) (lf 16443482325)) (node (lf 9372026984762366017710) (lf 1044949474772582480) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 1026927927625547800) (lf 120959433146436) (lf 7895918115861830975622)) (node (lf 11658900734477227950108) (lf 6641539521041959993372) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9298167940976811344076) (lf 9298167921729048674362) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 108860778528776) (lf 2023655) (lf 2023655))) (node (node (lf 14966579351) (lf 878307492130979886) (lf 8707755018878469062716) (lf 14966579351)) (node (lf 117111747322053) (lf 1135039057962696732) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806341) (lf 806241099449761800) (lf 6778806341) (lf 6778806341)) (node (lf 1148555360443678910) (lf 8707502790911056789516) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 73733) (lf 3506487) (lf 8781343811501069385742) (lf 73733)) (node (lf 26941189316623) (lf 1035951072684589152) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 8412679160297501147176) (lf 5302181903) (lf 5302181903)) (node (lf 15906726115) (lf 13959618640) (lf 15906726115) (lf 15906726115))) (node (node (lf 7600842271574514024582) (lf 3309933) (lf 127553684439066) (lf 7600842271574514024582)) (node (lf 1564823) (lf 837764098891923480) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 8412553062806469427246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 1071978769118249054) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590957989897477251082) (lf 109964250284060) (lf 129756331606096) (lf 85232590957989897477251082)) (node (lf 9298023808194401697948) (lf 9150341751067296202780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105785658228184424395685918) (lf 131956429357152) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615675) (lf 7231970428395444469768) (lf 8389615675) (lf 8389615675))) (node (node (lf 1843357) (lf 1116999922052169780) (lf 8560280149878373056580) (lf 1843357)) (node (lf 98531217821735768159698950) (lf 7822257243650597011486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099005867797004484) (lf 1112518859460280328) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 14167680482238152835136) (lf 108861046964236) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 8117360104038119899150) (lf 1543626759)) (node (lf 1071961176731410574) (lf 1135032459752079460) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184724396580942) (lf 1144046258022760488) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823917) (lf 1112497971423395888) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1712305) (lf 3539321) (lf 8707755000186771390490) (lf 1712305)) (node (lf 12416622761) (lf 900822190256504856) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 8486511175887282241582) (lf 6376087579) (lf 6376087579)) (node (lf 2056419) (lf 7674476113383164837896) (lf 2056419) (lf 2056419))) (node (node (lf 1279072875734867980) (lf 131954482855966) (lf 7305793455477668479024) (lf 1279072875734867980)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918370892693662) (lf 1117024663211278420) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492573) (lf 8707754990291166740488) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1315106070263562244) (lf 963877535526600768) (lf 8191345269503022563398) (lf 1315106070263562244)) (node (lf 128106595147913) (lf 9150620975343705309214) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777063) (lf 936847138179645452) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 792710508821479436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541666164741) (lf 3178833) (lf 7674737325460087685134) (lf 22541666164741)) (node (lf 16174686381) (lf 6198808653873847435288) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 1135009372222488634) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 1044942877702815812) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087250788484) (lf 702645114081869848) (lf 108863462883376) (lf 954862087250788484)) (node (lf 9224227824150620029082) (lf 1080981568514342936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 1080987067951611956) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114405) (lf 8559928836122088685576) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345229) (lf 1026913083346157608) (lf 8707800048277673082928) (lf 14832345229)) (node (lf 12953575613) (lf 9150539909450900865052) (lf 12953575613) (lf 12953575613)) (node (lf 15101321425) (lf 1117024664285020260) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054703836) (lf 999873892657643528) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3288670247) (lf 123158725681248) (lf 990906275821486160) (lf 3288670247)) (node (lf 12175328519692063621130) (lf 9150368779262130241576) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1621361843598295080) (lf 1112485874513608718) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3490073) (lf 8707754992490189996044) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 8560226075896518934540) (lf 286725)) (node (lf 7046832169) (lf 16107765827) (lf 8707908152260916215888) (lf 7046832169)) (node (lf 1679499) (lf 8486313014205142695976) (lf 1679499) (lf 1679499)) (node (lf 136905372803303) (lf 1112497969141694478) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1188972293469052932) (lf 3277145) (lf 8781541969884674048014) (lf 1188972293469052932)) (node (lf 1466419) (lf 7822122132363240767512) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 116561655726164) (lf 1744981) (lf 1744981)) (node (lf 13503584176538181550126) (lf 990900775847247923) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1677910023) (lf 878304192119652376) (lf 129754184122416) (lf 1677910023)) (node (lf 35738222026781) (lf 1080987066072563736) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 1135039059573309492) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980549813) (lf 6493947543058389352456) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 1116985075893731368) (lf 8781641067768174051376) (lf 52228882915343)) (node (lf 581699) (lf 9298122869240100470812) (lf 581699) (lf 581699)) (node (lf 7181492323) (lf 1144050660901109880) (lf 7181492323) (lf 7181492323)) (node (lf 1139544861982818492) (lf 1071931486695702536) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1204359) (lf 3309873) (lf 8781713105571002810380) (lf 1204359)) (node (lf 103915728511117) (lf 1135023667417153620) (lf 1044957167931424862) (lf 103915728511117)) (node (lf 15906611405) (lf 1035937876733116456) (lf 15906611405) (lf 15906611405)) (node (lf 9150666052579048063144) (lf 11811577904) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11610988677) (lf 3457383) (lf 8781695092272004923406) (lf 11610988677)) (node (lf 417815) (lf 8412426949922274918424) (lf 417815) (lf 417815)) (node (lf 5839151175) (lf 136355549380728) (lf 5839151175) (lf 5839151175)) (node (lf 132507192107241) (lf 1071971067906097203) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253527) (lf 1134990678310223896) (lf 13154385988) (lf 1253527)) (node (lf 139100906021037) (lf 9150296715071022415900) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976408625308) (lf 9298276008120105762874) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8121032761) (lf 129751499767816) (lf 8121032761) (lf 8121032761))) (node (node (lf 122608365592719) (lf 1116999921649516590) (lf 8560181070686570725444) (lf 122608365592719)) (node (lf 125908377247941) (lf 9150341752166807830558) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 891787497708085256) (lf 7852630117) (lf 7852630117)) (node (lf 70927023841377) (lf 6936669403027247153164) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 108861181181966) (lf 9463472261)) (node (lf 11142112670088899641358) (lf 1117015862219309152) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966989007) (lf 9150593959243499175976) (lf 14966989007) (lf 14966989007)) (node (lf 1639378441399517284) (lf 15570108467) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11879440521) (lf 3285391) (lf 7674638252865355120666) (lf 11879440521)) (node (lf 1515577) (lf 1008900884732313624) (lf 1515577) (lf 1515577)) (node (lf 6510272537) (lf 1080969475362652206) (lf 6510272537) (lf 6510272537)) (node (lf 958515) (lf 1071986465699643500) (lf 958515) (lf 958515))) (node (node (lf 8043618172539944263818) (lf 1035913685531148316) (lf 129757136912476) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 864785696924631068) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862863) (lf 131956697792612) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980599019) (lf 7674728314962298044424) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843393) (lf 109964250529850) (lf 8707863109667572662340) (lf 1843393)) (node (lf 127008023044231) (lf 963880282023968798) (lf 127008023044231) (lf 127008023044231)) (node (lf 61029942616135) (lf 12013633548) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 129751768203276) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 7231970431693979353102) (lf 9597689991)) (node (lf 1369129474381430824) (lf 136355549110392) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 132505178595529) (lf 1008901985586118702) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590573) (lf 999895882286219312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1728659) (lf 3416479) (lf 8707800036183045177370) (lf 1728659)) (node (lf 16711688377) (lf 9150422813661565763608) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 1135039059170656302) (lf 14967070931) (lf 14967070931)) (node (lf 1728691) (lf 8781280757807751200776) (lf 1728691) (lf 1728691))) (node (node (lf 10537361549) (lf 1144021518340046878) (lf 8707746005082144538672) (lf 10537361549)) (node (lf 17114325167) (lf 8264952078723155656732) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329693) (lf 1117024663345496150) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419804) (lf 8707800026287440527368) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11342766243) (lf 131954281373760) (lf 8560289158177139441734) (lf 11342766243)) (node (lf 936859236700815496) (lf 1008900885806055464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076843046387410583718) (lf 1044933529236733964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162383) (lf 7674728317161321299980) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3440927) (lf 8191345237617185357836) (lf 286727)) (node (lf 57727649128457) (lf 138551888011388) (lf 1071971069114302544) (lf 57727649128457)) (node (lf 1794243) (lf 8264979106917989695528) (lf 1794243) (lf 1794243)) (node (lf 136904835915945) (lf 999897533097164814) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793297612932) (lf 3342685) (lf 8560226076996030562318) (lf 7379454317793297612932)) (node (lf 417811) (lf 8486204919017992585240) (lf 417811) (lf 417811)) (node (lf 6241820741) (lf 136352865026168) (lf 6241820741) (lf 6241820741)) (node (lf 140203907735759) (lf 1044943977214443590) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838725143) (lf 109964250251288) (lf 108864268189756) (lf 5838725143)) (node (lf 68723570860061) (lf 9150611964845915668504) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 1117002671233892410) (lf 139103053766869) (lf 139103053766869)) (node (lf 9298276040562678857908) (lf 8559982879317617229832) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399830) (lf 123158389948512) (lf 8781650074967428808752) (lf 10551960982613777399830)) (node (lf 1630403) (lf 9150593952646429409308) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 630578722608611336) (lf 15772475619) (lf 15772475619)) (node (lf 70927023595583) (lf 6936615359831718608908) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1597579) (lf 3424565) (lf 6493947546356924235790) (lf 1597579)) (node (lf 103365905588364) (lf 131955758227542) (lf 1062977063999078504) (lf 103365905588364)) (node (lf 1695823) (lf 1144024267790204968) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 12616958003) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1171471) (lf 3211625) (lf 1071934785230585870) (lf 1171471)) (node (lf 1515687) (lf 774711505085333528) (lf 1515687) (lf 1515687)) (node (lf 122609976631495) (lf 1144050656337707128) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074417) (lf 114357800198224) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393353) (lf 94568469520412) (lf 127556637229126) (lf 12416393353)) (node (lf 139101174472877) (lf 6862945485923151052828) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825498701855) (lf 9298185939426093072448) (lf 69825498701855) (lf 69825498701855)) (node (lf 1121531563521933496) (lf 7305703361494888349704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953313433) (lf 954870335466537012) (lf 8117504248913009967172) (lf 12953313433)) (node (lf 8412634141899923931268) (lf 8264925058224903012382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497681093) (lf 936847137911209992) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023611969) (lf 8191048000041778364428) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 127552879132686) (lf 13221601413)) (node (lf 131404458762415) (lf 1135030259721961539) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165199) (lf 9150611973642008690728) (lf 13893165199) (lf 13893165199)) (node (lf 200119438647396) (lf 15972810803) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 14026907785) (lf 3424627) (lf 8781442897289941483546) (lf 14026907785)) (node (lf 8120639541) (lf 6862972505321892069400) (lf 8120639541) (lf 8120639541)) (node (lf 8120868889) (lf 1026930677881012270) (lf 8120868889) (lf 8120868889)) (node (lf 2056437) (lf 5239505895649074839560) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025421) (lf 1134992877333479452) (lf 129757271130206) (lf 33537051025421)) (node (lf 4228341791) (lf 131952939335708) (lf 4228341791) (lf 4228341791)) (node (lf 140202699612319) (lf 136355549610104) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 8707745983091911983112) (lf 17114816731) (lf 17114816731))) (node (node (lf 124256760676515) (lf 131954483085370) (lf 1071964472044535876) (lf 124256760676515)) (node (lf 8486466154191170060422) (lf 9298122870339612098590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 792710508217499660) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3383707) (lf 7305703363693911605260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 7674728318260832927758) (lf 10134610055)) (node (lf 106114751783081) (lf 138554572824700) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206729) (lf 864790096044884020) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368016167084) (lf 1112516663121346608) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295474329) (lf 3408255) (lf 8560289133987883630618) (lf 14295474329)) (node (lf 9150449853405299277976) (lf 131954818351128) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 8264979113515059462196) (lf 16846119067) (lf 16846119067)) (node (lf 8121131061) (lf 6493893499862860808200) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286285) (lf 109962437615656) (lf 8191246178216592326704) (lf 1286285)) (node (lf 70922862583857) (lf 8264979100320919928860) (lf 70922862583857) (lf 70922862583857)) (node (lf 6510321745) (lf 1117024664016584800) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180253) (lf 8560280116893024223240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11745419427) (lf 1135012668542779456) (lf 8707908146763358076998) (lf 11745419427)) (node (lf 1044949476249731208) (lf 1135001675372658728) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755045) (lf 98415686975500) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293455) (lf 8707745985290935238668) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 990868892426141708) (lf 548899)) (node (lf 128105521225897) (lf 1008922874092453972) (lf 999920072146010204) (lf 128105521225897)) (node (lf 1925259) (lf 900825489865179176) (lf 1925259) (lf 1925259)) (node (lf 132506789388457) (lf 1071955127135223822) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155211) (lf 3318163) (lf 8560280120191559106574) (lf 1155211)) (node (lf 1466515) (lf 6198817661073102192664) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 1117009267364134996) (lf 14295916741) (lf 14295916741)) (node (lf 140203773452463) (lf 1112510068198965328) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642899) (lf 1008889888743620632) (lf 12617515068) (lf 14429642899)) (node (lf 68723570810909) (lf 1117024659184746520) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928797) (lf 8486511182484352008250) (lf 123709890928797) (lf 123709890928797)) (node (lf 974935) (lf 96766150443016) (lf 974935) (lf 974935))) (node (node (lf 12819095707) (lf 139651064365182) (lf 8781532987974186729532) (lf 12819095707)) (node (lf 1459212463387459588) (lf 9150620974244193681436) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876069) (lf 12013600776) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 8117206980551277395980) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 8191048001141289992206) (lf 7158066364012550996100)) (node (lf 129754989961356) (lf 1144031966183538774) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 9150539916047970631720) (lf 5436465167) (lf 5436465167)) (node (lf 8255283307) (lf 16577511494) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863866925062) (lf 3195245) (lf 114359544709146) (lf 9961593105863866925062)) (node (lf 1466535) (lf 8486258962213521129496) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951382) (lf 8486313017503677579310) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057660081) (lf 1071977669606621276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859659795) (lf 864776899690758172) (lf 120960238452816) (lf 50029859659795)) (node (lf 139100905906333) (lf 8264898035527627112476) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424664186958) (lf 1117009269243183188) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2056315) (lf 8560081958509419560968) (lf 2056315) (lf 2056315))) (node (node (lf 1286297) (lf 1026919680415924276) (lf 8781587035567761784900) (lf 1286297)) (node (lf 12027736550504854511682) (lf 8486313008707584557086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134706081079493) (lf 1044933528968298504) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926620958785) (lf 693631317019148300) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 7231916388498450808846) (lf 1543577607)) (node (lf 855780697969049742) (lf 131956697292900) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 9150620980841263448104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639781) (lf 891809487940640816) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1450121) (lf 3408249) (lf 7674728324857902694426) (lf 1450121)) (node (lf 3825541145) (lf 8412526029114077249560) (lf 3825541145) (lf 3825541145)) (node (lf 6376104027) (lf 1144024268192858158) (lf 6376104027) (lf 6376104027)) (node (lf 2056439) (lf 6936606350433440595976) (lf 2056439) (lf 2056439))) (node (node (lf 1279055281468424204) (lf 963857191004717086) (lf 15570305128) (lf 1279055281468424204)) (node (lf 8523341855) (lf 6862972507520915324956) (lf 8523341855) (lf 8523341855)) (node (lf 8265145767599913156766) (lf 1080981572540874836) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 8117459179931387346952) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1315106070263562274) (lf 109964048818240) (lf 8707800060372300988486) (lf 1315106070263562274)) (node (lf 110514274869385) (lf 9150593953745941037086) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777123) (lf 891811141905858572) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293449) (lf 8560081960708442816524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 8707745986390446866446) (lf 13356032135)) (node (lf 132503030833321) (lf 1144050657881211000) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 1008908582655885370) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 891820490371940420) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810733705035399300) (lf 3178881) (lf 1062934183045595162) (lf 810733705035399300)) (node (lf 138001394393243) (lf 8265096191712208519192) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 9297996781644673400884) (lf 68725718605853) (lf 68725718605853)) (node (lf 7852564565) (lf 7674485120582419595272) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345229) (lf 963877533915988008) (lf 8117504237917893689392) (lf 14832345229)) (node (lf 11806208975238779568176) (lf 1080969474154692636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12987084341976450695248) (lf 9372063005305799114848) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664527037) (lf 8560289124092278980616) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503515783) (lf 117661167083606) (lf 8560280156475442823248) (lf 15503515783)) (node (lf 647179) (lf 8412499016312405999656) (lf 647179) (lf 647179)) (node (lf 1621361843598311524) (lf 12013649934) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375385) (lf 8117459182130410602508) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 999876091680899084) (lf 1204357)) (node (lf 1044931881915957384) (lf 131955624009812) (lf 1062970466929311836) (lf 1044931881915957384)) (node (lf 15906513101) (lf 9371810772940340330536) (lf 15906513101) (lf 15906513101)) (node (lf 136905372803241) (lf 1112503467505221658) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206980094170578948) (lf 3195235) (lf 8560289127390813863950) (lf 1206980094170578948)) (node (lf 16443220149) (lf 6862900447727854010392) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 1144037462198173792) (lf 16443416773) (lf 16443416773)) (node (lf 8855513644349823500462) (lf 1062963868517138483) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 1035935126880305176) (lf 122058944790596) (lf 1253401)) (node (lf 106115557187757) (lf 6862900449926877265948) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265136760400524181660) (lf 9150611983537613340730) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023639) (lf 114358336749576) (lf 2023639) (lf 2023639))) (node (node (lf 12819095695) (lf 109962840858670) (lf 8781541995173441486908) (lf 12819095695)) (node (lf 125907840344261) (lf 1144046257217454108) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930430971973) (lf 1112485874110955528) (lf 59930430971973) (lf 59930430971973)) (node (lf 1148555360443547838) (lf 8781289767206029213708) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 693632416530776078) (lf 4630585349)) (node (lf 34637904994319) (lf 131956428505099) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449862223) (lf 9150548923247225389096) (lf 7449862223) (lf 7449862223)) (node (lf 16846266603) (lf 16577593424) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722761) (lf 3342701) (lf 129752707727386) (lf 9597722761)) (node (lf 2023615) (lf 864785696656195608) (lf 2023615) (lf 2023615)) (node (lf 6510272597) (lf 8486340039101441851438) (lf 6510272597) (lf 6510272597)) (node (lf 8892402629997261095088) (lf 1062977067421630568) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85232590957988797898440714) (lf 954848892238331932) (lf 130855843250256) (lf 85232590957988797898440714)) (node (lf 9298023808194401632412) (lf 9297915703657241051164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025195735) (lf 1117015866312949856) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833435) (lf 7305757404690416893960) (lf 8523833435) (lf 8523833435))) (node (node (lf 15101075613) (lf 1135014320561684532) (lf 8707854102468317904964) (lf 15101075613)) (node (lf 127007486189767) (lf 8264979101420431556638) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 1071955126732570632) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 14167680481138641207360) (lf 114358605185036) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8191147080333092323342) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1135032463510175844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 22549241934) (lf 9298275998224501112872) (lf 22549241934) (lf 22549241934)) (node (lf 139104396091597) (lf 936845484885434416) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 936845489046913160) (lf 3187075) (lf 891797397205205018) (lf 936845489046913160)) (node (lf 12416622745) (lf 7896044216647034552344) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 1080987067548958766) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 8117197971152999383048) (lf 2056403) (lf 2056403))) (node (node (lf 1286299) (lf 1116979578335592478) (lf 7674728336952530599984) (lf 1286299)) (node (lf 17114341567) (lf 1080959578549895196) (lf 17114341567) (lf 17114341567)) (node (lf 9371950412022486253726) (lf 1144046260975550548) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492541) (lf 891787501600555016) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1368103) (lf 1008911878976176192) (lf 8560280150977884684358) (lf 1368103)) (node (lf 128107132035269) (lf 9298194927933650157598) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608413863) (lf 1112503466565697548) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 7231970430594467725324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098481635332) (lf 3211601) (lf 8117459183229922230286) (lf 9740061028098481635332)) (node (lf 132504104607913) (lf 774704908015468568) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698602707) (lf 1008911881190768704) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 1071964475467087940) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519223940) (lf 878294296514854936) (lf 114361021104176) (lf 954862087519223940)) (node (lf 1126003273486450842) (lf 9150548914451132366872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718556701) (lf 9150593965840568942644) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114389) (lf 8707502788712033533960) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 1035935127954047016) (lf 8781587024572645507120) (lf 14832607389)) (node (lf 12953559225) (lf 8265105201110486532124) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 9298276031209849946212) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054703804) (lf 8707908112678497615880) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2751782921) (lf 125357748478052) (lf 8560289163674697580624) (lf 2751782921)) (node (lf 1695949) (lf 9371729708147047514152) (lf 1695949) (lf 1695949)) (node (lf 132506789404901) (lf 882783596854009870) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162395) (lf 8781541968785162420236) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 8707800028486463782924) (lf 548869)) (node (lf 3825541129) (lf 16107765955) (lf 1044949471350030416) (lf 3825541129)) (node (lf 1695939) (lf 9150395800859894513704) (lf 1695939) (lf 1695939)) (node (lf 132506789404873) (lf 936847138313863182) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11342651529) (lf 3195229) (lf 891790800135438350) (lf 11342651529)) (node (lf 434227) (lf 7895909108658213191704) (lf 434227) (lf 434227)) (node (lf 6241820755) (lf 117661167353942) (lf 6241820755) (lf 6241820755)) (node (lf 140203907735787) (lf 990900781685899334) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838675991) (lf 864774700667502616) (lf 130853695766576) (lf 5838675991)) (node (lf 68723839311931) (lf 9150593950447406153752) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 9298276004821570879540) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443547861) (lf 7674539163777948139528) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882882575) (lf 1116999921246863400) (lf 990888683635441712) (lf 52228882882575)) (node (lf 680003) (lf 8412724189696705167388) (lf 680003) (lf 680003)) (node (lf 106993846205060452603936802) (lf 1144052859924365436) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 2089087) (lf 5682236762817187397644) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3326257) (lf 1062926486464200716) (lf 1335431)) (node (lf 130304812916909) (lf 1008923973604081750) (lf 8781713150650979549278) (lf 130304812916909)) (node (lf 14832738445) (lf 131954818482216) (lf 14832738445) (lf 14832738445)) (node (lf 8855486620552901755048) (lf 12013928496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11611119757) (lf 3506535) (lf 1044913187466313742) (lf 11611119757)) (node (lf 93696104730989123072213014) (lf 8486213926217247342616) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376054855) (lf 138554572636284) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107217) (lf 1071971068510322768) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893321) (lf 1135014318682636312) (lf 114362497499206) (lf 10268893321)) (node (lf 106115557138605) (lf 9297870667660967264284) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826911) (lf 131954818678848) (lf 1826911) (lf 1826911)) (node (lf 113643749955258445950943288) (lf 130851011411976) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140077751713934) (lf 1135014320159031342) (lf 8707755023276515573828) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 1008900885134966814) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 891811141637423112) (lf 7315693637) (lf 7315693637)) (node (lf 70927023841345) (lf 7231817308207136849932) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1122437) (lf 3309885) (lf 114358739402766) (lf 1122437)) (node (lf 11142328850567662002214) (lf 1117015865977405536) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040730831) (lf 9298167911833444024360) (lf 16040730831) (lf 16040730831)) (node (lf 200118431989860) (lf 15570722920) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1450127) (lf 3309935) (lf 8117360110635189665818) (lf 1450127)) (node (lf 4362543157) (lf 131952939302936) (lf 4362543157) (lf 4362543157)) (node (lf 8120885273) (lf 9298023799943902789678) (lf 8120885273) (lf 8120885273)) (node (lf 1007715) (lf 1112519965682810988) (lf 1007715) (lf 1007715))) (node (node (lf 8043618171440365453450) (lf 1035935127148740636) (lf 130856648556636) (lf 8043618171440365453450)) (node (lf 4362592287) (lf 109962706780188) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 1117018065336205412) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 8117450172732132589576) (lf 16980599003) (lf 16980599003))) (node (node (lf 1008911880251736216) (lf 1008908580441292858) (lf 8781650085962545086532) (lf 1008911880251736216)) (node (lf 8486466157489772093634) (lf 1008916278297755678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273252903) (lf 9396215820) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 130851279847436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 7305757407988951777294) (lf 10134560903)) (node (lf 167129056133160) (lf 136355548954691) (lf 167129056133160) (lf 167129056133160)) (node (lf 16174948559) (lf 131953073684526) (lf 16174948559) (lf 16174948559)) (node (lf 130307497500845) (lf 1112511165563125808) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147957907) (lf 3441021) (lf 8781587012478017601562) (lf 12147957907)) (node (lf 12416524441) (lf 9297996766251510611992) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 1144046258425413678) (lf 16846151899) (lf 16846151899)) (node (lf 9224480056518695862450) (lf 630578723212591112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684861595) (lf 94569275416616) (lf 8781532981377116962864) (lf 12684861595)) (node (lf 17114325151) (lf 8412526031313100505116) (lf 17114325151) (lf 17114325151)) (node (lf 6510338129) (lf 9298185957018279116896) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792889672658419772) (lf 8781587002582412951560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745435815) (lf 131954483134528) (lf 8707863110767084290118) (lf 11745435815)) (node (lf 8560226109437932765320) (lf 1026915284315570216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1044912087350706188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211535) (lf 8117450174931155845132) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 8560280119092047478796) (lf 548871)) (node (lf 89464347826477860678582280) (lf 138551888470140) (lf 8560289170271767347292) (lf 89464347826477860678582280)) (node (lf 1925315) (lf 8412553059507934543912) (lf 1925315) (lf 1925315)) (node (lf 128108608430249) (lf 1044933529370951694) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 106507) (lf 3162463) (lf 8707800029585975410702) (lf 106507)) (node (lf 1482931) (lf 1080949682676662296) (lf 1482931) (lf 1482931)) (node (lf 7852499029) (lf 963886880033259604) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735727) (lf 1112519963132674118) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893331) (lf 954846693215076376) (lf 114361826410556) (lf 10268893331)) (node (lf 35738221977629) (lf 9298185917435860516888) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733455517) (lf 8486457139288823463994) (lf 121510733455517) (lf 121510733455517)) (node (lf 991351) (lf 8707556831907562078216) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777367054) (lf 125355869429860) (lf 8707908134668730171440) (lf 10551960982613777367054)) (node (lf 1728707) (lf 9298167905236374257692) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 1112466082901360648) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634747966) (lf 7231763265011608305676) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3506485) (lf 6936669404126758780942) (lf 1335443)) (node (lf 129754989985965) (lf 1117010368419266646) (lf 1071986462277091436) (lf 129754989985965)) (node (lf 5436465223) (lf 7896161319033439420456) (lf 5436465223) (lf 5436465223)) (node (lf 1925227) (lf 13154803780) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794823) (lf 3228009) (lf 96767358402586) (lf 43432789794823)) (node (lf 1515671) (lf 6641584554839210524696) (lf 1515671) (lf 1515671)) (node (lf 118211661586583) (lf 1144052855360962684) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507191877809) (lf 135803645722704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 783712106397941788) (lf 129755660517446) (lf 1269787)) (node (lf 139101174472861) (lf 7084306414808068325404) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364451415) (lf 1117024661869101120) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905708437688) (lf 7674638242969750470664) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15100797081) (lf 963869285632622644) (lf 8191291225207982391364) (lf 15100797081)) (node (lf 8412670170696942895236) (lf 6862999530218191224862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081112293) (lf 1112503466297262088) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590881) (lf 8559982881516640485388) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1613957) (lf 3440961) (lf 129751902421006) (lf 1613957)) (node (lf 131403519221903) (lf 1135030264486920288) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845519) (lf 9298185926231953539112) (lf 16040845519) (lf 16040845519)) (node (lf 132507057873125) (lf 15973376110) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1450125) (lf 3539315) (lf 8117414153830718210074) (lf 1450125)) (node (lf 4362543145) (lf 6862999526919656341528) (lf 4362543145) (lf 4362543145)) (node (lf 8120967193) (lf 1035937877135769646) (lf 8120967193) (lf 8120967193)) (node (lf 2007267) (lf 5682227753418909384712) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 130856782774366) (lf 51129237069837)) (node (lf 8523341883) (lf 1116987276057837596) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579599) (lf 138554572865660) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114816699) (lf 8781532959386884407304) (lf 17114816699) (lf 17114816699))) (node (node (lf 6778331171) (lf 1116994971498381370) (lf 8117504250012521594950) (lf 6778331171)) (node (lf 8486466157489704943750) (lf 8412724190796216795166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 1112485874379390988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178761) (lf 7674638245168773726220) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8117450176030667472910) (lf 11208351879)) (node (lf 132503030849705) (lf 139654084452478) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948553) (lf 131953476337716) (lf 16174948553) (lf 16174948553)) (node (lf 8855504637150434525356) (lf 1071953475719815216) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147957893) (lf 3441023) (lf 8781650062872800903194) (lf 12147957893)) (node (lf 11585104751533025091634) (lf 1117002668952191000) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 8486340042399976734772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 6936615357632695353352) (lf 8389566565) (lf 8389566565))) (node (node (lf 1548445) (lf 109964250382376) (lf 8560181059691454447664) (lf 1548445)) (node (lf 35738222010417) (lf 9150422815860589019164) (lf 35738222010417) (lf 35738222010417)) (node (lf 8657838173) (lf 1135039062526099552) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180221) (lf 8707854069482969071624) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15503515811) (lf 1135014321366990912) (lf 1044943973791891526) (lf 15503515811)) (node (lf 647235) (lf 6641611585233067819048) (lf 647235) (lf 647235)) (node (lf 57731273498665) (lf 135799082319884) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326223) (lf 8781532961585907662860) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 8560289126291302236172) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 1008922877850550356) (lf 8707908158857985982556) (lf 128105521160329)) (node (lf 8634058124478226382986) (lf 8265006128515753967656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835899593) (lf 98415821193230) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171595) (lf 3342687) (lf 8707854072781503954958) (lf 1171595)) (node (lf 1482805) (lf 774706007527112728) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1117010366875762774) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773255855) (lf 999913472794427443) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429708439) (lf 1008913529116033048) (lf 108864805060676) (lf 14429708439)) (node (lf 11658630518499585720348) (lf 1144046256949018648) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139103322218701) (lf 1080987068354265146) (lf 139103322218701) (lf 139103322218701)) (node (lf 2040055) (lf 103363220307976) (lf 2040055) (lf 2040055))) (node (node (lf 14966579355) (lf 837765197531136046) (lf 8117459208518689669180) (lf 14966579355)) (node (lf 1459221259480481796) (lf 9298194926834138529820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 59930430972003) (lf 9127780360) (lf 59930430972003) (lf 59930430972003)) (node (lf 140203773386943) (lf 8190993956846249820172) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8559982882616152113166) (lf 1089541)) (node (lf 1062952877965025420) (lf 1026943869671735392) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 9298113868637915480104) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 13959299123) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105864873598986) (lf 3244397) (lf 120956614574106) (lf 9961593105864873598986)) (node (lf 1466519) (lf 1080956279746527256) (lf 1466519) (lf 1466519)) (node (lf 1108003719927611542) (lf 7822257252446690033710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132506789224625) (lf 1044957171353976926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85231410240267290920763402) (lf 864776894858919964) (lf 122059750096976) (lf 85231410240267290920763402)) (node (lf 7084401006900703232156) (lf 8412471988117571960860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105784551419033653416149022) (lf 1008923977697722454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523849851) (lf 8707655911099364409352) (lf 8523849851) (lf 8523849851))) (node (node (lf 12953297049) (lf 131954483036212) (lf 936856483223175236) (lf 12953297049)) (node (lf 12027664488512300269574) (lf 9150395795362336374814) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008067021611234) (lf 1112516660436992008) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680482238421467232) (lf 96766418878476) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 7305703364793423233038) (lf 2617319431)) (node (lf 1071961176731410598) (lf 131956697751652) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 1117024660258488360) (lf 1712209) (lf 1712209)) (node (lf 130307900350637) (lf 891811144321777712) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1712265) (lf 3449251) (lf 882790197950447642) (lf 1712265)) (node (lf 8120639513) (lf 8486313005409049673752) (lf 8120639513) (lf 8120639513)) (node (lf 8255152219) (lf 1080980470479093806) (lf 8255152219) (lf 8255152219)) (node (lf 2023651) (lf 7231754255613330292744) (lf 2023651) (lf 2023651))) (node (node (lf 1279072875734867994) (lf 1008893187278503966) (lf 130857722298476) (lf 1279072875734867994)) (node (lf 12953575611) (lf 900815593455075356) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194654) (lf 9150548947436481200212) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 8191246156226359771144) (lf 2072701) (lf 2072701))) (node (node (lf 1315106069458206724) (lf 109964250579008) (lf 8781587036667273412678) (lf 1315106069458206724)) (node (lf 128107132035271) (lf 9298167906335885885470) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643271) (lf 891789700019830796) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326217) (lf 8707655913298387664908) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 8781532962685419290638) (lf 7305658333200028598407)) (node (lf 12953460909) (lf 1144052856904466556) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 131953878990906) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 936856486645727300) (lf 1957999) (lf 1957999))) (node (node (lf 954848893111255172) (lf 3277185) (lf 103365904662576) (lf 954848893111255172)) (node (lf 855787295844221082) (lf 9150539907251877609496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 1080969475765305396) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564533) (lf 8117206978352254140424) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607389) (lf 1008898684836642856) (lf 8191291214212866113584) (lf 14832607389)) (node (lf 11806492703664705601592) (lf 131954818383900) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123710025212113) (lf 1080990369707769956) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664395965) (lf 8707863076682223829000) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486285992611741450374) (lf 117661167542358) (lf 8707854109065387671632) (lf 8486285992611741450374)) (node (lf 876635) (lf 8486285992607378423848) (lf 876635) (lf 876635)) (node (lf 1621353597059760168) (lf 16577052686) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3408153) (lf 8191246158425383026700) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 8707908114877520871436) (lf 1335429)) (node (lf 1044936279962468488) (lf 1117009265149542484) (lf 1071977666184069212) (lf 1044936279962468488)) (node (lf 14832738501) (lf 954873083440300072) (lf 14832738501) (lf 14832738501)) (node (lf 132506789159081) (lf 990876586591281178) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 147335430619140) (lf 3359079) (lf 8707863079980758712334) (lf 147335430619140)) (node (lf 1098981675520925874) (lf 7822131139562495524888) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269653364932) (lf 1035953270164340836) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372026984762365821102) (lf 1062963873282097232) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 131954482806808) (lf 127556503011396) (lf 1677910025)) (node (lf 139101174472891) (lf 7895918118056491204636) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 9298185936127558189114) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2039929) (lf 120955406614536) (lf 2039929) (lf 2039929))) (node (node (lf 14966579343) (lf 1026916381881040942) (lf 7674737355146901635140) (lf 14966579343)) (node (lf 125908377215173) (lf 6862945487022662680606) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 882780298319126536) (lf 7315726437) (lf 7315726437)) (node (lf 1148553160883421374) (lf 639588121490604044) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 106501) (lf 3359035) (lf 96766553096206) (lf 106501)) (node (lf 61026184060943) (lf 131956428857440) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 8412724196293774934056) (lf 6375989263) (lf 6375989263)) (node (lf 16040943843) (lf 14764703795) (lf 16040943843) (lf 16040943843))) (node (node (lf 1171597) (lf 3162479) (lf 10335813658) (lf 1171597)) (node (lf 1368215) (lf 109962706747416) (lf 1368215) (lf 1368215)) (node (lf 8120885333) (lf 1080966176827719726) (lf 8120885333) (lf 8120885333)) (node (lf 1085498367919390896) (lf 1071984262045827123) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590957989897410068490) (lf 963856091493089308) (lf 13959692368) (lf 85232590957989897410068490)) (node (lf 9298010295745849426076) (lf 9371702679952213475356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202833862875) (lf 1135030264822464608) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523833403) (lf 8117414143935113560072) (lf 8523833403) (lf 8523833403))) (node (node (lf 1581209) (lf 1144021519816441908) (lf 8781641078763290329156) (lf 1581209)) (node (lf 127008023060679) (lf 8412553054010376405022) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008067021611204) (lf 135798813884424) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3162371) (lf 120955675049996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 8560081961807954444302) (lf 4764852231)) (node (lf 1071961176664227982) (lf 1144039659006836836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396580942) (lf 9372062974519473537064) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091565) (lf 936845487502917680) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10109185075051814371347) (lf 3219847) (lf 8117504225823265783834) (lf 10109185075051814371347)) (node (lf 16711622837) (lf 8264979098121896673304) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 8486529190285791756334) (lf 14832853203) (lf 14832853203)) (node (lf 2056371) (lf 8190984947447971807240) (lf 2056371) (lf 2056371))) (node (node (lf 10537361549) (lf 1116999920575774750) (lf 8117450194722365145136) (lf 10537361549)) (node (lf 12819325103) (lf 9150368772665060474908) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 1080987070233313366) (lf 1843297) (lf 1843297)) (node (lf 70926889361469) (lf 8117504215927661133832) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 3154452519) (lf 1008913531800387648) (lf 8707854103567829532742) (lf 3154452519)) (node (lf 114912455598217) (lf 9298275992726942973982) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526599) (lf 990890333708189708) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 7305757406889440149516) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 8191246159524894654478) (lf 1188963496369373188)) (node (lf 16174686377) (lf 6420169582758764707864) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 1116998272247857216) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 107764153057348) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 954862087519273092) (lf 810731505138958360) (lf 120958090969136) (lf 954862087519273092)) (node (lf 1126004372998078618) (lf 9298122867041077215256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861204) (lf 9298167918430513791028) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114357) (lf 8781289765007005958152) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 131952669949963) (lf 8191345257408394657840) (lf 121508719730829)) (node (lf 12953559217) (lf 8412679153700431380508) (lf 12953559217) (lf 12953559217)) (node (lf 123709958095056) (lf 1117024664419237990) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054572732) (lf 8781695088973470040072) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 26940786663433) (lf 125357748936804) (lf 8707863116264642429008) (lf 26940786663433)) (node (lf 1679555) (lf 6862999535715749363752) (lf 1679555) (lf 1679555)) (node (lf 136904835916005) (lf 882803942785318926) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195163) (lf 891789700623810572) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p36505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46aa948c42f083e15cc8f1413b80720202084c13b027a0424948818ea6870124046534180d60f541e5533f84aa1a8a99bc20525094cce458809e820b4ccc0829336a67b1d8c0a9933b8c9248fc05052af852a0a4c01a48b1a47e1922082c4310846107c08285978ada4032082c431083e4d14063933f01864cf41fe9343268201c499c933b00720834217843108660fcc2b692111d623acc04f92830fc21f6c44a88df1176209445887d10c8e09ac04080850b2e0d1408280570242133c15385f9107a4abc2e95345886210d42b69092a68710bc218856d23b54d0621884330ada484a99fc56d22fd4cf62b68f6aa50700e41069282a67715b490753398bb20f4c1e553378862447299ac14f16ed4cce21284210ada4cc62b991c0a65f2254412532d833e1552995d3292656159c2b69214a6574ca48fd856124054ca62b485730ade47ca993d32504260b0a992c217025a0232991c04f083e12641d5532183320674161531f83c248c298ed23f0c8d4c6e44a88ba8ab7108c05545578ab610242ab4a71881610442aa4a6b8d1a1a1c20b4a65822a12d2419c71906c620ca3cec7190f3927a604c82f785220bda4eeca6b14c9258603f87e58fca23743e7495192a227a44ee8a71148925760d9852092a306cc4a889610f62257298cc5790a414c5e0299315813e1f6c46f87d100fd21e643c83faa627216c43e531180824c3e04f930d88b64c2e3f1884911054c2616f80f485ef0d8417b530786ba0e02397c7170e5d0bc6144873b069a04cc178883f907e23ac40081568c431c5c3105305813e1f74040930391a21f4a966d2cd12911cce38b82e50c361cca980c7170e654bfe46f88b4a4af1c5c92b52fd85d6495a97dc6fd15ef187457b52f9851204cc17852f785120bc24f4c9dd13d12bde38b8af6a5eb136c0c28138a5e74b9404f52f18fce216e46f885aa5df219445952e787064a3602092e701391886310928ca5db045c975c479096d4ba61c1809f25cf0e54972c7e31092218a971c86911a21fa2970c88f11ba21ea95fc097257d215642a885711d14b7e04a809708de022c06e482d91ae20b296ec8eb107d265e1a18345132d1fde3fb8298a5b721341ba52d98b521b9a958c71705d24ac296bc71725614b46144834d02661c3c16b810325a14b5638086590ef54b4e1b2869c947f28fc53287b513c927b638089ec84fb0b841ae827d07014b460c69291854e4a4440652cd92821ebc4a6483186c64b323e5c7cb10610a661438298a59f1c643a1879894d729ac3d889e4a59b0264965c2910e9e0bfa964c09504f208b2963c65f0f0109c604b8271257d4b16380877ea587184c960c46f0d854afe34782589193026414888c893db19643be49dd93da292c3d889dc93db1ebc3da89eca57b1b6c3bd52bb8e0a1dfa95cc7cb10a91fe646b87f891930d5c17b48a59192229295bc7170df64acc156872ca56b1c5c37f82df0e591fde41587f6a56716242f2482b91ca20aa419c74f0f391f363e68833054d205e42788d7102d227e475889ea5631be439652af8f9622a2956c7430dcd4aae42583748ff71d0c3bd82270efd1f263e487faa5530a4438c874f0dcd0a7e147829ea54f0d2c604c73b05df0a241774a718f6629c212dc7430f35096612c82b904b5300656484c915811e1627181428f031e143668780965f2cbc600830918114a96148874905f94a8e38e811308f212d2950c7170df62bda3c1c7010f061b6c2db498585220bda398c7170e6125c64bb8985099225c2925c34506f20a9c925884a986b1c5c61a4c1d8e3607bc2c785e28b7f307484d856d212116e62dc86cf0b7d30762b9856f2111306e60e8c170f52306a398c2e90dfa1cc26c1cd2f1b061e9c6c2529f82e2126428e529d85ce08823e3c7c711614a6e93e927f116f22dc42ec8d110b94a661708221252f0ae41c0529585ca1cca91cc04d24714a4e15388192523235c41b43cb871a0f2a947c717251b0ba4399422384460aec3cf528b916a237c4564afd8e3a1a1c20b847d0a921d3425a82bb0f3923c636686dd093d206e47881eb9192206a087c2e7052a043c0f542238e3212d436e8798843b0874156822295ef0ba43984af595ea2bdc57e84bd160d30f61758732986b0bac3984af995f230f462284bd18692be657c8c39097e30c257cc4c3099230ba57acaf315f212fc57a4af389861324579528983e616242f152878df61caa942c03f2507027c13392818fb6237c40f527f8706167401e83968f8b027c3ee87c510ba0e5a93ec59d0c8d49ee3ef9279918a222a93bc3830b4e010c1cb52758c7207340f781ed0d3949ce01d820b010149c631c8416a4df04a407a526d90c2205644a8814a4d7139437352698ee61b9a933c6a70c7219ba932c05f24c708fc05a526189d2105a409c03f1026027e047809ea4bf1ac4337525d8086496e101925980b2020292bc6f90e5d02d604880b4a4ab0ba410c525391ca232a432c8dd10c94946408924f91be1f42926c2a71052492e4758832a493017c05a52478fb2491646e87e4a48723743fe52418ffe237c3f3523f917622543f0481383ae1f744688812a47b167c32341eb8e3607ac16142fb86c61d3c17d523b88a602ea91cc423075948de0f985e89aff35fc2f78c56a46b07ac2f15233822612d2108c21504220b0a918c5810b99) (ReplayFast.packedGroup 6 0x4c8a996c45109ba15e499647c58082169c3e2406980ce01a2991c3eb26454e962e0862680d301a416153a3889e13742bc8554a74322dc323539f898201fa9cbc38b26454e5603f87d790921f5a9c9c7231a791f8e3f18849110611729c8c7630a054d6602c813aa4a70a9c365925310690b8e16c82e301e94d4e23d84eea677137c373521980821f1210bc217058520f6153885710791ffe46f87fe9ecf124c3734ead8df21df2755c7d10fb7237c3ed4ea9871e105a753c0392735318604c935285f70a4417d4c5d93be27c43d489ea9117222c462885e9177137428e48b589961412451c19326b1209e3a6879c904b1d8c32447fd8072083404f83f5a50209aa04ec03901390fbe62e8c470f5231821b5d28104d107fe1198ca681831b9c9bb8391082d01f6060842f221e030421d842f208e02fc03e410991ae228a03ec0c1086e10bc03e819f226d01f60608097086e10bc061807d029607fc0848edb029a4d6478341ff83fe47cc0a9900283ff052c0ff900102a24d4c7d541ff829605340a993948213042404b83ef06d607fa1f7c14b200e05349ac90e486d70fcc3ae836a86df212441341ff8296402c0a693928213030c1b88f6906260dc4805934f241501f606180c1085e01f476d8f6501860fd41f98f690eba4cea03ec0c1021210bc1fa836f0182042403e83f306d610bc9cb407d885e10dc03e900323fe4d3c3ae920280fb10bc03e842d07ea15e426e929103fe0dbe80380a124321f820ffc3f303fe0dae32488b511be207c45d41ff885e025c21683f50eae1d748058eab01421f4c3ed91b711be1f4492e410981860304217807d012e0fd41f9810903fe3b6c7af933d1ec907fe060809700fa10bc061810906e207fc89d80c1085e4d3c80541ff885e07fc3b1920a83ff10bc8fd410986e210bc7b48371086e10bc901805906d60dbc1b8843b086e10bc21683f507e20fbc2bc84dd2522482c8058ead1d523aac9a7803901421d5c18387e30fb21f6c3e9884911ba237c8db88630ffa1f441ca8081090a07fc28f810902c643a203ec097087210dc21783f507e648248049201033e4cf48fc807d029605349c8407d87e610bc21c9209201210dc900819f01863d9c01c809f0fc222543ed88df0fa21f6446e87fd104a4d3c1fa933d23f2025c03e88ba9d4b11e4373407d886e10e421792010af201647528ea708760fd41f8836906de0c1c1b5939f021207fc03e811d02e2071a9cfd0e702c64e429cec5950bf54e6e10692589197232c36553998096059407180fca72f1d8c89a5395a6a6437a407c89b101d4e4e9ac90e8a7234d64873538f87160f84991538d808216743e2538b8a024e26443887ca70f22d446f887c81830304886537980824d4404f47d3883e4de2060c0c1225d021646887d3010702140008082a6f708e494144b7891a4b9a060c0c1096e1d8c89444b7896e03049bd9387210610fc8f353878eba47ac21f9086a6f30e2c9bc851aa70b125c2489376a7070e2c02783b0a6f3125c248937ca5db1c7497644b781824de425b53818d5611ca9bcc7570aee106c26e9378a6ff079c12b537b819212da17cc29105f112de89384b7018210d49bf80bf26f54dfe2188435096e03043ab842702ea4c6405f907ea633137498c537da6ee105a975c71d25d54dde320863f0dcd12de06083f507e612dc9bb9129267a44ba9bdd0830ec641f29bbcffb0ec63fd225bc0c1096e4dec9bb9126a6f71d5c26e857926f305c429044b7896e449c06093778862479c3ae91ea896f449c21a841f096e420c7fd91a7018601047ad809f23e21f841b89219912a209445dc20304d512de21a80c10eba421c060875d0af2486420084050eae10b40cf80c30aaa3d747ff80391176027c0a583130fc2147c44a8479104a09a411c84b7017522ee1f983f501421f8444a88bb0c8e03043ae841f0b4e46aa060c0c122194dd62b784fea33705c428e40c1818203448cd524fa49e22d28cdd19b224d4da608e80f6a0f71e5c2ac40c1a336030483d80d7225e3eec9a78f1aa0f70fd41f991d51fe64da483d9345267a053421f8041239e43648e8919f09c64dce2bc929f883e4a7a9b8c74905f14dbe1c886e6a6db159428140c18182466c06480c323aa3fcc9a78f52a6d70e2c1ef9322a6d30fd41f991d526763fca9b3c4850a0903068cd80c1224d4d8e42487e2a337466c21a9044a337466c218819f2255221e46f8886a33710d48cd90872336030c9b18f5c896f01b425b5363817e4d8a9b2c71d096d4d8e897934f1f754d8626e8558a6bf15c4231535d8e061df29adc09926b3038c3c2519b87e6466c32488b511be4d5e43e9354a69f00e49a2519b886a420c8cd8371017e025c216934f11be207c134826b047202ec03282031eb54d562b98462a69f030c9a7535381c613a40a153518fc621244418462a69f1f6c45a83f30c923d6c7fd934d8072027a9a5c463269309ac9a3d32f11014d161f99332a5231c7438c855ca43310041fe91878e3a1c642a945bf856a1b8c2f1413988060ff42ec86ad0d39027604e87d90fb6237446f87fd0fa204e40058080820b4d1420f843508ae16fc08293450ada4a44219840507fa01c40cf80bb018e030c11c8573083e108c1fe921f202a461c7b99339250648629a2c57322491ca639486e6a52315b421792910ae6)) (q (ReplayFast.packedGroup 6 0x527ea2e86e6a93b082c92c52e5a5ca028aa00c595280141ee225907aa937159427f5499809602aaa4bc5d90c4d525631c93b0a8bf1bfca2f54938f0a051c290819510e1524621085b1256d5206a409248a91f129ca4348df891a237aa46c43f030a02daa45c0f50e1603daa44c2db053d521e21c85c50769521602085a12907027c972d2e5072d52063f3947f8fb6027aa3ec63d28f718ec373547981ea03dc385829ea8ef0ee411c85c10d3951d63ab84fe911321a444454738f8e17eaa38c4a7076d49a621284170a4218f4934546fa6761b9c31e8416a8db16c49e2546b90722242a34c38b0842105aa33c43f264d51960fc8080a8c71234a115461809e0eb29ddc63908961a949dd5439887e50e2a2fc2df0e5d51760728482a87f080ca1f9358a8b70ee49719248a8b300e4101934d0fc21f7440a930310ba04ec0418395001a047424280ff83a60a5c07cc0ff003a03e2a2bc20328ab4d34755813aa8a7003440953b38072082ca0b93b3027551460c980baa89f10842d685b5073e4cec2918655082d513627586e6a897109433594498ee63aa63b6933b1d521b9aa23c19327bd51161af8870a88750fc7535441a4ba50fe755934ca87b1f9ca1dc7db269950e60c280b2a86f11f42a484b4a86b17041dc5433835202ea3d0c3630e9e1e8296cc5af25b150c62c485e2a85f0ff4205866ea85b229441a542b8472099aa14c4790969509e35985baa7cb11049f254258c721a943375423841a02049d98394a84311442ac541f89b204f29fbc4d527ed50769b180a2a8371f640515419872a219442c54178b420e5aa0ac537112621aaa09c4210b6a19cc38183b0a823219c3ed80a2a81f1c0c3bf540d90ca1f3aa05c4210d6616c43375409807a21749eb5407809603f2a02d2450165500e269851d090a0e52a00c7570c954ffe97f93fd8eb619329fdc6e10b794fe62ec83c6a7ef15842805261889e49829fac59507594fce38385b6a7e3165424283b0a7df01ac01a53ed8eb619229f5d3b3072d4fa607b870905ba0a7a9f3c7cf10ca0eda9f2c05324c54f8e45788a0a7c3215c1e98019075d4f7e0ae93c8a7bb170425083baa7b71134038823901754f6602093d7891a0e52479c4950dcd211642288f2a7ab121407b53d387ee140a98fc15d263d4ae695c86caa7a31fcc47753cf890a14029e6c5c507714f2e029807ea793038c0a153c78072028a9e2c41f009e12641d853c380820e529e0c4a715e54efe1e99396a77b112c9ddc5d90d394e3602980b2a6e3049409582c2a673112c1e4532780a602d2992c44d00e202ea98fc0e301ed4bf604f800101694bd63a7836305f14b9e11f9248a5bf0614465800b01654a3601780f4a4eb18c411f8682a46315e426e844f0ab141ee2ec83ca95fb01c442b4af380be0eda47cc0530fb2491405a48f789420eda475c40924e92396023932691c71a3457e48df811e4a3246ec42f08b912de04784b691af0e0c9c648d1811e4b9a3e2c3830f89233e0239324919b113c83d48cb81264bd2462c713263d088e38c8222917f133c57948a38e2648c22e7c7130b9d174638985d08b971c4c2e545d38e26174a2e6c7130b990e561c1839487330e0c1cc439787060e5a393c70f0e4d1e4638887908f271c443c9478f8e221e3a1ddc385077504fe049813e826f024c09b413d812604f21dac38507690ee61c283b8816f024405b40b1812202c205cc091017102ce04880b2876f0e141db40a1811e0282051c08f0145226e0ae88a290e30a449b8485788964ce2422c8571089212646b88708fe7235c3f947ef90921fba2c3c8df0b0d20e646f8838802f237c00b481191be204206fc89b01bd201e44d8806915f239446547c191ca1f0244ec8e511c5200e4728802901323ac4044895912a23e2423c895108d223e46288f6910b231444247c391a21f0a43bc8d1115d21a64688868906f237441b47bf91ba1efa43ac8dd117d21ce46e888e8d97233c3654871919a1b2a2c3c89d0b0d0fee43b83fa907721d41fd483990e60fea41bc87107f50a9e41d82a6906b20e415347f3906e0a9a3f8c835054d037e3f980de8f831fc406f40178f82005a3e1c7c3002d1efe3df8016a49310ec0489248a56f01241d652b38e2e4bf22adc0950ab509fe13f92de94cb11fc532425b8e32096a950c5ff256d4a5638d92b28f0b02643c24c3d8e2e30f2943c717250d4a2638b9294a4771c6c9444145813205120a0c0990281051e04c8146829302640a443cf871a0f3a1e3c38d078d48de04b923a8177025c05d47998e321e6217fc29105fd0bf614882fc8f431c643d0479b8e321e6a0a1c0990285120e1c7848281570254055472d8e2e1cb2395c7170e550eae1c583aa8f3f1c643cf45e58e36179291ac71b246d17a638d85e8a4671c6c91a45e38e36178a2f3c71b0bcd0f361c683cc87930e341e445938722164a1d4c38b07510ec61c583b0875f0e2c1d743ad87160eb20e6c29303991b6638e923289671c7425944bb8e3a12ea25ac71d096912e638e84b88b7f1b642df46198c324a8291cc38b24714ee6242851ca76f230c449c8c511254ed639185faa767216c3e853b18896105a99dc4e126754ebe3a187010b561b9a451c09711454eb61fe84090a39231e44a88c6a75716ac2d986e6a7530e2c1f583aca74f1e2c34153238716) (q (ReplayFast.packedGroup 6 0x6ac2aa44618ae61182affc04d076157f6981887f08c557ee02b87cc9923326c2668c90abf3070407c53b1871a4ec2afbc053086a4e343f295d8abeb20a414c55f38b02494aaf8c071089a0f229fcc44b27f157be0899364aa73014c21a953900fd4c560298039262957b620f83b0abd7187c10e55e9883e579e02483b0abcb10ec57955e3886a116a042c0850fb9578627193deabbf06149c655dd82fa03e2ad0c5130e061deaa9ac54706ce1e7aa7ad4f50b42169c85154f5a0ea167c8394c6d884e05fc0554b45a6ca53d425a4b438e1e0b5c08187f2968312d457a430596860c145a0830316890c165a18305061231b2639c0532a6a0202635c56708b52d0e5a18c6b061e31ca63dd5a11f9931c60bb833c90a321446408c71060631ea428c85118e60c2c6364851860e0c4463541eb83d62142aedc1710932013c07e55d9807a01faaebc041013d575621a80b492c310d402989610169501e1478295280d574e1028c4aa537384c7038d91253637faae8c87b08b9573e2d3859f1fd54b7e9219245087e4b7aae6c59d072d572e2d4933aab93014c02f8ed8a5cb010497255c780be558aae2c115006934e62ef83ce9a6f1044204871b0e321a8a575c5a7203d02c602980b091db2274476420f868a098c0ef820e95d32ba469b8aeb09862bba69bc4c7098a34f2574cd3715d2133c69c524b84c6077c92555c38b3e308aae0c04700960372adfd1af030a41b2adec5672b7710c423055b9886a1172adbd31308b9535637694d4ab6b1f2c47455b380824ba2ad8c43520ad56be20884092b5b1c6c38c8698ab5700ecad4c0530101569e0a680a0ab4b01cc1e55423807a508a6b0c40d08260adc03b92ae963b2c9c58d830b1639355e92088ca95eb2bd445f8d539aa613142608d589aa7355c2658d60917f133445f84c71aa5568e034808c9a8b309c6a285f31a9956862538fd2ab3f1f6404f559d8c6210cc41b5405a80a1f6229dc181094214eaacdc1810aa9566693d8500ab2f123427f559590fa5632ac9c4d5086220e2ac8d30b2af5563e3ee87db10ba21f41ca845b090a157c28f452580be0ee228fc51f08021492ac6c56d08b5562e3c58538916322c4051558989d2065c2aa558791161412ac2c39511161402096c12d2b070a6c07a558180b20edaabfc56d091a116cabed313072955ee02080a2841f0b3c10755798c8608c240bd38908bd19d63cf879905561b34397466d8cda100c33a474789d205121bcc035255e07b4161420f841e205c1bc47458e8a1d1c20b557787b601ac83d55758716107c20b5573884e05d428e47318c321cc41d75509807e167ca84521987064862ab8c7370f1d55be37882d106220a62ab6c7a706920ddaab5c6cd0da2150425a82bb0f3955a6344879e9a970d1c1bb4d4794d61e6a6a1c419256d30966a18c29184a17b46114d439a8e17cc2f88d429a8f352c2f78d46aacf10c4970c45925c214d294dd27f25362174ab2c3f310fe1172ab1c43508ba220c05a55618c7219c2aafc7430f39557600c83caaab71ac4aacc41d08e54db626a936caaaf13742278416aaab00fc04f55538d52114c34e555187e6191aaa7c43308b95536aa593cc90db17dc3e3886caa97544c46e55498ae21162538c40b14e2154c1b3879aa99f533c9e45547882219baaa2c16309c61472aa1c4110a395506025817b015554fe441845aaa7b1274479553b82ca4f22a9cd51508b554de2718146aa6b50143e743fb87f654ce93c84feaa6305740cb93c8aa5f1c5c312547b8cea19bc3a2947aaa5b1f0c3ee552b8b625092a94c4110cd5548e3ed952310fa116aa93c63d0c76125ca92c4910dcd548e02c87d90fba2194981807f098a0edaa90d40510f5547621a951d08b5220e3f78882aa3f06042ac551d90f649149c6551b90f61162a8cc03b293a545e46e95158fae220a00bc0170f831f043f854fda9fa0ee2a89c86910fd5446323950fa70e2372a86d31b11021172a85c0392a13191ca83d23f013d541601c950391ba5406985809ea9ff136441c5421833e5082a7ec5ef24b153ee13380b729f3491440e54f7871a162c2c48035079a0f2c2248a64a9b70e34a6d54f588920f2aa79c025011953c601e93d698c318e434f41a3834631829f4c04d27d153be384829ea9db0e5c4308863102a1f5c0eb94eb801a0202a74c3eb2471494692881d6a4db49b40eb54e78fae0202a72c4e709ca532246dc83d11b5538e0f681cca9c3010c2d38398a9bf017c21d80b2a9bb21a441d5369807a0e5403f848526d14fa607193e9273152461f09490a9b7112c9be54d9847e02daa6bc1472942050a931c44124c553561668726a9a70afc12b54d18a42147438187450dcd0d8e3a783630f35533e1b08146a99b22743b354cb89da13aca64c5ad0b6a1b9aa63c1ef0b1e0732a62c5a7042d530e1ea9396a98306049e454bf852e074a10bc6310c8d084e1098216a97b10f441b54bb89da0d7c17c54b984a2094c16154b7892651f2a5ac47f26c952ce1318be4a96305a40718146a7cf10dc25393e6a95f114420b54ad8fa21f6c9e3406f81ca12b4241406d80da01bc16153cd88724f32a55d47d082d237e1c288dea4c34ddc9305495871a5252a54c0750585491e05992470145529e21287730936148aa52c63924c3026493054a38a46051ca50c36110e1) (ReplayFast.packedGroup 6 0x44c257964cada7522c24f56d190b24f5ab65d6cb01ae01041c18091051a0a2cb67cd9300a61efcacf56cd808e038c094815d01aa023407a82db04355b2e02096bf1c6d5b260238129263d54b6146828b008254b4abd52d3a5a61a62b63c5890c0648cab62d3712b055b0e26e96c18af21472b5fc4352afd07661458287007e07629dcd3c3277255ea2adc04d0ab54ade1ea92b69a870f7c6a156bd89c25322b5dc0592bb15ae62179612ad6f138c0b58522ad6b0584179819502814b960cb84e902c2050a971c5a125c9499602f843b25c64992b59c23f25095ac6175872ead5f21f4b5556ad845a5092b55c4352b195aa6020957ead4f112420b56a5a73e0edaa31c03d28c5039e0738034ad47142c20b56a189965862a04d4090fb95a7e24295b2a6df0e3c9b75381888e4e0293fc20d13fa49faa51c42702f6038c27194a32a755a7601e957ea6d305940719368ad370fc422d569980765a4e1019656ad1f1bf4395567794961f3a9bec00d03ad14261c584910a124df2acac69d0d360d9c32095718a8e1e729d4c04f275154c62749530aadf10849c1556da60621fcac654e780b223b2a5ec3dd2ab551c621083dd0b620eb2a22c0590fb2219447652db886a053c9e387db2b294afe02483d5075549b61058a5f807658fa52dd26d072d2966101963e94ab216c9eb4a378302578250cc43f016527f6a73886293c30f749cb49cb88f212ca4dac4d52979267e02783aa932f0f74a30498f8b2a4f12422c32528891a861a7873f05de21143c7469b8d42102c34d497b885202aa48cc0e3028123b621b9470919316ec21085b68d2f1e7c419835d06791a4e3498697082d1fde39b88552ad91da639d876884ff1bdc14c427ba5ba302213ac1030fee048a107c98f04f60254118827b041e296446489e11232296c3d891090dd609d420a84050c8619ac476899f04c609fa476c09704b24afc33b8a5f06921cdcab888ed0ecd246613d80950462197c52a420f84f6006c014945f2d1e083c959833501e9083e46489e128be26d4163827504f6026404a809714b62954b46897b0462083c3958c3d26021b3437e8919055a0aac50c82ff04aa55bc4cb899f1056098c96d420f92f6025400d8023012e17ac30d86a50d62096406e899f00f2023410781c10f6628da464c27b012a2324b498a5905ca1cbc37e822d003600a419580fc92871ebc27d88e78ed25a0447348c9a8be5a4c52c4275860209d44f081b9119207140df8943139628dc48c8309136a517c4fe4275860209ecb3b89b528be09d452c969912f559de1819676ad330254180823314aa197c52d83070f62272c8848a2304c6267a13dc27b14a95a5e1af825484ff09fc4bd49fd899e296213fc27f13f95a563798298ad2707140df8a37099e2462b48c2d30dd60c1c39d837710ab21543b3568f812a08b2b46c61d251d5a2e16c96898e0a0a7ab43c2e524ad59de18889cb2cee296ab42c723203d5a0e37c872aad0320b414c4a238132288ab3fc73b25ed59f61b2879eacf70d7c17f567986be1a7ab3bc099064a4a92b3ac769113b227446a564988825922b39c883291952b62bc81c6933300e402994ad010124be4cc81b9125d41ee1eb907aace3016c02e87f2acdf06a40dd855885bf0b7c37f829e949710eca3b48198662148a123c7f31032091a13ac415080a025416d822d046a0a7c13a87090e0a19aa41dc83b149613f450a566d88261014b35c57d0a39288e1af898492ab1de4338483b907613e427d8a22907724f427b894c8a5b217441d45298a5214b44aa53cd871a0e3caf743c182320f04975530785ca4c1a971d2e3279959a615d84b4a76f1a149db8534912f1fbc44b566784ce0b3c134566582a60282b31c09f0fb621f4aa747778eee1b9ab2dc4dd088a596ab30c20304cd57ee02a95fa813b023c04e565f80e200d2b2ec5210a3a105c3bb877109264dbab2dc5770ab159669f2823f29f1577e21f95dea9f353e413342e785ce0862b2bc0592c7a2372b2ac1cd006958ce03888812c66231c1fb867eac93592405a565380be4f329c4d3890a0559460c0811d038d593e1ae84510f3d1e1607193df09d61e14b26d48b093e03dab25c7230ade34f2b24c7ed118e1a0ab23c027183a0f2aa4ec03b2939591621c9612ac87110c1ec964180d60f2ab1fc43500a61174b1ed5150101496602c9259281a4f32b1dc07120f558e60b381a2ac6f038409380faac6b49ec0505633889a220443d88c710e614e429a8181094202ec1e782390b821a12b18c1b3017556ee2b195ba820b11740828462ac5f0dfc360562d886610c48e355478802551ab15c049075d22c63b18631116158a6144834d1079589e0f085810b9d58961968780ac47114c03885df079553f601e887d10f621fc42d8865260653f41cb56218866117a579c43b15e5587e31c84252aae209c20b561d91de1e42ae6d5b72b9951de02f924510ca51dc05a561b80b2129ca0a83b6ac3300f41ca561787c24adaacdc41907a20ea29f1d3e311452bce432924500be2bcc05984a12b35585602993b28ca3109420886510a45584e02c83b8ac23080c04053b982964ee2445c395111613fab07c1170969583620c83d10755582e281941da83a2232b04d5990145581e0a784b6ac0b566405054a9807254e2039c0732951580e21183aaac03)))) (q (q (ReplayFast.packedGroup 6 0x53c4cc57838082027c3ee885d2f055e2e2469134af1306040e35787ae862162bc2c7db10b64ee2bc1d4f120915e0603883c8aeff12347b9577d8e221c4c33f416b89c605ac29056a580b25a92b7cc1692df15d5ebbe975722095d8ebb184b481ff003407f577daefa44ecbabc7c52ead3a162bc9776824f12cc3688479024e3a140b7829e810b080c0429554a73f0c5c02c939eaefb5594bab8041013e56cc9bc87dd0ae6132c98180c31f06080c041577b84724a12bbcc4310ace4c4293ec63124f95bd60b196f4aeef05c428f5775841a49622f3c1f30bcd52fea5f80faaecb10ccbb2577388663862bb8c17101f15dbe46e930b2aa95d5e05f9756ab0f1234ac394f0aedb15e426e88ccaeaf5d5c7de576b82da03d2bb4c451033e02eabb3c68f0d2a1892bb2c6310d015d8e23c80f6aeaf02fcbab551b8866546a476d5bd2a2623b2bb0d38708b15d7e38e87190aad5d763b1864caeb717142fb5759aafe3efababd5651f895d562b98d3aaea71d8c0a88502aea34cb47e0574f86fa071aba6c0c31da15d2e43f95bcae934e1c326574786b20e02b40d68110815d161cb88b70c955d0e43294e6ae831d5c28f573f88f21b6407a573d8e0e127aa75c631087220da52dc03d24ee169c101886314b61f5ca75573b86ba1e7ab9cc2390d355cdeabf916aae6b17841e75733891a15b4b6d573191ba5cbe43e885b2c3221fc981887b10ca10bcac084c12d755cb642d94f0ae5700f4217957eae530fb46115727a9d6074ab8ac0932e295c962b68462ae471d8cb90c6310c915c7e3ca8754ae3b1a541e748d9914a2362b8dc8af11422312b8cc85b2c315c5e3c386a2ae2b1364ace54d38576534ab7fc5a72dfd5c4e14a828f01f55c46021957eae1f1174b86d34704cd049e023812701c203da9e8c8dd26274c4c749478fa7a21e3ab85d57f20215c26af08fb0ae0f57847d155b7ab6e49dab82c167028d5c0e93b842f2b6d5c0609380e10235559693b80430b4e2174ab28e44adff18c4722435f86be095a9edc18127b506960d2825326495b9e22696e6a947076401a4819a732059421384e31c3e2064a5156fd84a6069491b56fbab3a21eab7cc4e30a455bde071816501ed5bd627181448543024c15056f38b4e191ab78d4d1082d5bbe0b28918a763109c9d856ed90ea22ca920c639248152c627194b0add713640a7850286830dfc1a056e98802104433856e78e361c7403883ceadcb109433686510ce55b8e23c849eaa0310cc2304f0b89b21354785546f886610c49094e438ac615c47bd4e2d885e10c47ab4e21844e1de43364e198082211ea80845c8ecb1c6c1e746c5844e064218dc42528dd0c66212866b0822146a18bc4392b010a96217805929f90a8626d8836827b136426a90e0826f0a541488146815f02bc6f980c91c865b9c71b8041013e1f8442396e3026e38b444d8318826f010404f828d0fb2490c3f088472dc613c405782a50d920a843628289050e190c7108e2d06360c5c1b8876511c2202444d8e19027a04dc26d818e9c43010404f96e3084a052c98c8e2d029a226cb728e20adcf031c7124e43adc61de42128041013e05dc98c8e371c865b96218958eadbb5b7434f56e39c7e5b8624695b2adbf1ac433556dd8f0e14e2a26c4852c09388e276944c86330a24143875706360c640a683711c455b6e1ca96cfa626118ab65c4312afd5a4620084110ce55a2e43e95baac6f10ccb54530da61a028ab13c3ed0795586e19c816105fd580e36686db0b7554be38d952ea483176492055ff8b425b32aa9c4250ef205dc98c53a7887a4e9aa7bd3132b7512be08a84ae94b7010c52d47f78f4e1fda3c2c15d0f09492e167924a8daf1b5ca7b4697a59e1a5a97ec43525f955063d89690a7d310dcb0d53c1a7d225529d0c4332a914cf6047933c9077052c41d535b88764f0245fc11d117d04b6023812c9ac30ad46b05241849e554a749c043282d161e01d941687130e242c340df851a037a742c0472c6d149621d85248bdf17bcb134d39889634e2462c5ef118939169d083969c6311440d283650175387e21395409b130ca4b454a65809a580a4aac4232bfd239608992ea83b31c7453240af80820e0c048828d05165b3c05788e51c8902be057804107060244146828b050e0354b6d84250ef2076404f87e10fb21f6c40a88c70f7e21f402f8e312aee0f6c72684411c4a08fc4aa81d30cd607e431786270b821a024aac6b12a9e38da0ecc59503b123962d081d887b3490409f41d980820762142d4c108b906462128954815f01041c18091051a0a2c04f87d90f7e2394020809f03224d6c7188425015e386404c84e3292a39343ed887d2a9e5b720c8c0af2d9601041c18091051a0a2c6c48e1f013e1f643ed87bf10fa014402f80531d0a36c40c883d92b723a4a0c8c38d07260a140c853b189c64ec2b6ec0d71c6d53069898396a6b702bc020838301220a34145805f08761f0ca9687e9029602cc0c0935b1c3139460a594c0815f02bc0a68e2c815f0e0c048828d051254b4abd80530fb21f6c921887d026e02bc6c980d71c6e118472856dbad9638fab6cc4e302c61482b6bc35904b95b563bc96b683b3027c3f0881503b15b361cb964da626553a472c0531b250646023815d02521e1404681950322011c0718099006a079447296cc895f) (ReplayFast.packedGroup 6 0x528ebc0964729450026004800f2b395fd62ca8485075d5c1607182f52e095fce2c685e2aa1f543cb9055118b2a5442bf8c0392cc5572e2d795caaa2318c4a884ea18842013c2d886b30762125475057ef88420e2c0be8779272e12649e2944f2fd7102429157e1ab265a2a9cad39510c55f760fc8624afb74e849c397c0ad7b137cb5e55f9abf2539abe7c5b107515eae21c84a729ce1e2cbcdc86b112614d292cc03b04164962bc4c38509aa5376a6e94e6ac8b1d6cbdc486d8b8a082c2cf886d2c895e0ea73901cad83025c0328e2f2c9b0e2c02492aeabff15cc6b555f990d25d2aac7c03f108d54be36e877c8227044c25c552da70e085aa94c5f710ef21dc43f5523808657fa763d64d24ed37266e48dc50585328e21984312035327e64f8be70be2328a762cec51d8e0b0a3bbc4cd1a991dc63b88776aa3f124c07280f69a9335346a485f1184d466e212919aa9431c1c24f86e10b75527e1ca947b890a3a72a0ec7872a3d482620d8e0d0aee1f6442c93b89d5b0354bee80df0f8a58547924e43885e116a1bcc37903e20b0a12fc283055a097a18cc14f25bd037e06f979b0631037e06a80de9c1b11142bb97aa81bf036c06f425f8556097a098c43b2d49037e06f8131042b5e2cad9413181be0c640988214877b390c7b5856b1ee5085602097e081bf0104a4180df1d5a1acc020839310e248248878e0d0fba21741ca8485042a0ef2706c041269a028c0a68f06877b1acca9781711c1a189431683e50bae0efc1de8e39274a104c208944aa74b1094a5385230eda527a904c0df06321094ad984851d3a10d498895b300825de42658573262e3dea756c4250d66089c0be87792dd25a7c291431981aa0c648264ea1844e19b43ba947a9d3b13740b896c09c4301040a9941d0ebe4db2438c425296257841b08e2105f221c431e866a8633036c06f90470082027c3ee885d072e1654ad9848d07260c641f28e9d1dee41f421795229d3b12143598e0d042a18b2706c6b302e2109474e812b256654a4a504319863256cc2468e0c9d3b517c07c4e0daf063bda18cc041013e1f7442e83970b2a56cc24286b30632085610a8e0c9d0b10442914e0d82e2388421282732a8e19b428e96892bf10c66020809f0fba21741cb85950d6605c4bbc95b3090a383409583190af2412a18cd52f084a0c62706c1710d66010404f87dd10ba0e5c2ca8e212ef256cc24280f905be189431683bf0bb22bd42af857926221bd621990a086330c649d6851d24ae104c20884dd0c4a38342eb944a8c6f16549d240df81aa037a09ac7c51e49037e3e280df21463df409880db240904c6ad98041262e10d4be740df81b65f743e280df2f323d9206fc7c500820e0c0479317269a014c3ee87db2b664c0c42e887d2b5204c4a9680df1d0a1f7442e83970b2a07e424287db10fa1f64432811d02e203e426684cb0982578caf291d528be189431683bf1705037ead98041269a1f7442e83970dea4c5c98195a905aa1f6492280530f8a0e0c04786ad2f2e4824750844103fa073c2cd932701661efc121810308ee0a9c3f880df115e04d431b8836826301049a687dd10ba4c5cad987db10fa1f1474e81311d0b53c426595e323ed04c6242811d029603e402087dd10ba0e5c98195a90fb621f43ec924500a61f141c18ead026210d4af1958f0166157c11acd892f1104c6922809b011e073c3df8131016610fc8ff823506623a12756c0410fba21741cb87db10fa4c0c3ec87c50706023c0a585952b5207e42428865248a014c26584c12bc657948ea81cf0f7e04c405980b12fb6110411c837f1d5a4822098c18102625faa74ec041262e4d343ee93032b520b5442e83970fb24914ad980530f8a0e0c04786ad2f2e48247508e9d088207f40e7932701661efc121810308ee04c43e057eda0a2540482957ebabc2439245dc57711755fa607197e782ba03d2bf2c32301f95f8e1ed83c8ad9f5b3c1cb57e1ad7e3c7abefc85d10fe56e2beec7c5209d5f6e02980b1010208e40fc8282afb321ec23057d790fe1182beaca372179562e22084db030a562ab72c7792dc95f2ebe593872a015ce62e09738afa70d7434f56f9897a5792a3bc43b089e51da125c24b2df1059e0b393c8adf3093416154a1a4ae1cbc37e85229e235784a5894a12df1068e0d18f10afa30c5c43287d8af9f132c9884e4582a6053486f459d8c62167472257cd89de105a152c2a511b95f2e3ae9720af935d9446388812a9d5e1ebc394f0ae8b169cba257c790fa5402be2c56b08b1541ea83864ca63b4d34318931caf8717649fc95a50d324b4c25a86dd0f395f063ad9720a63b169c98e57bf80d60f326dbcdb71b6a0b0abdec07309620f3abcdc0412f2e5e6abddc57d08361482bdcc6310c895ede3ae864caf6b1c6434d57b389aa13fabd8c29b05855beeb7d954e803f00bc00f80fc9d5b112c2ec81390c4a1a7420886411d5a148abd7c28f05220cdabd6c3f709fd525e1eb9496af57137457957a9a9ce424abd3d4e721155e962b99378a9071654a4157a3877e2bd2bd0c3f30c915e7e020839710c65e769b1934caa0f0104a83579b81b644e2bccc0412f2f027c3ed887d2b715e56047886110b2218c98d883726c6192c27a80a2af2721949ad557daafa1172bc8c7e910d24d6abc7d6e11ebd22c60a988b0af1b)) (q (ReplayFast.packedGroup 6 0xd0caa048bf917e354a9e0c165278149d62209274aae715e4ab9570185ca610aa67c0e3299d01be272806eacbb0684bb654b580ce5c0274fc6fd2dc5150e08b8542822b0454a5a4511935e3a7a0bec17d2cb914262888508a89f0e2ca2753b7887a4edab19c43d2c65534620894d0b16b1d2c20b58b38fce62c63ed9554b15f12549d54c6b90f631aaa0ac18509b6159ca0a531f89c6013c24c95e1253e06bc98f557389ba55cab7cc8652df162b62959110a8b71a7c34c82390b82516ac31c43530c553ae1c294eab1571f6c43e9724ad5f1f6cb574817902e1402c54c0412a0521de10288dd0b3e21dcbad5313a6261172c53c043314b1684b67561180765842bfdc5a92ff5628e026982cb143177cc1d589f901a0632ad5c2032b55627611f9562b1371174a8a93caa4a300ec92895a8b13300f492e87d10f9e4c0c42d886510fe0e54ac084bd08b5625e42b80193059625637085b6b1274b4c12a58918d324b4c413572da7ca5cb43f3588fa876219ac46c04f3059622e478940eb11308fc99b440b881619aac0dc6313035621e943968f270562161ee9380b1071264c40c04f2c1961fe1eb9380a9b31104a6c587d878e61eead294288a87150ca144c85990a323425f8c86b0f34fd407d5877a8be03d2c3ac7231a9961ce3c38534b0e31c8c2b787b68873171431884390d0161be26c856130db0614a0a586ba18245840c29054b0d31a3cc33c3650f354af638092bd0b7909be137937eb0cb360cc328d878f56361ac32c7a31a61361e3d88d868dcb0adc37284b495d7168457554f9a9f202d23c2c0470f09206624c88188d231a440f997f2ae0b13b4b82584ba56e0f5403586d730955f9699d93a4ad6f5f94b5b58638ace116ca89935ab0c316544aa585f92aa156c3328522b0bb2554335985b890a51d2c2cc5df27e5615e22786c30d396156bab80dcad4f13a404c838d2d4d4dce26e937298db08ac636549984565262c29d24524c56146a939574b09f4cbc134584d803201d4a1883aca70b4e14bf353cf8fbe013c93c93cf2c19612e95b93f3257d5c762a4971cb09310ccac642efa5ba0bbac23c0a71679163e0f7858f0bc95f960be80e32fca52c2a0ac43f094e5054af24127824e12e2c22c29902ae201c41758438c221cb2c20c2e50df61cbac1fc611250d5c6e38985812e3560f637286d3093d60ee31d8592a9fb53f422e5839a9924adac0dc75b26655f9e1c5841f2aad5c4e93195999106118a2a2c5450a7e105aaa8c14f0145552e0a680a29433014c50c53f58dfa1cba72bd54b2d7137c672b803f135e1f14bcb8dff1c1e37c46c897f12aaa211ca818e150fc21f6c701931b10fa0f4c42b9551020a00649fa4df1935e00fcbcb87c51be237fa72bc9af1c1700fca8483f3108d37c614a828f2bb6382c027803f0252395cb8980f51be212140a584d92b315dae038844d0795395e0238e56ab33028c2b695989caf0a3c14a81292fcd26be72b89af1c5d5ca621a9326a4df011c9374e579cae501ca828e57280e521472355058bd6031c06f5407819e3712744c11d051e0a54025976a9caf541472489af2e52010ca039807108e540cbcb8433086260ec11c8e573072383cc1b8eb69caf606c7448e571b4e5da40289454b0773654b2f8e26b0734eec70a8ebb306f067c9925407ae520ad4159816d280e02fc12a8485072a217443f845d2a9e10d42178e151c1e4eecc0d57298bd61b8c36985bb056a0aa42f5822108ae1684b94820b040a366ac1ac20d2c7d60c6aa7888327c9606e6d38e572c7e380ab2fc20325090a4e04b8293052a0e34b2f5505808e5412bfec1632ff9604631c84252aad5c4e0949712aa0b26bc36986e5051e0a5409480f52e2605c424f5317818a5d5a982d811016926be72498310842013cc0d9835305a54142d8838b056a0adc0568077255e083c1d892eb019e365415982a91b9200ec029828f013e4c5c98287db03a221f44d784c52bc560d6723804f303660c46ca80530416515421a8d9500a649cc981887f2a0a033c14782952bb656346ef55059b2a014cc1a9807269a1f7498192731c8e60b4a8258359b2a02b415a82b7302e01dcc16926d1c8d60ce050814b24dd60c6c0d982f056a0acc15482b701963722c17c03f2f2d606ec17981b1be960b6210982cb037013c1c58293052a025cb26803500a201c4c1895052ede369aa82d4552a0a395ec0d8e56b0630ad415982a9056e02fc6e4582f818e37d2c16c5b107a60eb2c15c291052a064c0b08140aef7080cbbd582984064d62a26c4d92899593604b964cb04f237470152fd90fa21ec3ed924525f96096ab180012f2d608e727823f1be960869a38462b03f10842d8866a87e30fc4ac2581d840636f2c0dc2031b4d33c6188830719e1606624c98028a0b0fdc2825435a86a1a6a022c0950089605e04a838b009a4abac0ac039108d011602293eeb027013c24c9712b023491443d958cb01f00f4b5f580d898a116ac05c04f00695f3e21083d32f9d60262129494b00f0ad415982a9056e3722c02c24f08a618e4354869ca7df0a4c14a838d27dd600e0bd9406ac9b0194b265801845625eabffc88126a95ff62718136af0303dc16e80fcacab01c4226838d012e5e041e581d90bba5952bfdc5af06355fe691f8216a94701c4226838d012e528abfbc20b0105) (q (ReplayFast.packedGroup 6 0x598402982b30dbe1e6c15a82a9056e207c40e92ff248a4f9405880b51d8a3b2c0c083f3087e4fb4634cebb2cb63ad2632c3c1014a36446328369189a03441348dc12876207a632ce17014a0f0415986df0f360ad412e8c4d08e2550a631ce471bea0f04b218e33014a313415986df07821e6c35882b504ba49243f6932f04d211c4066823118d231943d68e52989b608c7134c3b999e318c669865b0bda33321a4c34907811cf611f844129f10d2615a82a901ae086205bc4330c6222cc43a977d117a0dbc922823f24ea498c05b82692cce0d2400485312ce21cf4b0e4737886618c4bbe9245047e49d493180b704d2599c39b8349001214c4b38961c98074d440504295851e0a549374be78ada630a357c6311c9d0f060528d1f0d7d02966e48e49014a033c35740a59b36391c3578d2d1b8a366c71382a9056a088437186d305220a3c6d085b72b860294c0b80511b2a0f042cf927317ce300c60787d10faa029c97f932f166e193413583090eae0da419d910e8783605c4aa83c100a2368436982a9017e1cb493696c11876313493984c32bf9029615482b50442368436986e30b6e570c04a83e70b3e0e345f380a5255e0a4c028929b1b2a00ec93f963f1ced371606886ae9a5b032c3574d1f8c8634b2357cdc50d5e347cb1ecdf11c71390632385951a851abe06b86a70d5e366cb1e8e4905520ad411098071b2a0aa4369872d1c8e08347298dc5269a1ff43f0931b0c9a4ff43d887b31c8215f462258078b3e391ab60c59f1c1d58f63578e269a3f347c746c0c71c4d37fe21888469a3f347c6e4c6430d4e34b64d78e389a3f09846cd8e4901925d5cb6086e30da616dc68f82a9056a09841108da10462167c5f34d1f84c25d5c6da8de51d3639ec9a687db10fa2374746804f052531466268c3f18a21ea43504d018dbe1b4c15982a905220a3c180875d07021df46968d010606347a6d0c203056a0acc15482b7040a36da6cdc6a50d5614446e495650d5a1a9435598071b4237246ca86ad017e366c7448e171bfe605c0289355040600ecb1e4e89886a11746fcc87f260656aa6cdcdf91b3600ec7448c36ac771b941e74dc98d5638e26d0cda11c7237146ca934d0fb621f4c0a843526aa385a6d0d7571b9258ec1e98da11ba239dc73f935526164d326e4ce39056a0acc15482b71b9236549a687db10fa23749aa8e90b00f032cabb86ab008e38e4c0380c330661f6c43e95b9304d64662b99108b0670a3c14a9832ae831f84c82931b090a5d04326591790ae00641e993f9080619041d583ad08f24eaac06c35102061f329e5c053086a1f44433887d279660341db54ab8b6a52aac8ac549104d644e68c813317a9641602092f30731509e3aa936e8b7b509c2de48c98b7623241d5589b86ba1e725bccb79171613dc5cd4fdb9fb61d6c7eb4b518eb62d4261bc43531352ccebab916489f313e4c8284fb09ee2cca27ccc37188e13e459e5905b20a2cd2202c4050826148ac88ced304163f52c87c0412e6564362b785612039642e21083b0a5f30d3497c4769861a1da2c84c6172569641e214866aafd70ff4bf54f3f880a104c28e4f099e123b740a68f3eb20b30c427e8c46b2070c34c7c590187fa10042ac58ffa22a44442b5910eb1f763ec4a4573580ea112cb9a58fda0f2037c7cf58fb927a13244a058f98f5e4452c7bc93d129212fc49f58f587fe103428e4e8588063a12c79c3fd079535fe09483ec9af71e8c6244c09981235fc6bd58f186ae0be2c77c039261d07a6318933c81df0efc9b240e781de039a0f2c1e903c963b60c2951c91ef23dcac4551391ba544caf2478582521e12c75c68f04ad63a63208416b1cf00fc98758e580865afac71c485310122d626c88b52dd563862b7875b2dd54db63ad936caa5b54b4aa758df845e156ac6ed4c92789636e01d820b31a156760c2959cb1b3060450c520989ba4822c6bd2d32abd516e02f843b28b55c9e39592870df219aaaa1ccc319ab332c3d68cd483cb079401a427f861209faa66c74b0f310fc624683f12afd4a4e3539558a4e34a4c12248d5812e114c93848218806550a0edc6ed29aa533446a41d58076207c410881126065c9a002c1db000a0752be6d7cd2302080c7b657cd840a082c7985789893a2552ba2c58b039935de37086db09dd314e02197448b2310dcbc440338066073437086db0b225f32604cc09189617b46294c098be617c46bb43c583b200d41e28119097105e60bc8c08b1ab0ae41558218b1a30614639527f807a49faa55c38b29ca52aa32bd4e50cae51a2a4cc8d10fb65264c6858d3a9be220c72158d190fa390aa08c03928221492c67c639089e51a2c66c69f0d3207cc2f258cb88424afac64c04f29920eb2acec5672a39546eace951ab18f1024a2758c582e2513c9e258c3aa5a5882c60d3772fcd62fe57998bd8822292ac5dc57731731114239576d8bae60eaa4cd6f90fb1361e27684eb27553026214949894a356a43e8885b0b0d28ce2aa855709ce61a2513c2db2d1127d61a68c0892c7282426389f48a571eac62b45298a522944513853312ad14a62948a330a56258a6c1d76d1b06361c699584b8092612ac5bc48509fd496e01d925ab0731084c1c586580920f54035808cb087080c1028f40aedb1e1cc32554185a2352aa4bc6ab292d4ec604c93b09aa7) (ReplayFast.packedGroup 6 0x543693388d49117123444554ed8b2a22e2669ccd30731531627087450a454c3e21a930ea68b4d1498754bb9ada35bc3d88d28a7df159c98746d7883e4afc2488497256e01ac1ea80490812104c270935d27de1b5c373549b8fb64d5aa41d2872d1e57b2a39c87d2b79501e9228631106e003c93153f789a65eea9b0d33b2de14d7638e871b078d4c76b5e9690a537534c25a527f8d62110c1eb9558a4fb107c26f84e127560ea424b840908224cec2eb8593004e0f2a92fd651016532be3549560995b4cec24893772ae9320620e925e8cc71954331841698ff32b464087a318fd32b63d587a71955320e6578c830f6232b2937c04f083e1264b5b526789be104c20497fa9d975394c674ec9807a0a123b7c76f0eea4dba762c4d50eb6526a761c03d29d905fe0bf96e49d831d149ae4ebb85720aac11040ab884e02aa75cc0410ef2520c335454b8a96583a75bc34d25ee063440788429d6b0dc413446858f164e9c34283f70b8214d425097be9d3710641d446cb8c72107435397268b071bbc39c85830d953a3642f885d24f221fcb4d84fe9cfb08a44bd4e7b800254826f4c44f10b262f46f44e778c62542273ac7870d3d023603583db0119393e07194d69c8f10046c383ac9c83064c0ae94472976246270bc3ed2c45385623e854909dd384ea6f888311b9380e39d92f885c30b840f382189be31114234841687b30614aef84db07b137a642c885d15e621fc2af8e429bcb111427284169877107435885af187619c26eac411294e52da6a5c0411a95374610696589b9310fc11f878b0d09371620e92669b83014c93f4889a9ce22249fb4dbd8e46315a6dbc21d184d178603a85e1079536b6353869e9b37263c0eb48178ada205a6c8c4d527ee0c4c27f4d4b9496567a3f2c0532b521f9493148bd809e51c245cc4d527fa1d6c2b2953311710dbe11f88b3117a4c6c05b887506de220493a82690f5a58826a1c56d261d34b6a8697208fa758fcab1845d186e07f4103887b248a02cc1a88103048d143e28a850f0a321f4a528c20b14a1347e1148e1e9a0318e435486c48a13125c2844cd58e46334ea398860999f583400c83c8993f0164b3b808098d310641ee83ac98cb01040a784d92b0931463b1960a989b0fb4af84c3b8ede1b9a612c49501ed306e04184c70bf1145e28b96a285a70b4c6a54c0f85ca1cb25fec35d104d2fde37e96b0932f139c2a9433386664aea485c3290701046608c95c491f311e45a24879a99a4b3c338481d890a6182371c5692f551ad621a84331f391816289849e8b7f18c422088788b7b292c3ec45b78bd6037a2cec963121514a62e0976488cb13542b1960a84f34914aef42258eae4d9a10fce271d1a036cb1e940681b3106cc5d40a588a215e40cf9360808b02940638044814b011413c80d90149069e47c934c814b207471c82b5008a1adc154821f014a16fc369872d0d6a1b8c2db8605044a069c232846f1849119615a82b305520adc75e8e7b1b6e4c746f241a7808a1adc35a82b30dbe02943cd804f08320e2c36986e30b6e0ad415982b7075a0ec4235846507a24bac03b8d610aa64abc04c820f034e14a475b859f1d71089602286e30da60ad415b8225302e01dc13c86b707a248e435a85b684f3207471c4225903a011411286b71c710896022822501a639da112c0a50b7e011437186d3056a0aa439685bd043e089435a82291d36168464f4225856a0aa410f80430da61cb415986df014a1e6c2df8605008a1ae45fb85a1184a327c2ce846b04f208944cb8ec90efa082c1e04bf780865bfc75e49979b5a1ad46dc481d9be2501c0224605814a393a1e0cc1b07de1e9c3d887b31ae90d2601c9774819b4e9cb7697c0808b011406483c0816310644cb40459c4e0ad415980a504ba0f0436982a9056e011440e85eb304603340588c511d8902c61e08045103a02c4b21834924ca38ca066c0a50782011440e80b12c860d24c118e4f019a2fdc93e8bfd1cea17143024bfd8c6239025fbc8b3117a21d4c2993630872000404f8dd486930f0402280b12c8620741a482b50566029412e8e033046029470a85c5040a2fda058c045103a17ac1a482b50566029412e83c10dbe1b4c15480b1181e384c6c8820d0f361cb470b8c4d17fa30ec5fd846b0f522fca607c0b1008a20742f582b50566029412e83c10da60aa415b8c65041a014c39e8ec50e5a31346074c658162011440e85eb056a0acc052825d07821b4c1548dbd1b7208fc628c72d181f11bc61d4bf58c62191c45988bd248a4d8c9318001013d1abebfc934c8163011440e80a506920ad4159825d0b3e029432185eb0da61b8c2db8da130462fd2022cdf50782029415a86e30bd216fc35885fd0b8202c40228d431c9218160528e4f047e1104318868111821f6c97f9555298a3742058cd9505661b7c05283c10b7e1e6c3588349056a0aa415b8c631d8a3b2c3028de9269a1f6492287e126363134357932701624fb421f818118d118162df8ecb05661ac415b82b505523b1436f879b0bfa181430382912472607473e85a71a02303c2388c50903b0f04237881c98c7014c101873c903b0acc36f80a50f36318c15a825d07820aa415b881d1d82383c6db8ec3047e4f943f6932f04d211c466a481d903a3192666c2690f4e49d240ec3c1014a31346ca86b1014a))))) (q (q (q (ReplayFast.packedGroup 6 0x2314085823304bb133c5414233899e2ac45678ae70be21bb43d784fb2cea1c9a085c74b0e9a1c3c03d832d063a0c04140835d064e33b460689c915be346c14381e12d2a342c263882908de3444c068cb90d1e5cec35f854f0cc2105a03dc28106ba0c9c1b48381260e09f40dc81c5037e06c415682c525ea0a9c3a185f30e26042c03d88c5046633b45b68c0d15be346c14381e1062a5a5468590f7105211bcc06910f304209a2119c71304662d845b88a83165a0a1c37687af03c217c439388d3301a63ac5aa4233899e2a74567407b8e2633cc5728c131a322f0c5b78d25050e078408184fb062a5a5487b8829105e60343e4880704d2048c0ad881f00f651fa085c2a70e861d2c3a6828106ba0c9c13e81b9259206fc0d892f507020b140e2930702160974b9d868d155e105c2908a4704664caa12ec74d0e861d2c39a85270f2a09743148df084bb051435f86430cb61984290825d16762e4c0e88b6a84bb1aec12e8bd532262c1c0818eb68d770c341848d0684bb44548878a3b0ae204cc5ec8bb717be1bdc13f95b50ed5042e2f9828106ba09f419392c907020ab4153874d0e961d0c39a86dd037206fc0d882af038a1aecb9d810b08d21ee2085c52725ea0514290891d08ce153c228825d12b225f4552911521ee042c55187af1555042e88781331d6e434c8178a3b02165c4a552c30d06122b6251dd115221e15c4867497d950e130c544495992b2133c4be49ed820658a24bec4c716f925664ac92d1099e131c5e5495983c2078c2678bf2923b155420b838d26c91aee3a5874d0d1a2abc20b86298062008407a42338d4e034411945f385020d749648381055a0a9c36d874d0e96251c0df81c5260e17cc3468aaf0d76105a2f9c28106ba0c9c983827d037207140df81b107024b2497a82ad054e1b6c3a6874b128e58842f987432e76149c3148661123a1aec20b845104ba25f45528959222a57fc887497d976a2b5c6024959954a44544ac8b030f5e2c4a4acc4cf17a2310466d963d171124766f886bb94c228ec267891c8c531afc35d846f0c51251e34495690bd20e3422484171be21ee633086be8be70a041ae81bf25ea0e0415681c5260e17ccb1086890bfa50c22f9c65b054e1d0c3a5874d05020d7413e81b9259206fc0d892f507020ab40e293070be65cec35d86bf0a4e17f40648df104ba29844ac897d196a24722f9c1450d122abc5358521128e2984531830d15690a9e140835d064e09f40dc81bf03624bd41c082c5038a4c1c1b4879d30d21e6c29387470d122abc15396210be6165432d89ed26321ee45538d6b1a062e545ed8d8109f62a94379813330892a9e5538ab5061a0c2c5b44ab5a22a444c3ad87af219e2f440998b88954f2e5c5ee8ce32c7a2c4a552c30906162e5a3dccc41180a315455a8aa6854f0a041ae832704fa06e496481bf03624bd4c34879b155e1e741c082c5038a4c1c15387b90cb627b49618d0d19d22a2c56f8a83153b2c445734a8b899e342a462cbc3177a133c54e47b98f7223145d781d1177d23160f087130cee2a2c68e8cf315ca3304462828702062a92545ca8b19da133c5674a8b83c21c4c33b82871516040c2678d1319722314552c35128592a2e0f087130cee2b845668905118a0d4453588a90a9220f40868adc8f732ac460684cf18251c36021957c854f0a041ae832704fa06e496481bf03624bd4c34879b155e19dc3ce87470a4e0e0416282af038a4c1c38c8787008a0da455287b9161a197c32d870d26de29ac2a482a68e1b1e7497a879b155e197c32d8aa50a4e1c3433b82a7322a2c3a153c1e115720d34144871315aa2a2c08182a7101e06340998b7f098a2e1a587d49525d52c36140822e95172c3c5458b01161a2c463d7831522292b5656a834d05121c4c08182a7101e06340998b0b96c613145b24ab983c21c4c46288a92c52040c08681d115a12abe054866104651ee61a682890e262abc3dc8b0b16762fec55c81e30206493413f4b0b8bda2c2c53d84cf16692c2e1848133222a43dc868826b0d4a1aac40f932f2226443c97f888108c611743d797a0955f2cac5578c0716162fba3dccab5222a43dc13588231622223c59d8c450f7204cc27d961c96232a9c59a8ab317e62c2e0f192d0956b0c241858b3d13da2cda553d11521ee1ebc135881f25fe1934889865f0cb6313a552caa5174a2e842678a94954b2a9c55a8aa517aa2f64592865b13da0c245ef84fb16165a52552c6ed154a2c845e783090cb627b488a911317ae0a643ad8b0b905e201c0ad809b04652a965528b2313da2c9c58e98f8954b0c2488a87af099e2a944f68aaa956b2edc5d88bb3163627b4c818bb8954f074454d8bb7099e2ec22f9c79b0d121e743a3852730d258842f98bdb154e133c5e845f38be6310462a84cf156917ce56b85f31af22c2c66f963d172117ce1a682890be633845ca8b1103be0c24099827f0206386c92645f38be632d45818a8d061204cc88a90d10ae61aac8874cb5996a133c5c44cb5a5a2077c2678cda95af32d46818b6915ae58f60ef92d0ac432b8c69084cf1a290c9e16c83270701587637983153089184e235861307c5583e34c81f30d3d571621098c8ab3f10841d555438eb615c49a255338c721a9434c40c18926126c0604c83847e448a63fcc7f190554862b8976127f9) (ReplayFast.packedGroup 6 0x2c8458f84c514f102a60548271054d02a6140807b06ba0c9c19581b104ba02a41be81bf01de09d406e846908ce0bbcc5a8d4684eb0d7438c804500da1a34b2740a98456034405486be81df0a041ae832700f60cac12e81bf01ae03bcb1786c30cc20bbc53541db8aca158c87440ef81960d7403d837d03b603bc140832706560cb408581b104ba07140df85ed0a9e1aec3978301085601e4343813304ea13ec41f8e0284eb2c646be82cb0dee09d235dc65b046109d635d827516311aee09984fb30891a1e180842b17be2aa439d84fb0de60b2c14c87cb11d255e43b5442b8bd60b3437684cf08562aac27d87af0ed22274393442b8d0e4be439a842a8d0f1bb416696808a9f0d742f6854e8be7133c54d454f86560df4196835d064e1cbc11886530cc21a94a4885212e761e6c4788af50a9e105c4dc84cf11fd17b6366842b8f361a9411843fb95360b5456c431d8e763ada16ac73b04ff04cc75b41db81de0a041ae832700f60c04195832d021606c412e837d038a0a240df8719008a0da413f86890d1e1a1c34680a903b61b4437486cd0f3a155416a806d07f623ec5498a7f151a37c4535834b0e26078c06e866130ae17ac18e957715224d9416687af02021aea1fdc0450e321a3c346806d0dd202a416583fb08560374353823088571a1c34786890512035cc2b86430cc229ac4a6892f1252251439d827d11c21dac2b7876687f70b2c34786890cee17ac18e84cf172a2d7c592871303c627b445484cb11462dec3838b9280db01b405d431d8d561a94054868f0dfa184430d851f063a29ac21583af2c560064bb480dc85ab1a1c34786890cee2c6c5408b5312622da40f18df114d61c4c33098570bd60b544f684cf11522dac451861116cd0b5616b82d516d65a3459541db85020d74193807b06020cac196825d04fe02a40e283fb31361cd40ed82810461076e34486430cb619843528a6b181e24c44a6894512924b3410785ed03b50fee140835d064e01ec19581b104ba09fc054868d0d12071438c80450f2a15541fd84790dce08c432d8661307600ac53540a9812a02a453543fb85020d74193807b065606fc07c431d91f6132c49e427f81de0a041ae832700f60cac12e81bf2e761e6c36e86cd0e9609fc47d8df10d7e1b04330822b2aa6105c2a78451150e0374a48849f097a2a1213fc35d0f361d2c366973b01de0a04193807b065609741be81bf04fe0bbe014801b01e909fe6f886bf0cc2105c2a784cf098a1cbc5c1418b86960bba077c28106ba0c9c03d830106560cb408581b1038a06fc0778a8916422e3c5b2862910524b744fa40ef80f60df40e281b102160a24140835d037e0cb4195831d06020c9c38c804501f2062c4ab8aa317622f5c15382cb0c521cec5d6882910560d2c96e92f727ea644c2638bcb08f209fc08082c326ca4c945e380f908f24d9403a846f058a03bcae0928d03ed09fe38787f1178e077c1628ba083170a041ae81bf064e01ec19580f9090a0714085832d06020d3409985f3161233fc5268a49020609fc402880d1082055c0c5818d25f210fc26a874107f509fe165882d053209fc3768d67307e35ca2f9c10b02660a041ae81bf064e01ec19580f9038a0c047018841105a1b1c5699695059a17cc58346c7905a042c39d834d05020d74193807b06020df40e2828902063adc293989b2ad25cec366868f0c5233e465981e316861cbc67e462985965a522f9c6fd2e022bdc58081d115650a9e140835d064e01ec195825d30d21d2c2f9425d837e18a2119d24d2d29042e0d8807b065a0c74180828106ba0c9c085823304ba33cc4e88bc31a4a273c14382cb02065a54414882f0f92048c03c82a70db61d343a585f3198209f469086892ad2251c6f881f50d7e5da411580dc8be70a04347973b1be21afc33094af04b10a9ec34879b19821a24690827d8e2617ca12ec23305020d7403d831d064e071412e827d0dd21b3437e86fb30d21e6c33b86c7054e33b42658cea854f071403d831d06020a9c36486eb1052227c45181e31972132c65b46eb85960a62364c5eb25110a9e16582870e2632ec14c81e3054d1b1e37e8bbd09962eea13ec2e50e5d0976172835d0e5e1b3437e879b0d1234542658d0e846701ec18e81bf02162b943998ada82170a041ae81bf00f60cb4195831d06020c9c08598690f3619dc34481c504fa2b3c5418ae7159a2b8c56f82cd0f5e078c56d82c5156208cc2f8825c84fb0c0416b827d058a2a2a13ec70f04fa2ffc5d78b6119ea32c46778ced02061bac0ef83510be208cc3d786c90d77236c393427d8dda0a1c3878299105209f46088b9f17e217ce0f1980c84fb1bb414c8829050e1c3c13e8bc1197a077cc06427d8dda0a6441482870e1e1c7c46281e1301a133c65c425d8d8e535446c85cc821701ec18e828106ba0c9c08582cd05ae2b3a085c1c5021508ce267823315c5042e03d831d06560cb413e828106ba0c9c085825d1a160b1604595ea84bb0c0412e8735099e2b3c57386ed128509f64e384cf1205042e3a5874d0db61c3c03d832d06560c74180828106ba0c9c085827d1a2a33b45de8adf128e0a1c37681dd03e60a6465c82a7b01a20a213ec74b0e9a09742678ae3120a2b9c34495690f5e13ec6f886bf2aa64522085c7350e3e01ec196832b063a0c04140835d064e)) (q (ReplayFast.packedGroup 6 0x4dba3a0c08901f5097612e899a8e3f1c7c4c4472787220e2c37d85ba8e1f1c3c531471f92d21ec44c3470f94c21ec44f146c993ae282c3d88a0e8d8f29b453487b113cd153e5218a6d0f5e29a228cca6f0f4e29b225ec4c313ed04de48684cf141503b638d82bd05821c6499f402d805a3f240658f29097a03b4b988136897b0e34899402d871a44cc2a7838b005a0e3428c80d5097a02b407680df0bd60f9c756805f2a9a1b1c7c286a9140d1b1e02f843529f9153e016851901aa12f405680ed01be58547b445198a3212f407686c70a9e1b2237bc7710a451b2621d80412af9153e07684bd0a321b1c364814b0a9e008401893d48d935264abd46c78a3203b401686c7029605c446f91fa8d8f153c076802100625a7c07b454f813612f4056802d0252037228cc38d005a47640769799097b03b4020802100620e3425e91090a32421caaa80c30fc21f747ae8815260656cc10180852c22121408e800d297d146601680ed0a32030c25e9109288262a47b4451981da01040169503212112f604d80ed07160e3406a80c71e0263f48438059276504de016913e81db0e2c892402d81da00b406b838b071a153c1c6838b01ae03b40168021006212f41f481370a32132c2668a4728be03ea28cc9170992248ca2f86210c2e240447e81d1123504de1c580d7071a03b409b91ab097a0fa4206838f080e57bc28c84a72c02472228cca29099228bca2f86210c2e26c44ba81d1145512f64fd84bd099605f64fb93cd121904de28c80d1091a05f40168137202905f606d91090a321234363944102f91b1e016838d026e478a28cc38b01ae0e3401689f307d203b428c86ea82fb0e3406b80ed005a0e2c0be854f93e61bac1f485198c42517c30b8973135a074450d417d81ae00b4bbf813782e21b1a076c02d004200c40dd81c101ed00b628c81710a3215f406880ed01ae103c20683ff071600b4203838d2f76126c3648e7f23563d44740803902fa4dbc88a8743026e028c2a787d92e864722364c48501a256cc076451981a203b4242838b00420e3c018849f0dee522cad9840d071600c41c691ab238214640a790d7028654c40d786c88def0e2c1c6814b11a247048d5851981ae0e2c7a88039081a101c44491c90af6032483c8af3283503b606b838b00420e3c018838d1fe23ffc7738059007a03b428c849f202a522ca78811d272914661c58ff101ae3b9c01e838d1ffe37bc6f68485081e10341ff8391005a101c2be97bb093605f4754877d0e860e5442c88650a325e0a076c17102960e2c7f880d71dce00f41c68fff090a0e3c24f901501da057437e94f11f6a216426c8865019256147cf95e5098a130c49146eb942e2884374c38f071a133c26189112bde284a364c38b071a46ac1c784b32392129c2b08a288d8f10341ff966a826f0c04206838b00620e340a6815301921b1c3648143030204dc8e091e300be10ec0209405013d04de018840d029a054c3648147026e0ffc1c597bb0afa1d2428e84850e064dbcad98e808d9310341ff838b21ae43ac020857d0a3a121497446c7881a0ffc018909b207a15f4a4946bb9272270418689ee8d1b114404b84e731d11a1e21094aa80cf01ac03393648cc301acbf145f386060c445b845ed8132138cc0445778da254ba2a7c5770a33596c9768996832f05840cb874688f718e42238dac88d34b9c441954e88cf12d4b539364885710c4be243fb89b2582a1a5c447063b583c94a869885c3216c9e542c9a0be037c83942c5994a32a43d48c98854f3b2c21083ac84e30cd413842a387a64fe213dd2ff110e15c43ad8275af5a4fb2084c5810212212415188a284e31464a0740b7816e5c82136cc010996133c64a425d934e1ec44d242338e221c3c62f41f788f6127a0c5c103068e1f32085c26d05c103be1988a2681531864336407b8fc60282034c07b065606fc0d881c501522ff42a4806901de01ec19580a917fa15241ae874d0f361a24034842b050206fc1939869038a042c144832d06020d340c58a93150229fc5468a8704e2078c0868232831707dc585873b0c5220a40c5846716b507de5c784c5170901a6140835d037e0c9c03d832b01f202a43a6879b17fa149c196854906fa07140d8810b060207dc12e834d0266040c0c6880b1006055404d806884bb2ff42a4825d17ae13145e6425d86ba2ff43a6879b0d1261a4293832704ba0c742f993f5176d097639d8bfd0a920a2416584690c520d2c414825d17a22f2c38981e3020e1f3212ec6290f9623a441788070de613ec0ad876b013655e20fbc28106ba06fc193807b065603e4054874d30d22ff429385490362042c196830107f607dc54c8aab06960974b4a827b1051097616682c915524bec54a4213907e59fa0fbc0a917fa149c2a4810b037e01ec1968301069a04cc0fb809b02aa200496e88091c0606340868afe83ef0d740df80a917fa15243a6879b038a01a6153828106ba06fc0d880a917fa15243a6879b0d12011438c807b06fa61a413a832b038a0c9cae080dd01ea01a4a5a802f058607dc162821304b90fee5688a9b021a0fea18ecbb119fe04cc081831c88d32eb42628baa84e30a041ae81bf00f60cac1938a81059a09c416682c91522187453d4467898a2d62215c7130e2a2e02153c46f0d560972138d289152109769448ae881df) (q (ReplayFast.packedGroup 6 0x55c083806903ba062c4f8876713b607044ec84c11211055e0348157037a07740188021038603da0abc069031610341c78407071a055c15d82b306ba0d6c1ab81d106f6294c4e989650ab21bfc25d89bf146a0c2cc56415782ae01a41728381004200c40d6832b064e24c20d6c16f031601a40d6945f067d06b60188995123a0b3a0abc37f00d20b9416f8157036e22220abc37f050201a416f889e80d300b40d687af0316041c03489f113be055c419854113b6131c0e0890882af00b40d687af020e01a44ef81b3020e01a401681ad0f5e277c0dd810712a6270439d89390d764be40998841108620b4403815709fa27640d7890901e226a41669694835f0d34144818b020e27c401686c7035e2d0a034c02d035a1ebc0e2883f0a9e01a44c641ad8316041c4f58a7506ba06b40ef83271325077e08389eb005a0a043a441ad9376041c4f581ad062a0bc20d6c10713d626ec0e281df035a18a449142f18372252a0d6ca47020e27ac0c58a75081a00c40d681b712be050c4a584fb059e0bc44e842cf86ba4b2a0efc10713d6062c53a835d081a00c441492dd03be248c0d681b712be050c4a58e03259627420efc11d020e27ac01080310ef9062e083802d0f0e062c41f81df0f4607144f54213ad024be20efc787005a062c083884913dd0746207840d057a0d5ca13418ba8be077c0c59841140e18844db8a5703a2260a0efc18b0e66283c0ef802d0f4a23a40c58733042509be4fd81dd13e5084e0c592890c3a25bca2f81d11355062e3c38107005a24f44f388e113ad041e0168369020e1e1c3d3893d100a14644708a0e820f041c53b802d03161dc41b48a7304262974364876714621b1c235838b071a131c25f83e3124e289430f80f10e3e07444de425d83c6228a109c02d06d2062c364818b005a1dc41b486c707160e34309418b820e00b40c581df125e283c30b89448317041c0c58a6c83bb00840188bf727ea084c984418b820e062c30d8a0e8317041c95a8a0f0c4226f452e81d11311051e30d968e820f00b43d9814703ba062c083882f125e61a43668af705f5041e0c5814703ba09741ba826f11c21a2c508876730d21b3439a874f2d622bdc4b789f313fe24344fb89c514020b3c0f086f1020e1c5423a8289068657ca137c37504de295a1bac02d0df65ac40ef8519143a247c3b388d28317051c0ee802d03160dd412e85150a8614644708a108a87103c203838d0ece220ca9a89470e6a151c2a192a103be1a722a3c407128a238430595948a8719dc503896f13e627fc4fb89c50d121bc423a82892e36280228ac6211422251c3668af7140d0dd601687b30a290bee1ba82fa8317051c0ee802d0f66062c28ac92f2d1a145417dc2fb03be28e228ac02d125e0dd630d89fa85f725e495a81d1136509761c5838f0dfa084c46c849e8317051c12e818a83bf1844393418b83ba00b41c8838f0a32268c4ad8767068a28b438a826f14ae186437d89832d624aa416781df04c6247c4e68289060e062c955426f940e18844c1945f03a226da12ec14703ba23840dd893a84270e2c1c7851511b5077601687b11222252a0d7c1af0d121a3c38781e304b906be0ee802d0d8e0e441c685e90e1e078c0f0825d0e3e0d941374147805a1ec41b480210062052c18987e30d8e1dc44028147035e03d4a4580f705f627441a1821312be0d9c2a395690a85084e1c5838f0266084c278849e835f052c01687e30ee220140a383690d8e0c4c3d8838d035e257c4a7834701e223944dd891b145e0a1c163969513a21c54086882910561d3c41987cd10122134c348527031e0dd411d825c929f0c4c0a58021006203f451082fb09fa27441a1813304251f8e0a5802100621f8c5fb945f01f91f8e0a58021006261da2a1c70f129e1c4c0168771100a0da436383130f620e441c784f109364aa44e882890686246c078892305a2084c099895f0fc6150c3478a2f04ba041c0f187f310824a9a48dc3130296008401889bb01ea0b1cb4a882925ba380c48d494f8e2600b4402877106d21b1c3d8838b071e127c478870b2ad661a44dd8a2f04ba0a1c1639695068a078c41487cd021a257c4a3c3672ae125161c5838d08da0f8a4a1c4c113ed24f641789f113de1e944ef48ff91fe279a498c0fd17ee03d2497ca6d0f66290a480c90118b90bee1c8838f05f60a749544147881a00c40a388830285201640287b10f5629da494c70307160e3c24f491da5ca20ca48dc1af12bd24460dd8770920b290c3da8a689203240452987ab148d24063da87ad14e923fe53787ad148523f6154925691d328e44ff88e187160e3430d846b07c51d9e1c7838d0ecd236e37e849e91b300b420683ff004200c44a785230f62252c5fb987691a7130451648c58f5229a244fc02d004200c407a80fd03862fdc2a7489d86b25f4a444c021006261e2441c547106521260e2883f907e212452987a3149d21263d487af14ed20fe5398a750f4a291a345c391071a1a2c91a482f905e29dc3d68a4e905f1ecc3d38a528ee31dc453987b5149d202e010803101f518163818604900b29d43d38a7290030d9c12d47e3805a1dc43d887a72a6a29d23e5d043190643e23e4c2e924ad1ee60df877d837203d23b8c7b10f66291a3b5c1b101751da615692968ecf15042594749838a153a3a3c7190e86) (ReplayFast.packedGroup 6 0xee244fc0bd208522262ea983a9107113cad6926b082d2126a63803485bb0b3c9cc82dd2d11024e04994fe90873f4492e8edc90831de433544f389e6191241fc74509dd1a362b698e68043008434646638042198a417c021298920b601093609053008476045178042145a1bcc02106f10466010811883cb00840f240e78042039a411c02111a90f1601083c4901b0084a52454580421512405c02130210c6e010831a8d27008434948098042587a403c021255d1d160108744900b0084aab47e3804249a23e9c02124c11f3601088e2882f008420b4035804200d2124c485321507ae1bb81eb04911efe0458c8c8d1f0084352842511aa499c34747b98d5218e4a3b477d885e5c423b8cd5728711dbe46e859f2e911d9e26d986c8e9f15ac75a934708bd1d2697a869a8e8f21ecb5547418ada4e2cb554733a5be21ea393c75f0ae24e24af14069830a01a2188c59f040a0c4238fc0210846235430284df09c25324a74470fa9924ea2385c75305f9140e26a85630a051bfe246856d2b0918160108639085223543528453012a604430292670baa641cc6b95328dfb00ec02c838510f60a2c0c6c87b031a219438996b88de31c6cbda42e185c249da375c6390d66114cc0295ad0baa1812374c48505c25862364c091007610bc1c2887d10f64914432924929be5ae4ac09657048219e4121810d040e20e44da86c883c71f5ca4e418d812200ec02c842f070a21f443d887f248a2194981924929be5ae4ac0808103c60d4408682070fe620f440688a90b9a161441c959309b20632364c7f309b2627a1aec35d2abd1b1e02c924510ca5754b9c96b88d77131c2fd468f845a551a345c37104d518a69cb849902f64f14c6381ae8c3f00e46a1461d8862634230dd5152b75184e0a993908c235e744464605804218e42298097084a5434a2542478ada5aaca9c887b10fe048408f9245260602cc05a808106a207f412345f380a610d401d87d286231934002831104d517a636884ee8baf4d7c1b893488ab30084071980a8a97057448c4547911e208a145c28b051a1efa2a1c3312d1114660c2843f029e491a25ec7071d49127ebb585d72ca911ae242962a86474584bab905c82d754dc191816a82d305a427180e329ae5784213895c881f1094b6a8f10881b24649ef84ed31e10d8e0108363302220ca203c7692dad07d601081ef03ea00d21ffc021104e62d43ce43e38b3e54a446e4391840a3dfa1c7cdcb06af384ca8995c7021a0d5a1c6c35324e10e2e3ec955486df110c20c83d1079261341e3435786a2091a171c203041646220bec2c708d5055e01c8c9e826f18c41b78646820f10bc57995d081e757bcb0040698ac6634a018c03d186d00b622e8e7b2af900860168107005a0714034802100621ee420683ff01e6148424f4069804200c40df81b901ed00b60ab835700d211b4237840d071e101c1c6802d0ab205f43a1989b026e0e2c3a34137826e055c1ab806908de11b401685590e0606e4c7a413782ae0d5c034846d08de00b40be87190e8604dc2ac82e3004200c43c08929065e03f21abd6870df217cc0ab835708de01a21abc02d02ae0d5c47f42e382ae0b8c1abc46d00d10b8e1ab874305c623f41c842e3805a0d5c3a1871902ae01a4237855906ba626c1f1876f01b606e4171838087c710341c78407071a0e2e15b81b126ca15521abc157005a0d5c034846f02f90d5e016815700d211bc207415787160084018838d00d20d5c1f18157005a240447f861b028e0f9c95a874082af06e40ab440fad0e23fa0abc069004200c40ab987707c601a40ab8357081d0f8e01881bb00d2055c010854301ed0e4638b86f926dd0d5e034838b071a0d5c28c82b705524bac0ab9257307a144c1f1415787160e340ab435780d20e2c1c681570e321d0c09b880a85cf08fc137c041290105f62a58a6e826f0e441c785e8810f021c1734117a9c222dcb794069940e0114034817d022e04dc2a38106826f05f409b89fa822f275c4fd8117142104de505813713f60e3426489f311ca12f208bc7ad005901a60be8069022e06fc503804506ae1d1a08bc17d13f6045c4fb84c5037e2432034c069141d05f60be80690a86283a0bec26f141627cc25f84cd02f909be2af838f071a09bc0348a0f2566495c48682af26ca250a2f9c8fd0e8d17a614787050dcd17863a186f90efd156648289e68a9f0cd496343578e061be41ab42e3804200c4171454b918a290a2a3c6f90e8d150e1c5838f0c091466381874689e713cc41c4515a2f245a42e2917c893f0e2c1c7870b093d12eea77866a88eb43f411f904688d70c44b4a43578dd60d5c26684cb148d0d5e48b83571245103e08b83e3881e0f8c51484cf145d103e48b89230986244a08bc40d071e101c1c684b326ca045c2ac43e3898e131452343758e1216ea083c10700d227ba1adc41114e106f615b81bc86af1324374434d861e17ca0bfc22b02fd0d0e1c78de486570d74485431580820e5a17dc44725250bc620d88ba859f012cb7b4281884254aa0efc47d0a95077622585e080d31d5c03441d1885261720e1c44b2f8506f615797bc836f100ca6841af883e617a0d6c4572655062e01f966282af02241f24069820e01a40ab818b13be279c0d682eb13ae186c98041ad93ce24240d684cb13b106b60a389d68317)))) (q (q (ReplayFast.packedGroup 6 0xa9601e80bf019e418414cc6e92ae5074606580cf1e2a0636034842f031a0744af0818108ba21ec922886529be0a6440c80bf2a62539c838429980d20744af08181085e117443d924529be20640c6889f00d206340e888191e310746b4c81d1019602fc77541d1885e117443d88652bca128492294df0302017cab1823f031a01a406581d11e0650e479041d1a6e64e8c7a7418d885e626406595651e4a02260348643135e0a640c681d1061e0224152817b009639f470f84570766496487c94e9035e18a432d95af1ce50c3e0bd804b1cfa458c7368628811301a40bd804b1cfa190c4d790f902f6012c636939709324f14314808901f20ac4a7742a582f6012c73e8d9d0c523caa0e8c18d053201a40bd804b18da05a473e8e1f084e115c1d980cb017e08741f593971e32080c613865f2632074214cc06902f6012c73e946d031a43e4034804b18da05a4a3680cb017e063478c8299123a448a14cc0951016074682190b1282a44720c6d731009601a40bd80bf019631b40b48e7d012a3bac78a8f0308d23c9c4058f2111c60614c69417d94aa1f9a034c0cf02fa01a405f903e80d301a40c6817d03a224bc05f80cb0766115c21193a90b2a237443f930310f6219444087c7085e3bac10682992b0107460be8069017e41320bec0cf02fa43fc0c6817d03a2446c211806908ae0ecc46e9513110221fc3e3930301964ea478f859505490b362ad865b07d6309a0e8c1d102fb032c067817c854b083414cc6bb010505f60b68069043a0a94217817d08ba21fc981949d1e2905f615283f9031a01a422b83b311ba0814a8995c724da21f4440887b0e2a08f411d8811265e1f1c92294df021a1b1c21193a90ab6165400285fb04d60a1c37682cd0fe220ac14c817d06020c3c3c198468d8f0f9c7a686378b72570a1fcc18d00d20a9406580cf07f249b478a43f98766098446e821d10fa2204408932f02da115c102926d02f210a4025897b1e323c5c9d4826b0b2a196c002830f16710a9603480cb019e440c8aa805f0ae2236479141d180d2450a0c6c0cb00d206348a182a51e3d063646e887d10b63a4cb958f2280d3032c06783f9031a05b40e886c70c721a9431b972b0e8e491452594df0812113c0c093c91e4201a478146379e3e1b1c0c686a503a20fe437e86371c865f7cb0c96f90f9e252a31bc393085e115c1d986368dfb00f40bc818d0d4a18e4214805f02da0254227890d1bd2292cb0c83970f9e12142ca95d9320e047495d80f88d8f0744489893d2e563c920e8c3f9031a17ac48581d11e3219dc37e95e30ae244920e8c93b02f2063435286390852242c1fc816d012a16c4c0f978912861b1cb55863910fa21ec44392451496537c204818127923c2c2b681d08d8f1d1c0c686390d4a607c02585b1321605e44a286c69277242c1fc89131e4a24ec0c646fd81221bf2491c1510e81242e1fc8913031a0254485893d0c721a940bc8947124616c4c0f97891286618c7b54947831a244c4a387cf1216253c92d915e929f05e40c686a50c7202542d8981f2f12250c4a5d25b30c645fa4a3c04b02f21a9431c924510ca49242928239223617042d8990b303e1a6c4a2c743281d24f6489914492734d6c90843f9885e02fc1fc958d20910fe605f83f910fe4c0c3be893c87f302fc21783f9127256348374939885e56342118913031a025484b8ef7127a18e435281790b621f3cc0f978910ca250cbd443f990fe4c0c1fc905524b63bc21fcc18d122621fc981893d10fa05b42178385127205e41fc4939a0c2496c77e43f98ab6108c4438095045e18e435285b1303e5e244a1856d03a20fdc1fc84d31c9e24e24a1c90d0efd24f677b925b20b5244e06589129273564c0499034925310041fe879703421572489c0cf1272244c4948943127a3c524a1d6991e3210bc22e887d1286618c7904943910e54c47818f2909b215c43ad9596927b10bcb4e90f8927324a4321845712723bacbab8f189273244cb958929125f02fc8214913922624a60c68929125e24e478a893bad56024433b85eb0df924e6211804b085e117443e89312d323ca2498d2ff27fa4fc413d48258ec65eb4412492f9e3e5a6487f490d889e2432494c0bf1dd602fcb4c903e924f139c20b492381963d1a0c6c18d1246032c7934923831a032c05f80cf124506362f580cf0319248e78a84691dd5247e2b68f1e831b02fc0c69699207e43fc7148e250d925aaa0c6ce4d123e4614831818d2d55247e217925b260621fc48f96ab228d247eac69098923b318c821491b807a5a4a48bc6390d4a51da489d11b2e623c7a488c03d2c7d24362738641082d23fe81288ff1dc9242e2148423237924263c3869a8d1f114c21286390d4a1bac41195ad0d1d210604b880a8d1f1a3cae58840920b4e3c772440f881e3e82480d5e11f6523fe81094911fdd18a604a862891fb21f497f862f02f612649e294011d0923ce22784dd230e109c04a88050c8205ec060882091d35d5c82746058c721a9430284532b592396a8893c491c710bc38688dd2df221ea0d7c17b093206ba470c42f00860a1246dd39728da0faa46cd5fd2c2123560c096dc91a71254b8293aa918b1c4c38a83b49177121476248b792aa5e24479463787ca0ee200ec01d29e50ee643f930300b200f4a32887d10f6216c43283970c6e) (q (ReplayFast.packedGroup 6 0x1a41c687411dc64044bb78069018a3e6c3a4902500d25dbc02f88ed020e40623a4c0692ede03147cd805f2a9a04223a0c1090e9204242cf88dd11021f1c104887b10ca0984bb7806906af1d04a8985250e2a171c6e183568e835dbc0348ed12ede01a43a0420984121c942fd474991ba21f497f859f042d14be46e887b10ca2204463842f0b8a18c4aa694870cfe14bc004438daede01a43a48fb680c3167c46e887b10ca22043e388c7085e1714b2986312a9a5d6c21c867f00c60184104838c91c35dbc0348fc48e935dbc0348fc50212081446e859f0ede21f444092ff10224cbc3e383110c8e001413585fb0c6a1bb4163872311cd0526071924510ca292c92494df0a4a102411c81810b82059c3a481488efb031c82446c98b6a16b4bf244698b2a0c521dcce0b1e490b8698e852282135dbc48984692ede04243be86c905c21acc1c98079085e115c1d983e507722372421c48523350b8601d8069085e210c47182e12e15210e4218069085e15e447182e1204a1ab447097d9204d210e01d8069085e3b1cb97845b018e3e6ca8b93cb2d76216cb5046c98d9223fc234810904c2210a470c44f317d1b2647f877d08d25dbc48d809100760164034842f070a238443d828b1f7e371c364491b80d24dcc7dc48ff82125dbc471c0c712892386ac68fbe85c300ec1704843812200ec02c83851cae2374389887b051617ca3bec4692ede01a4afc8fc08e8303147c44469aede11a4399470d89b21d022e6d0692aa64272234c0d5021104369b98f78821301a4084810d11c61734234877d1fa111a60348f8b00d211a4212842f07662374386887b090a2194af28e9d18f51736084810d11c601a446e80c32e5e3b4a234c0692e063f5a086c4690212010cab288e300d210bc48d88dd10fe4c0c08685cd2afe210a2e6c0691dc63b847728457129603722cdd57f2025043608488dd10f621949228881265e010c470859b08d2238c0348385021a173408488e3085e010c49745cd8212237443d8865248a2204997804311c2166c23488e300d20e1447f810d8122017c92494df0a4a5794145823b047a1c4c2e6810d115220f4100826b06e63f2247fc10908d2238c0348fc3018623842ca845700d2559447f84251f3a18e4352942511ca19aa234c06911c65a642348ed0925f01a40618905aafe3e52234c8e3018611a44a248ffaeae3e6a471d8a9021301a4084976f1f6d228e06190748f07173445186330c8d0426bb781088a0b1d8c282933c821323fc3c1810900d224144a9894f127a3b844718069125d24f60348059127a318c47684a11f324cb480b494f80d2255c234894e92af01a402c893d18c623b425097511f11254e20f80692d32553c43e92ff042e165439996171f85241603490212d3224123c1c78311ff01a47dc4783821201a47df8069085e15b422d887b10fe4914981925b0f0623fc973894f11c63b824a7d74d1d9a52447cd4783885e15b422d887f2606496c43d924500d21e0c8108ee125ce238e0618f988f0710bc2b6845b10fe4c0c92d887b248a01a43c192e72e9a3e223c1c069085e3b941f0879300d240a2084d76f021201a44718f8f0f06030c76b48e380d2238c7c58fd501863b4c02c803b129e3f4447693731fa5253e02c8069085e0e142b6958d11da21f443d887f1fa6221c43293032d4a54c47d184d9012613fc31787571fb61a94c0f494b8c8626bc34748e3928a030c03488e2928f616cab7494580d23e2249ec42f24b65034ac0493b894261ca497d86326e6405a489c0691f850426bb7810930c6242c083c4dd089e15e4083490b80d23f02484c44f00be491443280b529be08e40c0869d27ba4e8a477c45701b923963bc822c91c75a647684109aede0422448c03f0ae24c3a3b8c231191504263b8805f00d210bc0848e271f963f547e88dcf29223f5cc318fd3089e15b4b55887d110221ec97f8895248a219405a8525047217047ed910911c61a8c4488795113e070457948e38c5e1922448c8650a4a1704af284a1089e0f84a488a4b0d461e1c3ca87b7113e131c57988e32b422bc2084c0691f7e1dc403481091f8601a4c3196ab10f622447f689171fd1224603494911f890eee433889107751e4e2b8845f10fa548413d846b8b2a11aa1ddc3bb0a6a17044844109885e117443d88650a4a1c4caf28881112a21f497f805f2ac608f433b856d26b61294472875b04f654849f6848f097e18d408487b711de1e4a472c0691f91238e1f0962b2756185400e8482913f100427293ab2c2d20aeb5795548f0701a4b4c8fca8ee3115c0348747815a0372399c0691da11bf69f3925a8dd313542b193892b751b1e7378e710be51aee9c2957287f3548c831430f807a2942152cb3320c10a669bb841682e705ccc0041d18e6656ea0c6c2032191022602f877080d301a4044816babc2038c271817b084e012c0d581b301ea14840b594d6811302240e88059031a033c05f8299061e0a94476905c854b06340448299061e618c152430f843e01a4067817b084e15e498c937311e61d5ca879166854b0a640c68069019e02240e891611cca398c47285f28533063405f80cf207e618c0e88069019e0634880803d053102260e8818d011201a406780bf21964184152916526e60c3a152c069017e063404480cf20c20a94187d4152315) (ReplayFast.packedGroup 6 0x3b6cc6d90029297527478e492788424ea42d6804f0c72113cad6831d0f2a54f41f5959e9217018449386a90c7201840678edb293a05243e7434b87660c5447584212752019410f84fb08760184730834b1e5e1d0404a803b18e63b2c0c09177030a4314a6593de91d70354065834a87cf082cbc6431589f602b403083b311d6242c49783e70eb2018488c8061062a443c0a992e2862b0104354806102de2ddc18a814f14a23c1a18ac6a902de2ddc113863901c654c4b5a814910b24f0c18a84fd0b2a353ca178945aabe516a49ed0e30a3247f2497c0d511d5249e0679004921723ac06787208eb3037c8d84673884218e4a0987590ce513ee03084fb11d523d62b796ea91d701943dfc06121f9151e03092e320d913ee063904680cb018489a8061227201942a3842104c201841d98179221e032c0b683eb043a1d049d4855b1662199461587bb09f6071461042498ac23642032c0650a8e1c84210863900c2510c0278f1d2aaa1f643ef886524f24d6c89b844f101a292cc43913f216a1efc2b7814f09b2196c12485008f7f018489f82050f7d151e03091350e66151c3c887208a8f0184475820502f2443c2a391b691d7019402f80610196518c78e4791a90a13de03091188903018489a406584c201841d9879109ee23d4240908d2aaa1f743ef930324f201947b1874126b10196210882309a647d431c80652bce19ac242875709fe15bc903448180c2411c3c880c3124d0196b2680650092108441180970b5a242c475848091eb018489c806111ea411a493c06128863c72485c4210c72114c411964d2b5a0c743a694e5299613ba27bc4f70e67018489c44f780c2411c3c88733018613da399c0612886030c39948f5818623d247fd78f1e8923d60308f1d22320164bc5942289ef0ecc21084f70cb64ea227bc06104c21d0410e8be104c201843a0821d08420ecc9d480610cb20e7c5f68be3226a13f427b8b2903762f92399d4851e89171eb0185c6806713bc0198481890200d21a5c6390f221c8422386a712160d2c7698fd514961f3ca4e434b92161e44390834b0e663b8435384470c72017c52587cf2c211cce39086a70c72111c20e945b14961e1c3e788f50e6619ac3ab892730e2527477347338e421a9c223863928b602b41d9821d040a1a9c22386390bea23fc365873291ff1074223863905f625ac47f47338d4e18e422395ad083a0e7c1d1846d12e20ffc31c8ecb1ac2105a1a5c90b1f861c841a583b3043a1a9c1f486cb1a890d2e2ca834b0e65171e6bb84ef0da216ea1a5c3b30e420fa41d986a7088e18e42fa834b0b2a107417d81c50af6557c1ff86cb13ba171a493d49d1db9171e77385c71fe1246e07280e309dd244e6bb84169217035c39048ff8a8a0ffa476c09901c600d23dec78728b5151e1b8875f0ade1c8c34585470f791efe39187bf17d52376c49869c8f2323743c880d111c1239e0538b3491c71d142f4c5e90efd2386030904691bb1e447c448d59ada11b46a648778132532c20b481bb08643da3ddcc1518560c4c59847339fd63b8402c87328f2302fc06487208edf10a44aa99070e061d663a2877e8e831d0478e47158b421c523a4c1f50d391d06101820b22f11cce38a872584066442390c0611f791c5601e89fd072d17d615c929525a5171e01e93eb273517162bf81c68b8754f4a2e45839e2e054c78f452f829e3c0a22dc87d08b910e60638eac87c7054c87b438f8186410a1c4c1812e0d07ae2fa838903d50e3624d94b686231c4438a956685eb1e54a2d42878ac65eca104c4ed288d051626c97528213058417a8144820f114426e841702e2375474e40698c7a249a031c47d096501860849519085e0184104856d08b621ec03180690c721aa408398631496113c143406982120824217856d08b621ec43281072ca601a4bb78fc683d71c94390925280c707acbb78069020e0e347db806108420424104842f0ada116c43d88650a4a171c2e095e5094a12ac38a84a1248a492411c94df06a2060444088950f8e21f4bb78069070a0814188880d00c61e1c7d08dc31f92024c39185fb0f761edc2c1837310790c46c318286820f041c18841eb82120824217856d08b621ec432976f00d207ac0848209085e15b422d88810f8e5dbc034838f1f3a3e2c2e282050bf21c8c7cf438f81860c421c6d76f021201a49e88fb886af114c133823911aa48da1a9c0c31f1d08261048311aede1cca104c1072ede01a47df810927a20822143d76f121509160c0890084135dbc0348fb900be23b4bb7806926e63f020f5d6531f8d041e061976f1289018603088e080c7113c2ae84110d450186083976f021201a446e859f110221ec3e3886504120184130806306ad018608488dd11021f1c2cf8209020e21ec432976f00d201840f595130a4a1c542e3838f11ba21ec43285250b86544c252871500be558c709835111021f1c2cf8209265e21f440892ff085e0814a9083110bf61dbc13580050e421d641bb8287257107ae08488dd11021f1c2cf8209020e5dbc034810900c23edc2cf88dd10fa4bfc440932f102210bc102952106220f8c133826b0b8e0d140f5406391ba21ec4328881118e21f497f842f0b8a594c318954d0a5e5ee4b2284390cfe018c3ac83530f22206c1224061aede042403488771b9637340304107aede))) (q (ReplayFast.packedGroup 6 0x1947dd41d182a20742140c431086a41fa115c453012e08b4339422590fa221c1434157ac360d020a4d6030bea1e7418e413d82a2232a098d3730261043e26c814f2c11019603280cf0e42043c03286390d521b1418a82270502018488c863900ca1aa436295050629043e3908149027a0c540878061221e0194063908902a602843ec886502ae1084a48880d2f4e3bd20abc5eb0769052609e810f062a0184887806504c2087c3548639029252442d8981f044a052c0a98e951ebe038cab794d7081213b4a2d953d02ae17842ea97dc844b028431c80650d52242a0a4d53100c2019488783150bd602b411286a9029108960a980df2359052603080a10fb21f6c92292490472017c21d80ad0b6e46bc8d684d50ac2129c1dd413d8e42043c27180650d52058c09e887129624c7ca67960305f104f6087838b0bd6109427188230c720264402806500c2219409e908b076a539ca488ef4827b017c27180990c72109420b842d00ca1aa4922886529be49240c082392dea0d8ca1a410f80c2043c7d5813d062a437c4a787d910ca019435480610c72031c81985b721aa51dca488f0729ce438209ec061021e3eac03286a90c720524063903304561f64aeb937321a9043e03284fb062a01843548639018e043c227813d1f2608940308065018e3e4c8008fe5052a010cb68413d80ca031c030910f029a04f48234225a81616c4c0f804f321612743fd945a827b0a54240410f80c23ef4030910f11c20534030808923e604f44a787df24f2043c2d8981f009e0894c85410f815a17ac08744fb80c205247de8639084a201404b844f00ca1aa4030910f029a411c52584818fb2028214ac7b900c908ae21d89088293018403283b30456031c0a48fab21c2438c81997930fb21f3caeb949d052a3c0a0a4c261043e018488783b302923e4c704908d029a151c0989322829301840a48061221e0534044913684570194130821f00c217ac375946d076a08ac7d585b721a90ed67c980df20d908ae03286eb0bd60184887810f00c205261a59002821f01840a6810f0113022496f80032835043e06f91ae817b05447d5406580c20ecc05e83150292019411583b5021e45da1dac061029208ac797805900ca02f418a86a5090218e421b84d529ce158425393e910d621bc0c080bf11261fbc82c853528721e1c862945b081254ea115c0bd00ca052418a83b30456043e2148639012a113c20b84e50d4a56b44868179009602fc0b68d6125b2641c4a187052f121c0c37c83e501f203f4311862d31aa043a115c065029202fc3df805f00c244dc78e87910455019603287208293032c05e831529221a94240806500c23f9402183b5091a0e5442c80610c72052427d43b580c23eac18a94911fca010c352863901863e4c246834b072a400ca3b8858817b018487e80bd00ca0ed43908639084a025440280bf0f7f018477a908b00b21bf23c8c86f0fae584205ec3b500ca018439080bd208d0ed603090fd084a019403083b5101a1e4489b806102d63b6c01d820329ce5034ad4479180c21cce0658fbc876b18e421280650e4202544028061226e0d2c1da422ba9ce3c720c8c22b03210ed603090b480cb1efc45a8065122e01841d983b511b61ccc8368e091c0e04c2399c065122e22d43df83b511d61ccc98f879091d71efc0328917116a0ed447588db00c20ecc14a834b80be0d2a14ac171052a435470e813091b701841c988da876b0184a4891190c72018435284250082575c3ec87dd10ca21744a9908b086e129cad98eb9072e0ed42428595025205c42e080f90cd61c14a2f829f05b618924a9c06112a6575a46dc79122711efe3df8065122e026c03083b32aa608b4b2e8639084a554c88788050af244fc1b8898b036206e41c093a31e7e0abc97548b581860192364d08d0e464242098c049025205c4a8f8499278a12cc364406582620c54212806100ca3cbc1d98639043a1d044ab87cf10ca0faca73896b11b504c603080651e5e00e4713809b116a45744ac988f2aaa1a3cad987dd20b24c0c098495980ca018445a915d1e5e1204c4784b729ce053c4ac48b5a8da22d246dc80522ed22d63528639303e1d5c03080651e5e00e402c8481013e1f643ee87df10ca4c0c93c94e700fe45dca9890c5029e22d2032c06100ca13dea208f1c80cb019424083b311b613da032c0612aaa1f643ee87df2606217493c982900ca4f647a2406590ca13c403286a500c218e44ae8ef514964d6c2278f6092bb16c42109383090a1a9431c981f0eae208c26984ff0ade3da2497c92f2705256e0c9854a92b345dc4a5d5312189245e18a848101865244352863900c244649ec88df10b2053c432904726b6052448b90e0927b038c0ae9478919b0684466492f8e8a54f2441c90d110513ee06180cb1f250d2ebc89438862b018489a806580ca01841d984fb00be0c5410f834b125e252c4ac86a9124e00fc49e803f00be01844ad85192169256e7b083e721c1256679787412f1a43124abc06122f25274797494b80c2255c89c86a90c7201840a487cf1295255e1d984212752087c21d80611cc23cbc3a094cb007226647288c7292a71f6443295e5094e44da4a7c03f2aa242d2485c1490fb123ae03091368697019418a821f09f601841d988eb06961aa44858927227210ec03080cf1f56) (q (ReplayFast.packedGroup 6 0xa9e05680df23024eec11c82a68b330084115821500ca19dc3be85cb0b320374010822b068260dc11c933721fd16661058eb11d6645fcaaa93370dae0214a2b87e10ffa003402a80570f8e0b441a28813107a166445484cf0ba617e22e5c21506820084115877d0cd2229c470983704721b5c2e58afd266123869078afd2371229e84a989720dd19a6010822b0efa1b5c01095b30ae6442426580848b975f3494291808b0354c478142eb886a639a153d43d2e51093eb708f48845715b4115409d829e136404e422b8dae00820d2c20b0b423b0a043d5d5248a31aa037c3f70a6900867df808709aa158c2188021068201bc038844b2b7621ec4398fc30bb223aca9940878ada08541a0806f0042093cb738071012e112c32189af0c72021cc4b9469202e139ca7281a5306e067c128804f26e255bc115953d02de177c69c81bd0a7a5d3ca5c4087868201bc01088ab042a00ec127808704065ccc7e54087868201bc0108643135e22ac10a803b049e5b9c03880ad0896019433b82a727761a942ec825104a654cc1e78fc1033e06f43ca85410a9212b4a5c882325b2021c5d08c410c4a30fc17282eb0b02305c55985cb068e040c453880f031d021e043810b05d2071c0a583f11fe252ec3348c98854f5ccc7f5424f812e112c31c86a9049e490434f9325202e15342a8946918990086455806f012e0d0422582150c7217ac10580c7043a00842b195bb110221fc99787c726060a9ca348fb72856112c47048eb92760f3a32ec4a10a690a9e45580212b7621ec43988810f8e4cbc01d82a709aa158c21882150bd60d0403780c7043a082c03886391f960d5c7f8942b08d301c42258639264a58c423481810362197429c8c1711971e9c62340218ada01bc1a082151156082c06385eb043a232c7dc8fc1306e08e4010970d08c5008621080210c8626bc04b96e71d9601c431c844b28d217acab7849d2a7a1cac69c91090a7a1c8c62248e180e24c94b1881df079e30e42e08c1a919715b4c53406f842a03741a086a9115601bc465980f1f11236e01d8a511f11232e31c8f8f086a014c9368feb277a08e4982406f91560d0435488cb11b6625c22586392b5a190c4d78f99202e014cb55887b248a575411c869d0d3e177c3ca953d00de5324ab748db9f12082c01d84352ada56a2465c4d50ac610c41a09897084222ac01d844b0c721aa4ad68643135e56ec43e887b110e491443988cb1f32014ca9c95df016a3ebc11c88770d3e19ac3c387570a6a130414348cbab7621fc981803b041622d6ad48f88915b1d7c37448ab842a3b42438c14f013911a62938453012e48dcb188181033a06c429c83ff182e1a8c3d58468902f10d46fc958c8c37186cad547fb841656a23dcc0530f711efe0299272891706142b1951c802f0e0c01d80530122158cadd951d10fa21fc0c3818910b64c0cb0c83972b52122c10381fd039e005a3dcc61b24e51d56a4291f48dff053c85a468989b2053c37f448180865cca10ac0c304290fd6802872320150eee02182a6862b0abca3c42a7a9ee505a10ac0cb042900ce01984ef08fa5cd214ed1f5240e38848fe4215862a0eec1538215084a17b41fa95530ef2340488c85cd02ee55dc0358ddb1f2637748028fcf20163eac80180430b420814391843f0ad2136c0c285fb115a22ac42d8873073214dc24284a10a4634e499d8129053a57721fac3bb042a17b418a9577054e03541fa8481200a3f3c80580430b42081439185fb115a204442d800507320a5c24281292ee10fd68878fe5236243548db915d007e05341b8820507ea028a2e6d5770903521489c4215862a0a9c7de821522310c561dd9577054e0c5424086890602554c375875520e65de42e64755a90a41c4382c4312b1d1bae7cc8f8f1f2e3e7c02186c58b425304215468989020eec18a85ed2aee0a9c34486c520e65e9485346c5a90a419481890792936569a344c481077655dc1538f991f1e168474988610f8e03547c58f9f040a4ed2240c3bb2aee0a9cc178fb9076a3f0a18ac3bb054e12043629577062a1a24c878315862a41ba36bd3512aa91b16c1784808d13521484a462d886a01042d082848903035415383bb2aee3ee42408f991f163e7c2d08e93040a335227dc15109b2123440b448180860ed4b5f900e88d317042fc43bb8776120403280d5054e3eec88b86a5084a18e475c84252bae1f7442e822d08d25092216c3970b2a5ab21ddc065054e10b403282a70776445c032955500821f7442e9417305e4202240c065054e120427d919e8a8f08b433644fb80ca3fccb7091ce89030194153848109f6010403296e12f2e41f227dd06b10564682240cf911fc663947fa442d9fe6474ca42919e87773e447f18ff9076b10d498942a78842524415383b507aa01ac22592bf26821b5c99c81dd26ba17b4248980901aa0b6caa9822d077660e4022899087771db431c822d2ac21a243aa89e9130a48c4b3443b5854e019489383b5077660bc70243bb8c8626bc09843b58c8626bc6ec8130854f524406a83b507aa077415381290552086cc3242dba546619410d82af09690a9e21092b7257e0f5403593390b5a112c9ae84bd08f2077402494910252619410d82af05b612d415394e50f2a59bc17743b586820d8e03291268683019489480651f760c56c559554852b) (ReplayFast.packedGroup 6 0x92c0428d0101b902160428021042a021cc4b93bb0472076a125c085277608e4c4b8021042a490412581db807e23fc04f87e10fba4cbc42e966104ca45d2005c085042a002c12581db01b9092e2ec844b012e01c4347880b2c75002e10a800b04960372153c44b0c721a94ad685af0b52199c711949484cb53c48ae424b810a076e0108087b12e17ac1539118801700840429897042a490447f800b040645d4b70915c8017112c04285d92a664eec97a9241045a625c010910f007e08e435282152aaa1f843ec87dd265e2054921930311fe04ec006800b1026074c2ca82970cda1784bb3810b060a052c0ae90fd010e44d41328303283d021e86a96e121bd021623481db042a021468080dd0042076c04285871c725b9c1254085842a021406e82150042076c2f680850896161c85a86390d5256b4130821f010e443c01f814d01461f641ab9046810b00840ed8215010a031c3a08215018e0874212882309be1384b73868b008a6372345c0c7045a2fa2042c021221e00fc0ed85ed010a08547a291b121aa082c063915d2a961f84997868b236d076e0ed84688bf3311c3d38c4886af4b7c89b4295884224bc33541db852a085406e81db06ad172e0b796c483b7076c010913483b71c3c2fc85870842208c2698097042a0a5410e80210e82112c87e85cb266e1ff411c9325306e06040ce81b303520ffc394887103b643a45f28c490cbe232a394d0e12406053c59a87ad167d172e87e807108961ca489b87fb029e172a3fdc1db266e310c11c96308efb0034b084729a6f660da392c75f11e91c3e22582950cd208e42fc8021266e43f2334c07128a117e601091388b974a0c59c8599847250ca2c3c021010a4462241c43f18e50a5614a846980423ef214ac021042a3c740109139018e0a52216c7dd260656a214ac03f013e1f74981820b2b52411a042c0211f7a085414a9485042a0084042842d22f255543ee885d26061f8440a932f0e82010c9e1813b01061214006811d03a609ac903829706e25774887442d818e1662042c0211f7a02141abc215052b008478e4085804202142c38863049b4d8caaa4085a3ea50249a64021842a021403280211e35092e04b97ee837b0dc42b5934a810f340435486391016137412684830052008c2da85ad1446092a010c085115602140108643135e0854043868f01ba625c2f582a71e31021e10a808701ba021c01f80210bda021432189af042a1aa468081bd06ae37fc14a4357889618e4ad6880b09ba093424180290046288c78c85b50b5a092e125876d2e3d0a56bcb8ef8837b340401f80df0c5a505c7748eef10c64d8cad340878042085404280971016109441184e109be1c14b738643135e3dd4a4298dd1e9102160428295010a008432189af042a0d5c34780dd0bb2112c32189af2a661a9431c92d31012008c1e784a100561e1c9dd82390bda06f47e08431085a014c043442d88623e1c26d856725c10d5e1ab842d0042021421885ed00763f0c1058469085621fc98188b488d33e7cc688fb486af0084b738643135e109441184e109be637410a8021010a10b42e596e7018e109441184e109be1c942fc821d09a601c421886391f963fc4215856b110221ec99787c710e6099c1ab823908d117e632189af31ba3faa2e5c42d010a00842e585ed11b63ebcace8f988b9710b4218808500420854063872526263f54218803b204615ac215957d11b221f4440887f090a0034408932f2606074c1358083052e0dc408e95dd1fc110b621680850042085406e8643135e1aa47e1820b1f1210d4029803b2b521f3c92280b50472120c7e0442d810a008404b880b1f8102162fc80650042172c042842d0d4a190c4d786390cd2113c40595ad003600ac88b981f0b621dcc3b695ed11125492334d46d234510b632189af0d1e1a942f5803b084a18e406f842c810b1c142e58021042a021433480dd084a190c4d78065012e208c40584e109be3a2c38791a28cd302142e5803b0042109432189af042a0194354934d0fba4c0c06386690e52082c24895a90b2a4ea4835472980ca249c8d24669807641fc3fd91e4810b172c010821500ca19a406e8097010a202c1714669a69a1f7442e858723ca210406f45cb804208542e5866901b91b5e86495df20bd10b675c934d0fba217421646698bf200842e58643135e1a3c04b880b05c602142488595278a4472042c0971016521401d91892aaa0214a2b87e12b660474006932f102a12140e98297244a577413583712221172e2e585f9886200ec9f745cb842a190c4d780c70d52172c4058023005606f412685950c8626bc2e5880b004600ac0de85f904161246a2994548907093440580230052137422586392b5a1094630869d0f2a177c12587730b6a1c1c1f6851b0a824ce2126c80b0056008c014844b0c7256b4212866b0ee61db4c50824b89ba1b9c2569339090612441f641bd889618e435495ad277617641269533037a0f3c3ca8211049612b496c862511121ca22fcd34d0fb621f4adc904c8b971664aaa87dd26061f8440a803b0b96082c93995a9001a366c83845cbaaaa1f6c43e95b920e2625c84e4599834a037a1a0c0392f2d08ae41989188043085411580211e3d0a9e92080de80430a9c3828020854f008411583410b3249b40299457054e0bac8a198972661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10d463942298076294481f42258016025431c80212762021c01d880b044a080c82690bb0c3a452a112c643135e068431c93b1012a202c82f90c9231207c60c2951d0ad644220d0c09508525254225880b0c721aa41148caf2b5a51242ef9890831b00f4b99405781c613ac276816d0096112c0c696ef03565b4c1674021801605e4010805700ca085478d412f890a074202bc02100ca44a40058057025e10a431c8095089e105c269880d0076021c0108065221a068452c81f12185068682b90870406175a097c4290c7202542278417121a1aa4114812e80af021c0108065010a015c89486a50016019431c81a10b62607c4aa8757090a44ac0e8c2252b75068603290452256186c72c8e55002e456a02bd129208a44b43dc912a802f122c00b4021810e002c0d08021010a085402b8429101a076c04a949509a6112c32189af0c7203b47658f1f12aa121478b8f1503a208142eb8f1312463c020e8cefb12463c3202bc215010a002c21481a1101a021c0ed802100ae10a44068095292a134c78f81d11e56639477641d183a208142eb8f2883a33bec78681d11f0107c688481d182a21c9a0d0c215010a002c04381a103b60874010809508525254225870b1e2e07447918205077a238c2bf8c0d17ca311c18688e683a33cc47828eed03a23cca0edc09508525254225863927761a940f841a1810e02140058643135e08cc0d0816582ca076a119c095085252540eac44b0c721a942ec98908343021c010821500ae08541f68f1f077a15fc0d08c890ebe34fc32f8d3a83433d447c083bb1ef5063697a967905f1015e7778f3b076a3d02019c1a10f2e155a010c00b012a10a4a4a80850042021c01984e5121a134c2258643135e085431c831501da1c2c02b94c93146255445b9789043a12142ef82dd3076197c01381cb310e34e42a4853d0d4608e412a82ab06b20a7c0ea82032f9a082c0c6881b1246417a0eac3c102da44548848b2f04ce0d340ea4057842a002c04a8429292a134c0428021010e08cc352805706c50d3e01d963f20990c56025816d12f50a263d98307222908ce0428021010e002c04a8429292a134c22582150c720c54119426580ea2372119c21d07da309c02bc2032f9a082c0c6881b22120544393905e80ab17e460b40338786002c21483573146621c995857f012a112ca4a802111c60854042821d009a021c32189af0c7203b4019802500a2015402b95fd24e5015e10e846704ca5f3202ac04d1aee10a404a874d07fe13bca9e88b705561b4432d829f0ab606d407d40338896238c33b80330e6a1d343a9846310f621fc922930308d2082c93997f7181a31246238c450466015402b82d705120d3c3d1878e88d3119c10186d705c5119e6248c47188a1e8c8aa43c386ae112c31c95ad042a021400598a3043a02542149495004235dc0438643135e0a542da844b2b5a01346bb809508ce01d446e83c314ca54f43a687450d3e095415583590e5a15fc9958d832212080c6214467889600cc3a687450d32583c34f94c704aa0f14155835926721cb41cf857f1b0644241018af886af021c0108085042a0d5c35283632f9a082c132c18d103605441324363807611a4761963f0b4241321abc08700420214005809508525254225863911c6641c2e38315a77607c62ec824b03e22372019c44b0065099610197cd05c6206c45691088497112c2ec9533079e1d3470a412f8cde4b14b744021810a00840058643135e04bc18a8165812a10a4a4a844b0c7205949e08265093a03b432d8e230496177c013983a862b002c097804d012a10a4a4a844b0c8626bc31c80712dce21dc33980a70497013427584ed09d222dc48d8d390db20c54233412f80421a940058095085252542748085042a021c27e812f00760d8c2d0824b00760d5c101963f214e175c834450386e24d2a27ec50308d3447c88d926d20f241542eb906484cb012c0b2897a84975f341324087817e002a010c00b0c8626bc04281db089618e4ad680950852525427584ed09d204bc10a80210496165496c821d010e11a4380870706c6140c88d83ed185613f460f4469810e002c04a8429292a112c31c95ad0c8626bc12580851c4616242148095292a13a4225863909d62374153c2bf096a5cd2043c00b0496021c0058215012a10a4a4a84ed089618e4ad68643135e13ac12592d903b6385c7114265ac7e4252125c6390016641c04a842904ca52520edc44b0c7256b404a842910ee1dba010c44b0c7256b400580950852525427584ed09d204bc0428643135e08540ed866f2dd2165496c87010eae388c70b83630041076e22586392b5a002c04a8429292a13ac0428643135e092c15384690bbe076a281c2030416458a1b1cec304160d8a234c44b11ba0afc233973486c73b0c10183572f990a9e125800b089618e4ad68095085252540428643135e641c16e82a71c450d5e7358e6920be005c8c442dd8896177c2c981cb11b9092e005809508525254125826584ca0a9e38182dc84cb13b43bf424b801602542149495089618e4ad68643135e0854c8382a71c2e076e71180878e121c1c9cc4085819e002a010c6392b5a190c4d7887709d6388c96c85890d3a08e4010843500a602d43f387e9110e4c0c93991c30a0646ea010d06f0dd241c2005c02106c600847de82150016) (ReplayFast.packedGroup 6 0x1a5c1669123223a1e2c0abc57f1ae104f60ab81cb221e04f4112824b1e3908968d68fe5044a46bc3af84d5097a0c0a0e5c1cb001611a402184e51946117c43e885b282e0d9c77044e58086629406f4469839658b422f887d0fb655543758feb24da3b5a125c30f208d055e0ab824b06fe002c967846886cf037c3759017201e379c6f1801684bf30642958c5a84970dfc11381570016097a0e5c3bd059a15ac2b89093061e483a0abc1790016055cb9d928906cd055e00581cb02ae092c241c4210016360c4ee80dd0f3e53343cc82b9055619ac36e874d2862086ca34845507aa619436c97be8497002c233932b0905055e210822706fe19b443c86710b6a360c31e872d256a0aac0ab41cb8496002c0e5973b06cf071499481da8397002c27284e91b061e7c1b3879905720aac36d96030bc6086c60481cb025217120e5c1bb2976072c89c424ba512002c27284670496120e2bf8214849709640e5848308ea33943d9824a89d30374272c00b044e0dfc33696030f324a1c6c1423384da08ca270cd7117a614cc6af4309969a31bc1848c7689bf009c4f28516804f009c26f87b50f5a361226fc0271a661ea469744bd807201047a2448b9a4e35343d58d5084bf4ac412f92d6890747e42b2920088d34cac2bf8026859b15c42b591b8826704cc16644678f3e1e6415586cd0e59102e1fe840a88531024c48440d89ce227a1c8c203072103b638c80ec87e31c7425e43ef8d96002a0bdc64102f50a06217828087c716a4444432b8132156216cc2d906550f0e21e8684878316a461d43bb884a51221b1c091280d0d662128eb8851b0a343e043578016615a1a6c3d324f90c5604885be861b15b41f842c1b136057a12ac2c104a90c2e21a807a84ab0af412a86f08607054cb0542f98d9e1b6c3bf42dda2d215ac8b642cf9f9a0f8c8b542cd9a622dd41868d0883ab0dc40ea429d837207142904297855a237213cd5d70142053486b415f913a057a125ccc70f4a3322119cc911589076e6b681db1add08a65c58b990f6a2dd2112d1ad0aca46ba0a1c193028508566b88d6f0f4e34a20abc37f02ad07c6bd1869883b71e8c6b841d59a1233dc1858d30839715c42b5900d034b424cbcc91b883432dd459c826316b9065650a8a45099a24520c8c3ef1af631120bdc4e72e3d059638e876482bf583c12a869e827b401414e91b0826733c468283031a4502f605e910e804344540998021202904ce0a9814d21d503b638192ac817b391405e9000810b1d6480240659c46050a02bc7032dc5009e6b88d6d0f5634a2010c1511f6900464a4893f098e23ea005c02100ca449c00580950c72112c00880270d4a1764a9992d31011009e00581790042085478e80110c72112c005802700ae02140768087b03218a2042c00b009a0044b7382930c51015e0108215001600440138639276202544058429292a021438580570e8208741f6803b216a302c0999047090644da02bc741043a05ec02b4085804238e4008800b02f6025421494950c724ec43858021221e08540138741043a015c1f696e7089610a404a86392c46302ca24830d1855015e1f68b30804f098410f81a08023002c00880cf012a10a4a4a8027049601c40ed4027812a10a4a4a84e90465004610a80211e3a002c0bc815f010e015c0108215010a1d0410e8011001610a404a890d292a0c543858639089603b401d8021221e38e4765876f116e05b432f85df208e60ecad481c9004e072c3e88d39102215240e986a3052e0d3412a8359165d004602b8215010e02140108741043a002c04a8429292a1c2c225803b0042443c0b688e3208e56a43e887d50ffe2044997801103a60d342bf932b04d62cd48ba8151218900460089135216a04f489b415f842a021c04280210e82446482380530e2a44e202bc085010e015c0108e3902ca002a02bc0211c72021c042800b02be0254214949509da13a4010910f042a1d0410e863900960c5448d80570cbe064422580ed09d206ac0ca948b127a209c71182ad0bbe4cfa0c8c54b081a0be43dd82ab1afe24f2010c1a5042a019478d8021001607540d280650452190c4d786051a3e18e43528191012a202c140912b03e2080c1128203007631cc0c290b283e3430c0f89056845300840b5800a844b419c0de908683ab002c0bc81a500160254010880b0c8626bc10a806503aa36ac7168f59262618a47a141d5842a01940058021034a347c10e8095101600ec0ea8281045244b41058279262644ac11294e902ea0b3213cc28122da430cc6890568453002c0b48020844b01948c981bd2355075610a8065001600840d28643135e075421882252626445c71a871e844b01940d2912c83ab002c01081a5012a202c032912a834b002c04a8021101610a4a4a81d5001605e4114800b012a008410a81a5017e202c78b8f2305ba08141128f49037a3d42114c00b0042085432189af0342069478a4225a62610c479041a5801605e404382250416002c04a863900424ec432189af034200ec40582dd0452069488582cf2b521f3c858827922390b3e83881bd20f108a6105803b04520b3a16ec00b012a10a4a4a86390042190c4d781a1089603b426f84e110160134a6495ed092e143c284850d2676641c2ef983b004e34e436c81df096a1f340e382af2e8e1a8a167d05530d6)) (q (ReplayFast.packedGroup 6 0x7ec0dd8133090611348ce43c38786005c2b58643135e002c1418277027a1c64b9d89dd2fdd0f0e2b5800b0afe0a0a1b6d58f1ff90a0e6b7826f05061e8c9448d6c850b0184c469172815315ac00b800b050a1e2c05481591ae20d66a36857e81530a143c5856b015109de00b842100165a3c943972726021caca4195e908160ea415782ad0da200641f584b52fe60f3a137cd712e764b3c13740a9801602a413b92cf059b070458b857f0ee6144c3958d5d099a361213bc00b0152005c2108277051a04f43cc874d03761264291428dad1e5c9c0dd8e8484ef002c2bf80a8827b07146c140a9815204f413b4285819e10c42b5800b31ce3f1a13bc27705070854137c46729750566a6692cf303d02a60ac8d7106d24b3cb3e94bb01520a0a0fdd4cd0f321d3420b41d5910221ec46388730785055e0058fc6818b1134038878b086215ac43d82852c6621cc11c85c1264a14ec1e7401782ae44dc0ea80171136055c00b81fb02ae005c005826f222203141b88061223a0104aeb87e1265e09a411c966321de47a40a68071089a1daca198b74818b44448a7828d1e420314880428daa0221f485c87db029a4f1a137c1d502ae002c0bb911d229e10cc020877906b255f20eac157226e005c0ab81d503f702fc7e041d582ae45040ea843302ae5aa488e41d582ae002c8a7415783aa055c44d801683ab0a3400b8407059a0e0c0ab81fb06da0a3421e878b008209bc0058425221e0dc404790b509b6053405187d9106e18bc1f2879f0f425cec96782ab097607521f2d10f216a0534215426f859a055c212828d002e002c3bc826f299a030c3358f1d0b2a5e7a137c28d03f60db43c580170ad235c406181b304de3c74bbd932482af055c1468407002d055e0fd836d051a005c166815707ca443a215cb9d037234ca0abc157224e030c27b41578f16002c038844d08565144b3e91350aca055a215c78b226a002c2b2844d00e242d40a7816f17162e74b3e9630880f02fc7de43e59c4244d21b6c017051a031c87e42cda2320a3600b800b051a1e7cb9d92cf2cfa030c0ce93250cea0f946a68d4f0f62349a146c1fb0ad61e2c00b8d71051a030c137428d8ad601c422696310472118c142c44d00e215ac21e878b110221ecb1988c710e617049d383cf07ee1972137c3e51aa107ee0c48017001610c42b581fb262202fc7e341fb817e3fbc22f887d0fb64d340618f4e839f054c374405d8fb6575a00bc05d226e017400b81fb039e0a143c58475001605e4887837104de59f42038d3284df339cb9d8cc483f701740fd9046840355549408eb483f701740e78285051a3ef4057c23f087a1e2c05793372aaa5acc13787e10fb208040fd932f118e49141348dc90d0653641b687130b0a173c0c3942c851b017488c4285802e017487e41cf80ba0626005913c80bb005c005805d0312032c0bc9111050a44041b881cf1df2080c13593472a9d0a168e3918d21423de40fec04314b1073eaa7887b248a4f94790418980ba15ac21882cd019605e40c481cf20820dc422f8881265e09ac1018eea839f05e4218856b047e073c22f8881265e3ad40658f16839f54fc9f24189802e40fc00b805d059a073c06584310ad6117c43d88732b16062478a41cf802e43e20c4c43108be21f442d887f00860e0c04880532a3a5864142963f0312061c10381fd039e1f0c714847705190b3602e801700160b34828800b019610ac218856b08be21fc98195ab1e4d10ae2b590631e7254740c081852bc24332166c00b0862448c021957f228d017602e8fc1002e0b3402e800b085644048258433001608fcaaa98e70fc24cbc75a826931fe1ecc3bc825919c90dae1b595d68857406c85083038ae60baa02ec2cd002e002c2b58431085611a402e846482b335c4b9d8d2880bb15ac21898e709e208fc0308303076a1d3c22f888110f6231c92288731b924e9c9f29263291a1614768805d0b9e22844018159097a3f847ef83db078512f60bb825916b90c0e2b58431060511a60058017059a10ac21284691f161e2c218856b08be21ec439958b1f4612f40d99706897b35c496796d888d3005c2b582eb207d10ae218856b085615ac1758fc686b30d642428e84859b002c1668469086612f47cb90930ae2639a25ecfc111224502234d01b2426224485042cd8ad610c41668465b1ce3e22166c2cd008615ac98796cb1f7d10aec738f9c86cf5afc8c242cd859a002cb16830388be21f43ed95551f7102167f79077112246fa00bc0cf010a3ef404280171f723f0400583031f1215ac021842b10fa21ec42d8873072a562c242840e860715ac7ce830301aa3b92181d51d050f06040c28900810b0c0c2db80d5050e411c1438303010a585478e4303a2320a1e14385eb01be4474005856b2c5a639a143c0d500160a1cbbc97731ef242849369222850f03541438f4920e249b48e14287886215acc7341cb80724c3a09ed2cf1ae1005e06a80171f7a072c2db813c844b577c44b958a8397446400bc13d0bd6072c02180df002e3b34b5f8edc802f3f042b58fbf09aa0c447c48dc3002d072e00582cd2c5a072c112845f10fa220443d8887112a21ccc738fdd1fce3fa43af84d50f160a1c125c7b7097e14d2112d1c7232a46fc7a78fef0ebe054c01d846483973ee400582cd2c5a089c01f930d0296) (q (ReplayFast.packedGroup 6 0x2fc1e195bb10f6491479280b706990f0e7b7909718c6486a1a6d0ab27ca48ba0e8d13f020600241a38567017e0d3410e82d7188607040d981c5156e2e8c60c81d1242e3df440b90a283a325fc4c0856708c622043e3887d110e0d64242839f18960f0c0e88f6e8787159c231887f260621f444381d12b56425a0e8d7e103a2092439c86ef10aa55021acc9551866165426685fa869b0b5c6db43478206409c89f870500110c46b63934085af080c1028f7c8207040c06582d682070b5c89f8009020610c403085671e36117c43f930300c202fcad590448247018440b90448207048c9df810285a349d429894d882ab167c84a4123869a0b5c89f800902060f4c91c8a650b2a02dc2b381233186414440b8f268247412471f8137228d040e1a682d7227e002410e83590ace310c04d843108be21ec43f81bb038206cc0e292452606156c59c8ab717463064117810305a20d1c1808377109e212c42687f91006048c0aa84db2bbe0c446f9904d2bf649ca1acc203040a3c8a1aad75d103a20921a6c0bf05ad0cbe102859f03ad0b5e004913f05ae0cbc38282cc865f0f543b8431f8ace639a174c59f26fa49ca0e1d91703850b5e7e48009227e10c4c0a8f28859b01847dd42cb83b25cfc07e42ab82a658d4309429da3a6129c57d8d65099a3552146c6d131290a16118899084fb167cae9427787a6595207fc11d01fd097ea22934c849f01ac1f086190c1a63ccb0b412789720abc0934009a202002489b827704fa093c91091c504be3dda127c27d04ee0024127914b017e44747908dc12095093e127827d84fa44dc13b8009229602fc790926d209509f613b8009043a44dc13e820504622fa213ed0171eea4d3417187db092221f42ca9725278a483a13bc0cb229a09dc127d1370012093c7e088d7223909de0659137001245348a5804904ee01ac1ea8a0330960ff49a083c9298e0f1213bc0611c163fda12fd757007a60d484f424fa386405cbab80412f2e4272004c0092201084e24d84931059002691491370012559488e414382520232004d13700124efc0f04009a26e00240a19211017e427c06588171eed050e0a18009226e032c8a08f212e4a21f442d94f1223906960ec97628287002489b80bf03c20f4c91c859514ca02dc0a18eb1212604dc9094143a47216542b68212816f0f4c2ec844b30f60a8a004d137016e002480c92111eee00e40a191c52eae5afc84f4143a03201848f380dd15fa097a004d137016e00240a181a5201a3fa40c68ede834b069412780392f2e5b848384143801244dc05b97571fd246e41378f48801309dc89b80b701ba0f4c57e95f103b209f48068edf2036165cb9288d9140a34ec43d80092e2a06ec26981431f5909f60c5827c80db12d415782bb0332534c036427da42609bc7bc4277a26e02dc0308ff723b63d5c137d8ab269902de89b80b72032484403091e72aee097e1379226816f44dc12f80c32aee0f6c13b827d047e02dc2cb955517ea5acc3f0859503f2231c2948626816f10d4175845f1bc2220405b887a84fb406c415921284ef424c7cb90a104df10cc346425f83c244da10dc87b248a498c0009732842b169c09b4213b186453a05bc0b7265e231c39b41e180c244aa02dc631047e11045fa96b324c649d497394d92cce1a040f085ef00b60d54a1641cf8fde0c52099c76303fd04be3c5856904dd02a600b80a906b2084a054c00b02664b3c00b8213015251b40974159869a5f3c2269850825f01842b58d710f1616c43ab800b02b2628c4aa812f23c10566005856b1ae21e2c14280610f121d5c0ac988d1ffa46740e791e082b30564b4392571a520ab415582e91886098c12b8cdc842704cc00b8213042a086c33281bb0ab5086e026990b0a2615fa10ac213001604cc96782150f160b3210ac215042601840058133259e02a400b81c50436030c12f87730a261cacaf498cb0caa45cc8ce845506e2137a12fc57f0425086e10981b3038a01840058133259e02a421880dd012e15fc3b9850b0e5608741b6825f264a11341c885170cc646443488c08842b084c09987790afd084e005856b02664b3c00b82130ee61cac01381b11b1213840ec95da8427002c2b580a902664b3c030826f0f121e2c109878d0e220be410a807901863934b418d6d004e06c40df87692dae2f4c58285e319ba040c16b8d6904fa1fd40914215ad0635b401381b1037e1da494c8bd3160a178c621810305ae35a42f881e10ba23afca1642138eea1cac0acc3011ada009c1978329063e06c40df8b8b19f6345c5e98b0505961bb41094133802e04ccc0f800b02b216c40548643135e085409e857f0e2e549c4aa8e8502ee151a10ac061303e18bc2b5800b147a290410a81db1ae25f843c582e5303e1044210829d23c24fd4be74133801615ac13b878b04de02a403083c307ca005c210800b02660a342bf4133884204f43cf87a1299a5cec43c82b9055619ac05394ef0436032c099881b1832315c3d88c5887cb005c210800b0afe0a3409e879f0f425334b9d879905720aac33589dd0e9a50c4a7781bb03f6148c241821b026611341cf8d4923310a0ea27839f080909de00580170ad60a0c13b804d0afe520c09e8719010d09de00580170ad602a41e1828300c210842bf8277027a1e7c3d094cd2e760aac33589dd29de) (ReplayFast.packedGroup 6 0x53c26c848d0ade1402127d00909be13da0e8d1ad239e0b9c8fc408b871e0744a6181310116093c8bd91830ae2030c83080cb05d63f5a127c131086e0e3c0e880cb0116030c2b9824f2aee144c7e2424f87aa0a7480f820530ea093c613451385d6639c21990a883a310dc04581d088d701847fd90831122477a21bc08b2275101e3ab855f0f5e1ecc3d285211a5e2ff46c2427b80c244a209ec57f027a11242a083c88117032c0458fb7071e09eca61846a84f704c413d808b086e64642898fd101863e2c21a845f10fa4bfc3ad97db0c9a3f642cf84068a2709ec04581313232030c01f930f20b61d6c01f9344886f09ec045843708d709ec0458285b23200fc98780610186415a13dd0fd01170e3c098808b0a2609ec235841f256e1654142984b2aee15ccc618fc688d7144c166808a84f7144c0458131071e11ac061827b1f2a10d42b9845f10fa220497f932f118e1f1c294900f2aee404c11f8ccd2e4114a610287230b3e17ea13dc3d504f64d5a235c513011604c41c7846b07c201847fa8ff926be167c9ff887c88d7144c045813103fe0e3a13dd2ff08d609ea0ffc0611fea030c0ff4513811604c414ed49b2aa90a3621a84311f2d07fe0308793086a3e42045c129071e1dc41f08049026207fc1ea808b2906144c0bb84992906107caf6828d2d8612cc14e8723162a356c2608d64853b0a748fe4513a21e08dc3ae8ac7194a329c26784cd1932144c649408ba3ea1c8c045853087cb167c9fe41ff825204c427881ff071e1d6c278804902de0f9429483e10a5640141fa82050b3e17ec94593fc8a63081413e928718ad14ae2b7875b2aaa1f843ef931b24f24ff4b75859f21c514a60248c8b1a9e589419880f501f2007424e877b0e861f2424544fd8ade13f2127c049049d13f63ad803f2aaa4ccc3f087df07ee4c6c93c84ff08d711ac9fe41ffa21e1d740ff438f81960e3c27e81310a523fb498b80430ae63e6caf196db2d9e0184b99887b090a2bac7fd901110e65b24abb83db1f624094baa958b0af24062294d7a5007e15cc98788a28a1f0184bd291a6871f143c1c78fb88a2f41dc2b985158866639a1c7c50f071e13f418181308a1f559427e41d583aa117a27ec0cb22763ef43e291188817169ca8343e582de54c40719705265615fca45877b1add07fe3c081fe86f7169c2054133847e451a098c0cb227e04c4061813300164424030837b292210841f28f9f1ffe40a422483d526824adc11f923b19a10f96c17818b21590dee061910900160dec7f886b51f3e40a4c4e80012d7e55f480a848509ba15e48cd437b81864424005837b09ba15e41f284fd20a50f968e688432b650dee061837b20f242b4b1b909a86f710d488484fd243e5aa48e6436786ce459a185c043120909e6246870c826744fc098813304f24dcc8a4953101860c2c1ea8fc902de54c4061882b266a40f21a3c37d06f60b0a185c0611ffe4374843814f061509e689f80c3068e030c7e4806104f2143c83c804111ae598c1f2450f886a386489242799ffe421cbcc91aa826704c4a98913f0186445409993730f02008413c90150616426a13cc0c304f2409c85596af2cc909e63b18b9b037615b46b74133818644fc1a3813304f10d1e81390ab2f32472a13cd13f00c209e41a38ffe84f3445489f8131018654c409482790fba1f6c42e887d0a1e05c4adc9079207a01049bc814d072a132c547450fab72426a099c133204e5b848e5413389e21e0409991148a17054c99e83f300f514260209797212d0d1e11b8c8b07b6573c1a344fd847e609226fd1f9029e137a27bd1f923ae237c8da44e9829e252a26fd53121cd093e1278730897746d425d919e879b0efc34c431f8186411a098c0cb0012002c18f82db02620b340988fbc85b704a416d413180120c7c098870500c2002c09482db225504c6004831f079a04a4a6198131d5e04c21e6c08f00120c7c1e6917722ea13542b09177001645f421e949122f204a416d851522d2049c1c284a7291e219c4358839112614d433d8d630bce33621e6c0c300120c7ca4884de85b71084a4883d5257e4adcc32806b092a16b491983cd168a0afc16d431fa2120c7c004800b09d2407481495bd10f649140618f9f29b206040c287851f6913bec72901289d30c7c80544e580c25cda18fd13f09ca447489f8009063e1396004800b00825de4b31922a863f002cb16831e89c310d437a44dfa40e002c9069889212112f6ac8954e86cf01041b3906289774574973906c893f41640c290c488ef578486544698db25cd49b8446787a602dc532416b80c2415c8b585672a3a06140b590c288cb018487d443780c23f32215c3d3093d0026004910888175d04aeb4407aaee3f521fec203184d016e99788c7248a016a004c3fd001244921fed1592aca44fa1f2d0a72aee42b2016c1810059045e3188116878710dca6e434d856e0ad403b8806868f16e411b8ca085af56649f242d1891a50649ad427780c2445a0e7c383039e4f920d2c3c72b4a0692081c2d106c500260048103227e0746030912e80130d1c0658347020644fc00481d107a648e42d5804d14ca09dc7c180b70ace118c43d9245069907461a381d1020644fc00485671e4a118c43f930311021f1c24c821d05ae020c1ac922c83a30d1c081913f001207441e98a65016e)))) (q (q (ReplayFast.packedGroup 6 0x10410a41d1810a06240a1800b03a23f4435a971083a302140ea81890286015cc8c800b00820d9c0e88433261a052c0ed41d180c2093a0c4c1d5010a07440c48fd700c23f34abb8ec71fb106260e881d5010a015c0c480610f8a45c20e8c0851f9e1f148bd4163af2a5382023c1d5010a015c12e800b2212050c0b1842503a23e2c7ec950110fa21ec42d886502e2011c0218fcd072a579424296c318f507460b18143010a075402b804100c2011c0e841638286021412e800b02c60c2a12ec08504ba0c441818fd6862301043e2979720c10c0e7c584352b6d097602b808521ee07542f58e5f1cba41647e7917b22121afc3ae86772aee45a4020809f2666541cad987d90c6618d42d18489248a219445792490a4a228412e41d5810a43e40658303028607540428fd50016548c7ec430b8d6a3f447c590f7005a13ec7d143038286075404280cb1f163f547eb8435008657320eac1d505fb021487c4215af2e211c100c43320c5075604281430082440cbcb88d707f2002c83041d1af2e415a0a1c08521f904f621884e0810b032c09e8fb9018604f4821813d028602140e882150f9610d417e830307b6448c89281d504024474aa9910a8607448cc44911e85fb015c0a1813d03a21afc10ac00b2aee4484705911e83a3446409ec143010a030c09e80570196030c7de830305fa0f6c06586b51b863e247e381d1042a3f147e481d51f82554c0234303aaee0bf67e183b51f1104f609e82fd2f4a414a17ed82f027b030c0a180850b9a0bac89f913d08ea04f41009553221d050e0a182fd01960b3439982fd8186021417e83030616554c140806131ce44cc2b5912a86170bac04282fd0606018400595650a1e47c2181c3030016554c89e913f027b04f482343038f8a44ea17ec2fd221e0c0c89e8475040244fa181c00b227e010404f87e1263644ec2d397b6828709dc88c408b8ace471a023c3db0286011c304808a85fb0184bcc97a5210d0bae35f8056808f0f6c0358047025205c4467814328f218240ec97be82fb00d437081cc810b032c061817d010a446a14ec4352b7613541b1887a810b05f47dc808502fa0bac14e818b20ed0bae042817d00c2002c890829d20d655dc7059072853b20ac04241d58ad6075202dc05b013d076e094804700d6076a144d82f20f9076e0a183db0c12076a10dc13100ad076eb2097bf089212bc0ec88f901ed05f60ed8fbf03b605f400580850082086cb31909884375e6404241db89020212016d6c90f0a121401641d1847e3f1a0c4d5770d7d05f604281892aca05f20c4c0852aca5b847e2417d8a124042042c0cb2232030c0428fbc81171124b204085a08e022c02b813102fa02140a1c0470285021600581f9010905f600581d105ce449a09ec0af226d022e89a808b22761d6c20541318d86002c360405b8fc2016c3ec408ba232022c805408d8016482a045d6e123f50216aeb87e1265e099c23a913c80af021402b808b001604c400b80c3011a032c21284dd0af243f409e8fb702fa441a09ec259027905f6bc297c6811b032c02b8fb700ae43e402b808d02c7643c87f408d80ae3f3c0458131002e015c8ba84e9096e457202bc057010b05f40458421256e002c09482db30ca1124188405782fa01ac045800b0262005c061844902ca015c04280cb0af20964046813d8f9615cc66e408d89ba15e4212808d027a540443e87db10b64ee47c4413daf4a3e72046c44909ba15e4aa984250c8626bc046823f1342337403484170c760d6c25687e328fa058c0dc877305fa33146728289197d02362b995e310fa5e147e34085819604c4045800b002e05f402b80850866030c09e808d06160d4a046cfb90892086c023812900860ed42b996db201e0f6c046964115da18343bb413d81860c0cbd28516810b030c042813d1f3a643c84c413d89de01042b9930e80af022c09880170186002c0c480570196554c12c8475045a319a02bc0cb0186411c0c4817d0262022c00b80c303b611241ed8661226a06240be808b026201ac0619119047e002c2b7848d04b2335c66e80571d3e04f20edc2eb03b641b484690890d9201042d0820505390bae7f2900520020fd42d0820500860a762468cd283b70a74a9881da853b1d548d641dbaaaa1f7c93c823f266e46c414e90e283130624045417d82fa43ec03081da849f415c21a84e483b743f40bec0c302fa0c7c030904482fb022c00580ad026205f4a48831f00c2032c21a8049049e520c1b6823f03b60bac7fc8fdf040a15cc28142eb886a0184065836d047e0baa127c0612922093c1b598891f750dae03091dd11223fe2127c061049e3ff218fc36b063d076e00584212aa61de40bb825908aa339424189a103f6101c0e281da86d7022c0be81892922449c932913882fb04c40be806101963eec03097a5222d0bae97e846082fb030c82381310116005c0be9553221e0dc40658189047e0dac175919e86d708fc973984f0fd90bae1b58ff282fb032c0be421b84364e820bec17d00c204c404580c300160bac7c8907d210a15c428a42eb82fa0184c178fba849f22448f0417d8196022c09880170186002c0be41d1a36a4024b7091f882fb0744a98817d049d07467c9906d2dc242220bec1d11fca40047f9804302fa4b9a0e8d55503a21f643ef924524f212ec97390d9053b) (ReplayFast.packedGroup 6 0x91698f8fa082873e640a18faf31da405a054c0a922460786bf88fb88153031c05441cb883e089c3bc817705c1050e2b3901681530124054814326e609ea0a1c0a90092050c122804901524dcc0e581e124da450a0f0d88d2289072e0a181cb2092414426e86312a9e21f43ed92ff278e052c0e141cb8682050e9b98fbe815302a4030904503c2159c0e582cc8153012410f814301510916bf890508387107c24c93c52802148a0a1c2b10506070c0a18f971f3a18c4321813d277e56f443d84570d723e7c7cc8723083e49bcc438f8714ce0a820a1c283277e050a0e1c1c31f3a3e34be58f9e83870914888901b203a1d743188573131e070a122c053027a0af4ade887b248a02ccaef8244857b18c409e845d10f64914aef8567278a4c7c2ca8fa51f6a1d740e1428385623efa054c0a905064514158931f059d0a0e15e8779044e0dfc63881770ef24c7c096c421272e12649e297eb080a0a0c417812c857b62347df813d08ba21f443d87db248a4f1c0a5822708ae1a5c995837f057902a60549145027a117443d9245209e453450c95df2fa9059624c8171278a4a7c02b93ad0b6a16b499d802502c902a605482b1827a6052054cfbf05b612642108171278a015c2da85ad004a0394175876d254a196433294c901520ac4a77830885d7148cbf5816526750b6e7df849908423c42167cfb11f364064aef924510f6091c23142bd827a115c2bf82bd2132424c84a909b04161c8c3c58d751a82188462442bd80a6497ca5442478ace4062024c0491e2a01242328247009243e2123c049057a091a0e1c1c308c50af605f82bc851311340389325286606640d58288857b5c9443e87db269a3eda156cfd9018a3f4a137c04f085507cea69844d00e25b9c04b8257055a07cc13742999d764dfa144c04f03b2309425a4285a9c600d2137c3cf03b20de20f6c44d00e251444ad832b03da0d7a123c049048e40fc477821f00d6097633b926d1cd639a42f94247809240fc02488ef04ba091c1e992390b2a1b1c5f39104848f091c881425d91de628c9369102849f491443980b50a6a08e4b8b4201886a0802123d26d207d086e0308f1a8093012406382468423013cc1682ad055e108410d8210848f033c768882b1dd504a601283ce80cf4d740944057809e55bcbc094ef01f9012602b8067009100b63a8802c80cf031c033421b809e07640be84b4825310842da812884230f3c2f197f31225075624a84b483874e1c3224067819e019c0c597db1f91019e03397f11f12050e9368fc280cf019cc468fc5311a413c0e18143311a54c48a641c38072158c9874143a5b642f2033c06700c2033c7dd4129a8fa21da024c0c700ae033c09481431c9a01246f58053086a00ec123418980c244c2054c457222a02a488841438092050a093c1c3024d050e06781d524da087c0a18189024f112c1e9935d024d07fe80e95df1f690756067821f24da050c0c481c38d5a113c1e982a30bb24d7425884ad322e1a64969879504224eac313418980c2374c6eb85f28287378c6f385f2825b0af417f4129819e09bc7c441278d5a0f4c0e1408d8eb63e7a042d0850016420a035c3d3247216ac5328423012a0a8c05b890d07e1015e06780571f71019e219861e80af3c640638056808f115c0234057a0860126b57934c808f002c891402d8ea6105a00ec02d04364e3c00e821b00d6032c1668733003b0074023821b00d6032c0464047803a049c10d802d07c25244024917b22ea00fc27480a30fc21f7c98d9279008e1d6c88440478c9a19242ca83f726ce0eba00ec21b00d60074030802d2922032c061808500c20a24030882b210e00fcaa1401d843601ac00e91cf005a086ca48806b23aa0f8427e91d8803b00b410d9491024e030ca98801d211e4224819814f01421f7c93c98e121210076023801d2269011e016821b29220baa00ec02d0436524489d80570436049c227804702de04a401683e100920114096840d00ce16cc30a9343003a008c07b8495074a0a62096c4fd1d5d019e016821b07c201241d7849d092a585c2018057024e113c21d805f2a62011c0b794910196011403381f90c1253e411c86a30f2a1dec11886ff16a244fa033c16f025201249a1801d00ce04b449495a2824f015c10d857f005a01ac1f08047009204a40b7812715d25a34a2f801d01e901ee11c85c106ad011e0618047043601ae01694912aee0baa023c02d0286032c03590fd008e01847e682cf00f5050e9c7821a811b01841428fcc80d700b404683d500d606240a182ea8313023402b95770261050ea488421256e04a416d85ad268611249199340811b015c016821b011a524435f408d811a086c016949100fa01841f09491271e050c1f0938f2922032c030818903aa47c48ef9549261659920eac3e1271e5244065806103aa06220e8d33d07ee0aaa046c733043600b49c780cb221e0f84a48804903fe02f405087e10fbe4c6c93c913503a202320ffc1292a625b24bf489cb0afe517c574408d811a1c9487241db89325dda0eac50b225107460a9975d2fea14120c4c0611ffe07fc7fd4143a32e44543c99112810b11ac8f8402d81860bf4065802c808f10bcad8402d810a011c0c4800b2212050c0e8955303aa3e2c35a8fd91fa615cc22c887b005a21ccac58fa283ab062404281430016)) (q (ReplayFast.packedGroup 6 0x53402186c50b425b347c240b98726037c09c80b8829b3b7c77c862d01bd050e02e80cf002a3c5c02e801500263b440a68457018e3ab40058142829b053478141398d6604e209ac05d019e004c09a80150f8a3b4209ac05d019e023402e80150026087c09a8f24828712f47934135884a15e426e80c702e2466ca5393190eda115c10d8493084a13741c98449230e0e343738135082e16a42c480232c4d04d62249187082e1b9c015820f2eda168405c408d80ba033c04640c19d5a3b42046c0151da2023400a81350025023602e80cf00260054046953101823b4209cc0171dcd030622b800b0b0655ec25e87db1ee25a2c7bc408d80ba00540098f0308ae002c06081391dca01040464139818e12f476e82791d990306784814f02a23b5205cc0df1dc102361868f7080bb005478a404b8286029200ac01307260054025808d0182442402e80b90b4e3b2205cc39308ae0a948c580530ad6578ca8e887d10fe061442d93030316432a046c0b9043e15e404688f300b9023605c801508ae004c0259757007a0804abe84852ae6615202ec01508ae004cc2a804b817201740e58015002604e422b800b0726442400b86c102ea00f422b800b011a55f4242806109e2012c70f865f0a3e5fac0e080f7004a07640f5816b22d907ae1e786070791072e05f805d802a04e405c801300ba115c005808d08ba21ec92281cb1fa63e2caef83892719072e01e84570016085202ec01502720184009805d1f9a115c0058061011a442416e931080bb005409c8457001601748c68fd9011a004c884856b2621017600a8457001604e400991092a0221f402e82ac827304e400980150172115c0059573017e121410091092c322174beb41398172005409c801282871094228809700d2002cc3398368273554c87b842508ae002c74e9531090a5864884885d10fe54047ec90cd029a234205cc015017243fa060c457086a10c419140b9831a004a046c43308624632018c433086248aa00ac0c7019e004c018801508ae3ab4005813d1c3100567c48031011a004c00a8053051a00f422e957d10f612149228fc12872103a00ac013011a00c405c828d007a072cae68143146e005205cc031051a023400981eb05060234009821f046a1764356844b007a02e400a8239030204e437893bd0d36105420886410f0e20ccb7a817101820914291855f0eae578ca9c887d110221ec42d8895248a0e540ff84cd0f6d09160b880c10a3908d680d8287002907ae76381cba032091ca8e8181030a5c22018c08d002600c475681cb084a115c00584dd0af25e1443e97ec839710d4756842509ba15e4bc2845a80633e2404680130af200c200ac4352a3a57dc00a938c806305c421a803d006255f408e8485099603e4bbb82352a3906de8a2800b228d062e0259368811b033c00984570316002c21c80c71f7e062c0098457001600f404696bf1f35023601e856d091a5afca78808d1d19062e0638013031606dc8a3980f007a5a7409e95310d1240ea0dbc18b002600f435a859a831710cc0098e1900263efc219969c8173014c05a953f00a600f44b080b5002b132cb8c87e68027004c00a8f14815312b40db4015802643e400a80bf0151005605c80130152005423284570016062c7eb934d26e61f6ca39918a83173edc57e934d0fc21f6c98d887d26e611741f984310c8e167c8c440b9802a02a400980b900c23f34bf8917282ef63149cb40b9a6e64efc10e96e7089a02e404b821f009e4e5c9e2817702e2513a0b2c071089a60dc04b84dd2aea1a441e784ad2dce1a1ca3e87732aa61b042a340b980c2059405c8fcc82cb4efc0b2818b0b3e54b20c5ce0b1fb105968c8818b1fa904fec1b83d32ed6177412b8365014902a600980a9002a40fc09f867700c2059472c8e550be5059609f821f025a097209fc13f1bf60594043906082cb04fc1229062827f018409f9173048a072c8b8413f809a04fc9df821d02ca05dc0e5ce2b010d05de22b86bd231e0024391820b2906315a0b2c2450d8d04fe09f84dd035e441209fc09508921374aba820111fa1172096c41f10ae0a8c1e9801900461c741d59385016d02e60c591728153004c477404982ee5b0a00ac04921fe004e00980a91e31004e054821b019e02a410f80131da2049c22b800b07723c8a009c21f0152012478f801500264f149cb817101723bac04b844d2dce513a05cc0c71df9005600993bf26e6031c77f8efb1df218c4ade887d25fe48f2009c013263e05c400a8f2501720dfc1138779025a31c205cc43502ca157cc734015a6e605c49e284991b1e3b8c0e585b50b5a015c99d81d92749004e9e28595277e4c7c9b980131c163c8a009c435012236346c58ee11d9e3b9476f8567030a136c31895bd2a3621f4440887b002a003c009838725fe1ffc3e3924510e602e409f97b90a7214dc12182410e7619f425481ea85433a3c0434245a78a1654a9640a9819e031c05482b1208502a602480a9048a0a84030904505630d0412242a188ae087c093800b05420ac4827937308ae002c98f914d2b3a42f2158c21f024e0a849b98e0b043e049c826843500724fbc8a542a188ae002c8a28e0b228509160248fb9018e0912141c0611fee159caf1887b248a4e34aef81812bc23ea2122cfbf26e60a3422e887b248a3f0412295df1f11) (q (ReplayFast.packedGroup 6 0x12c0238015002660dc9a687e1265e08e4134819f0fb621f4038844d012e60542318105269e1ecc8e68157246215b48e0404b802a0782023c0610096011c78d404b80c2011c025912e80af1d84457404b802a018402384570016020c0258057054246a2041c0150026018402384570016015c8f0804b08ae018440b808480af012c023801501fe004a025c047026a011c03097f11f75011e0418057008e012c02b8457002a004c13080dc8097115c005804b31463c9c219801500263bac11f8015002604a479140a9886a3bfa041c0471e49015e05f8047135e3c9402581390266015c054804b08ae002c0418457001601c42268097002a004c13081ed042205bcb739325051258c40d59321079e07bc06080f9256a2bd2099c457001602a4c1b80838472020c00a80132b1e3b84094c2052e1d015e0548129077a00540098261045a087422b800b00e2113402b8239264a58c40d894b318f904a60548457001660dc11c80578106015c78f40a9b11a012a041c015002610cc77283912509015e00a801304c21174b87887d10361f6cb3282051dc1012e00a8f18808f011c0ac808300ae012c4d780150026080c82780a91c96021cad5914d26065d2a054d65922ad021e04a86ba8107015c0258083209e49b48a84083808e056402b804b002a004c82789af00d660c40544057808e0564041804d02e605d40438499035e015c38e871b081204a2053c3bf0aa5020e0258457002a004c005804702b2628c101804d02e605a40b28133209215b4b92887d110221fc44387c72606020c053934b02d61214266939d12a905ae82582492081029e00a801308ae002c099804702b2628c0258449014d04ce40b8132814f0254210806908ae002c00a801302ca098410e8203009a05cc12c90490ada5c94440887f0f8e4c0c041811f024205ac0538c2082d7149c13081bb0366071436081a1174630641a8818f101e214c1ac968f281e315c62c872306260b4a053c11d014e16541cf85fb099a30c2053cc43002a004c04a8c3f17ca4d2c05386530cbe0da459a9469188e071c37783130a9a1fdc624416988ae002c023815931460054009826108ae012c10e825904061b045fc4165a09a08fc8a9415988ae0054009826101ba012e05f804a82af5c74349406da90636f2025c04700e201b442b804b002a004c130814d88ae04c40a6406d80960054009826108ae01b435e814d84c208c4101808b843a2fa2036c06d04de011a036c04b008e01b400a8013306e08e4038885722a24a0c7e2406d88ae00540098261306e012c118806d05321af41018be880db012c00a801304c208c402383d304c2115c35f8c8a809702fc0258047135e01b422b800b089a5b9c04b808b02ee51bcc0a9012811704e4045414383be071a09cd6e7089a025c0bb406d80da012c02389af002a004c130821d0406115c278800b00e2113409c8495018230741e7929b0511030624e84950016013ca51839f00e20cac0604139809e01c422696e7012e55bc2d68139079e07641428288827355bc0278421012e531c91d8035286658c407294c90e8a13e2060c421012e1134b73947d082e002c6bb86c1052901b60258047135e5f3c1e995f108f2115c00a801304c2002cb73844d00d9012e05f804a811710ccc0a8fbe809726bc023804b002a004cc1b823908ae002c7e39337311a454a025c0c1002a004cc1b82390096022a060c45700165b9c04b8015002609840ac81648117597c7df404bb0920054009983704720302023c0150096448400a8047002a2474009404b817e0054890801508ae002c02581e12c5a3fbc04598ee8097115c005804b002a004cc1b823901825c94aa791be818322049979660815342a440b921a80bb080c2484015aaca0052018c5d908964fe4ad284b4802b017400a81fd2aca115c018801504c223a202ecf250063018402e80311e35017622b800b00623c9c06081790182050c09c80a900ba00c40b48eeb1e0608fcb3995bc815303040a184570016190c4d780a900623c820a1c03109023c7a09cc0bf0183115c005803101823c9a062c5c1276d0306bb98ed10063031400a803101820b3422b80610272080c3218911010b02fc042413980c200f42198ec92afa1654242817f2ae644348959133040606f209ac06108ae002c89840ff817e0184c189044818b115c0058135027204f406280c102ea005401e845d01fe55f209cc0c50182190c4d78457001602a621280950892137420b863b00d205d42bc835b230e02a209ac0bf018903fe242887d10fe204498180fe818b00c409a80c5002a0304aa7887f260621f4408803d086655f4242817501fd03160628015306204e2062c0bf018903fe101961101fe020a062c03d086655f4242954f018210940188e9d1f8203147e4413980623e2209ac45702ad030609a80c102860052060c0c1006200f422b800b017e5ccc80940c1806210cc01e80bf2eb100c6018806108ae002c0609130806304e4018803d2f2e56cc24280c1084a115c00597791d3a4282018d34d0fb621f409c84570016012c70c84630ae600c20a1c433306200f4abf90488273030409ac4570c8606340db40c1807a598a046c435011902e6048863128d6562a046c4311df1017602e80150026023409a8143019e02e444d80c08173226c22b80b90016) (ReplayFast.packedGroup 6 0x190c22b806d077a15cc00493bf0d7901b62b693730251001e036801500260014023803b08c621f443d87db25fe491404f80a10002001c0a583f709a6192427a807b24c6070c77b407b83863dc2003c0470076118c43e87db013e001c047807a80db001401d8085086610c47bc9351014201b40a5814f03450216c73800480f7546c793406d821a3dc2002c00500c200ec78d400580f601b404280050097159c01d8f20800b00ec046845f11021f1c997887d10224bfc06080870152055c22583b31e423c8c0238015002600ec6cb8d930096167c10283f70c5e18cc31a864d000a099c379823904760252054c01500260984023864308ae02a42b986bf001102a6060803b011a0054009804708be220443d88c7248a3c9c0818f20810f00ec1de8086812b19dc2fb85c10ba61a8c4508787115e128cab34087808e0054009803b011a117c43d924511024cbc43e881125fe030404381291b2a3c846c98d97020a01ac791859f040a4ff4002826b04ce0b1c1a2823b06ee213c3f99671030e02ca043c0c10076011c00a80131e423c9c14e8f1e80db01ec01d8ed10152112401d8047002a004c09184dd026a01b42af9187012a108c402863f04c2190c10e9573010e4fcc022827d1b6901b6054813500d904a601d8f1e824702a409a803b123e01b207fc03b0ada3bda036c03b018210d422f8f2310fa220497f932f0f8e01b2060c03b1dd502a62118095089200ec02380c109ba05d498c84170eae18bc324931b1102553c054845c818300ec07f891f0076011c060859f1e4503fe01d8047002a004c1e992390b2a03042b68ef71ee236c409b40c18076011cc618f26810b00ec768407b807602fc768406d8bd6011c00a801304c2115c2cf8205009617dc133862f00f5012e91e80468077012c00a801304c200ec0238643029900ee01d926d010900ee05f8139017e030401d80151d12004a01dc015002601b402380ff1bea37dc01d80872b7a412a07fc04b2099030604280bf24da00540098047209200ecb924085817e012c00a801304060d3a01dc87f260621f4408820d00760ba2036c457008e190c02580150026098435e80bf00da02140258047002a004c1308643043a080c2dc8c4b306253d2042c12300db02142138457008e190c02580150026098435e821d040605d4036954f2a5a21f4440859525fe4cbc4aa972104d61d5c98c80092d1e1ec462b406d802a004c025820304c20874042804d017e115c02386430d7a030407f806d001103fe9b9808481830054009804b0406297c8524085817e012c00a8013008e0214099954f10fa21ec97f924527ca055410b4085802a004c13084570096011c32186bd0406087407f804712fe26042b697252df6310c43e81bb25fe2ce427a97208107098410e83fc8097018404180c10252012c042813d051a04fc0ab82831f21055e15186e5025904fe0418129027a00540098061027e3e4440b8ff4827f005400980c1010604a409e828d010a06b422f887f2606012c42b80512c2104f60308083025202140258afd1f7502160948457002a004c13080dd027a04a4042413d8252012c9df80150026011c060812904c2115c02583d30c8608c4bb585dd089a01c40ab96310d7e4cac64c4129825202fc0608015002600ec101813d2c7e10c400a8013040600ec0238e011bfa41e42b395bd11b2140c9a5970f10fa00341a283731022075c0e995fb0b4a57d209ec0150026080c01d963f20e104a605f80c102520a0409e845d131e0054009803b040621f443f881126061df40eb413d818204a4211804d00c2011c13d81ad08c621f4498913282534efc1e98a65018202dc06080bf07a604f491c85950252159cc618046827b04f491c8595002a004c023845d10fa21fc97f9303042e56ac8504123802a448a060c45702460054009826101ba0304091804b07a6020c00a801304c260dc57e976b0472170409f80150026011cbe4901304065c34b924157802a004c02382610c8608c412b98d5002a004c1018be0824702fc0ab8095024613740608449084e105c317817526321d5c00a8013008e00ec10186492c7e4c6cbff907882af03049df8123817e03040918135002a004c101803b2c7e04e600a9042826b176400a801304c201ac1e982a9056a1b4c02282190e5e18aa091c0bf02460054009891d002a004c83b8817237d04ce00a80131d124262091c04d01820f4c21183ad0b2a02fc091812981fe451a091d52d008d03fe00a8013102e4142060c083002a004c03080ff0182048c7c898311ff9048e091842701fe011c0c4843302ea4c643ab8d2c8247030407f8189002a004c030812318c641f2091c01500260184822856d05ad03fe04180611f76030407f801504ee025426e844f009a0d342bc9187010d03fe07f827a820b011c22f887d110e4bfc1aa40ff818200540918012818302fc042c0611f76020e042809b010600e404f87db10fa0184adc9355210d02160428039013e1f6c43e809b0106118c2b980612b7a47aa042c0150026597c11c976900a2515a041c457002a004c13080dd2fe2020c0258afd269a1f6c43e981508c610c42b693bf2425020e00a80132ef660da025c01500c2445c00a8fb9002a012c9a687db10fa56e49aa9078809700547dc8015269a1f6c43e804b302a10c49aa91c88097))))) (q (q (q (ReplayFast.packedGroup 6 0x2784278806d0afa036c0d7824524fe074c63190fb2b664d3498a84c12fa10916278806d01b606bc0b889e103a6318c1229104842b50f4904938d231606041a5847683a7318c87c41af81ae15f44f081af24fe074c0fd82e71e3507ee06b8f1483a73cac7a198b325cd06be06b857d02e2278401f812906f63c920c5cf2d1eb636a46d2805a82533cac6cf8da300b63d3207fc00509e201b406d80ff025200e415891032c2a43e20add78510cd04a607f80d71e46521478c40ff8afa05c40278499272e4f149b59883263e4dcc94f966d275a358407f80390562056c92c81291cb6513a0add18922de0d2c8644129a4b239dc8b840ffa6d6013cc41857d253e35840b8849910424eb4b3681db26e64f149cb841b0cee03fc32c8665289e5c9c0fd82c51b7d03fe9b59883278a16549b9931f055a2fd407f92651eb50016002812382b602a600e8086800b02a400284f100da17ac06fc0df02e502a600284f100da048c03c80dd088204a40c580a90072082cb0a8c73030209f4af081ae831710940b896c3090a56cc0b94129853a3ab41544123800a13c403682bd003a074ca42818a8153037c0e54015a56a5a3c07c400589e201b400a80a9083e1264278806d0882048c03c803904fe0ac46398e9d263e00140e141238152107c24c84411d3a4c7c00e81d7031e048c13f8185047e53ea00ad38f28da4efc00a93c50b2a107c24c8e9d263e1abc10a81a30696086a00ac41f0932089409f8e9d263e0e140eb818f002a04a2054c2bd263e0b1c0b280a903590b1e24c841f1d3a05aa15ec0d5010d0ac610187e4855b3cb4799834b1e090aa673b81ce854b39dc10c42a181ae007214ec1cb0f8a08d214cc41d00150a56223800a851b2b2c55e830715750a1e22183cb30fa0064b06428594060a060fd8d5080270f742d88e9a8003081400980010e79004e102823f0025040e036810301a2018212ccc631e8d084e8bf8c631ed5040e7df806d820601b40688212848b11040488631070649dc62988590eae4fdc41b4213819e021c0ac815b98c605e2046c0cf02f101b67c4808d0096040c768806d0afa036c1408c63083619dc05c8fcd08860f5c14291088173539c1a5886f2e0e1fbcc6c406d811a012c0b8857d083619dc26e84451d3a4c6424980b92ab60f5c03693650576066c12d965a8173012c20d817126324dcc0818ed101b615f47db815b050e02e20adc04b011a05c40818ed101b6106c74e84931f6e08fc2be844509ba461c98c852700a619dc1eb98b9008a09644ce8ccb16ae084c03e88290e8a1634317830106b656945a2964902b601d440183471132330c3d6824481733fec05c8fe2850f4f943f48869088a137422086772b021284036c06d0aa90a163c582838ad227e40fd8d408503318c7e94005800a127a05ec005017909fe002874084fb0014adf427b800a36ba13cc0051c3909de0028ea284df001474a426b800a443a134c005200d09760028e9884af001474b4249800a38e2123c005201509160028574846b00149024225800a3d9210dc00523a90866002913a842b00148ff4211800a482a100c00522f507fe002915c83fb00148be41ef800a47da0f6c00523e9078600291f283bf001490141d7800a3d820e9c0051e89073e00291b2839700148d841c3800a45da0dec00521c506de0028e3c835f001486a41ad800a42d20d1c00521c9063e0028f06831b001486c418b800a3d8a0c4c00523f9061e002920682ff001471b4179800a43f20bbc005224d05ce002911882d7001489b4169800a44e20b2c005227d0566002904682ab001489e414d800a38ea0a5c00523a104fe0028f52827b00148e94139800a45a209bc0051d0504d600291d8826700147af4129800a3da2091c0051e5d04360029004820b00146ee410381ae025606a801c811b02340688fbf011a034404a40ff9efa318c8514095811a02547e140b9807a4f943f3885b2806073a04ac0db01ae025405c8f8901fe0214106803d0fc903fec4180d70183318c76b40b981b6035c04a988308363e2c7e584411da600f4029991118e602042d081810fa25c1c42d8185073251ec7e940a98ad2089204acfb7012a3b3492c8f90812b49946318ed8811b012c0029047000a032c067808d22f2318c7b1408d800a032c06780871ba243f2043c0051e39004e39e8267001a004c40f408581ae3b4200ac4410ad2005203ec44909ba105a03dc2050b42334a036c8010aa501860029134809700147de40478e7e09fa01dc93923bd005626d80b88027204419740058026115c00e80048027035400240078e4640f2002c005002a00ec78c40058076011c00a80130c86115c0308007009610d403d8da71b5601f47168ef3012e00147aa841f270a0122002c56d00760014025807b00da38b203dc07b009610c41f98007000a00ec023808502ae54247ba4085a6e601ee025843507e6001c002803b008e01ec07f8afd010a54247b640858ada01ee0258431000e001401d804700f6023457e8e0b1ee901ee01d8f1f000a00ec036c06d18060012025c0150026001422b809b04c20374030803b009602142b98f5c8097001c042807b083e012c04b819f09ba48c4349983680f700ec78f856d010901b60a78580800f001c030803b00da159c2b68f5726e63d52036c007007600540098261008e) (ReplayFast.packedGroup 6 0x3e82091c5690e46048c103c46f1a7904be2be841b08e5048e33b812e80030004068820704c2048a109d723043105b60b698de840f0234000c0ad0001081621f824e83ab0e141e14015987a00520e9c3d1050d06be208842883170a54a99416385325582094c2992929045e23d800a82133714005410385f6002a07fc29910190376353800a8183125c65640b587823202057c0db009501fea73912c80f7432caa8918280db007406e405baaa2068a02bd5310345010e27681088027013c63488d32c1900166a78a030e8a1decad085b30751000602b8005012201fc000801300da010c03d805b015e0e0c246972d01ae555408b99050fb21f7c2ca92791e4213542b089b509fe18bc3ab8f25083a5b7a057c23f0882035c0d38f1880b700fc05a8c6301ae084c02d80af1ee502d606b825880f7040c06b80c12e5a3b42021c00500ae01fc000801300da19dc7db90ff21f21234021844307ae44042b0807b083a1ac463291090f1642bc04c828080f711042469105070600fc31885a702c5010e87c803f00864402036c06d01ae01ec87c91032c2a3c5203dc10332223f547e58ed30b4253c443087c7276a4422021c2d121f5004e000807f00ae00142bd801300f6035c02180b52dc2010463182e700b649fc7aa40dfa5b2320205ac23f088200fcaaa81a70fb204a4922927f25ce3d0a021c10301821234b968043022e3b8c93f95c9072a4bc4931407b8026015c000807f000a035c03d90f921fe54c4b0390ae80f715ec220809102063f2c769838300a653c442c924510ca54c47d184d9106e18c47eb927f1f9a149433c80b48027000402b801300db035c036807b18c65214791407b847e1104c4481a71e9501b608180c10086318c2468ee100f61c8c7734013800201fc02b800501ae004c0369531018a581c782961521910316795916307ce4302036d15f2302585479840139faa3f2c1878ed2800301fc02b800508820244000806d018a037c11f80d7031606bc26a85612aaa069c3ec87df248a0c641b1927924c653640078181136a18bc07f80130d621214a3a981e81ff3c3c6dd8db9009e03fc9ef41af81ae22f401f8c6300b5062e11f8441034e3c8207fcd8718d1037e02b80c5000a01fc000806d01ae440487f80ff311a44243c581af01be441207fc8bd09aa024407f90fb01221644318910481ff3cb479b94eb0715037e22183dd088218c49a687e12a16231c2ca867f18d21704aae40c580ae01fc000806d0882031411f80d73112069c79140cd82320752062c00500ae01fc00090ff01ae087406283d12202158478a9103041630842388c26818b031487d85610882129c066965329ce3cd2066c4d510d6224c29a878b22110316799916d24b24622036c10300da035c06288bd047e037c6318ee31dce18c406640df98c63b7a062c06d117a040c7e9856109aa01b406b8ed307ba11040488fd70c6216447e691091fb61e2c14385c10cfe230446188871126223c1258ec480db040c06b806d18c60874036867732223f4c26a91090dc61e2c7e683d106de088c616406d8cee3b7c7698ee109aa158411f8ee70f1601b476c83d106de0a1c25080c4816311c4041400180ae106403f80050af6035c222800107ba52f423980df01fe00fc0588c632212606c88240b1807e0f740d795550fb2491493192e700a2062c1e585fd016106be01f8f373036442207fc0df088a15eca5e80d701fe318c2bd8445297a0f7406f91091fb615bc0b3c41908e627e469f874525aa1dec3818e9a81ff11047698ee31dce18c49f688b3248a21d41b194d924ea134ca0e40df8af61114a5e80d7020600fc07f805a8003015c06b807f043a037c00081d318c615ec0b39103041606bc87d41d381ae07ecc448f2282cf4964881400181ae0874000816718c6035c10e80010af6059cc888fd524b23f340d7c3d1030730842b7910882cf111406b857b08323b4c770823f040a059c76c83d108e63b9c2b78723188a25dc5f99683251201a4c34805482cf499477040018002318c06b800100a608742bd8441012264447ea8fd710da18c42cf8fcd07a230844b692730fa24bfc279400181ae3b4c77180011dc1037e002810301be03fe63190fe81bf3cc4c448f6c80b73cc47b78db31b62016a059c11d262902062da849d2add01fe06d805680db1104b2984a72f35015e0258057003a05e4aaa87d9248a4f9404340578096015c06f82bd2c2a05ca02bc04b00da098410f805700fe0204c4681688103013c130821f088202041bf816f057a014c0a681b7043205fc0b4934d07a61f843ec936326364914be093270166060407f81ad1c8e059a07fc4d9029e060c18a892d126e09cc925892a810300fc13588b1043101fe06a803f088201fc1528227057a082c3df8c7313321f440c0814f110e06dc0d6953102ce05ac26994cb2d2215844a3407f84d659943ee93030f7e021a02bc261043e03fc02b817701aa01fc0db8ea102d101fe01f8091010e01fc0d682192a6218c42c8816a80ff0e14220809109b2053caa894110fb2491441b8679264d015e0bb826b01aa021c01f80912cca1f6402f838505161f7c93c87dd26062194922815308824c9c18b961301024e7c03f82410486231425284ab098a172410396050a0e1fc426b805681ff0af492c817680db0184002c00501fe)) (q (ReplayFast.packedGroup 6 0xbec0e99154849b074c794424ba47e0f920e9c3d10832013cc4083ad0b2a121445c40c18082442401d813f00620014c4084851d8a0934446403b806204fc02080050182074c9a687d9248a577c17d914308960f449ae857d007642ea0e9c16105423ca4791856907a20a84225872303a60874c4197cd08e231120e9c12f1e3d03060b083d1089644240e980c1310646020e9c12f30ea460209fc04101630a843a340058062012c2238419027e02c435583dd08e6074c002901c83a7012c01880b101ae065c1ee844708321aac239813f321a010426a82152b9200147ff8ee70f224d6a002c4f10eb600120cbc5d903a502c67e08fc30062010409f819704f6092c2b084f100961064223821d053a0834168875b0e4602c4c43846f18ad0b6e1f2924f2c210b467ff81e383c64d6a14eced91dce4d6c97783e4849757242b0843f1faa44247e6872326b61d9c12588671f46013c08e888702ba038c45d80f6842b10fc0488ed31f9a31ec0ea821526b509ee06b804a832f04fc2b084f10062012c223804107a2035c76880af1f921d6c058c0b102cd063e2388c20815f3f548848fdb0e4608740578c2b2d0630a209fc0310096111c09f86ab07ba04bc7df413f9f8200c4025813f1f7e00c40258419088e01042be9397278a12640b8929f1e7e208441792c1053900eebfe803a827f0f44c41813f02c35a3c943959a827f4054807812db0ea030623882d0815f0834c88400389aa10fcaef81850fce1fac63988871126000c0a285390d420f62020c0db015e00c4020816b04c2087c09382bd01734d343ec886529ce05da020c16b015e0af40298041269a1f643ee88652606539c09d820b02790106020856109aa02bc15e82ab04d6014c01c8519017205841bf843f09e2098410f857f01c65ad49a681a70fb208e49228a1903024f7c0e384eb1a6e11a2020c0db00c202bc130821f0062107c020812d0d5a03540609397278a126402781710b2a18049a693150fc2047498d951f035e148c3ab864b07e6069c11c86f1275e1a6a060c13f04f6075c9e2931f0b6616ac0c7933b0ece157c94f4041857a010498f8030808302e40208243031102e612181bc808350f4aef403b883e0264aa282db0c7e0302018c031224200c401d8309060e0bf405c86ab008102e6018803b06120bf405c857b0616065c9a687df24f254c485898e12249065e7a8856f0eb632640e88d6f1e760cd41928b8b032e14ba185c0310616446c01d803106120bf405c857b083661fc78c934d0fb2383488b430b806200ec1848307008102e601d803101720c24185911c862718bc73a430ba22e4d6c43387db269a3c62168c56927250856435862f11261ef429a40b9807600c417e80ad0172069606d826520f600642ec83d7088e069205cd11f01ae090c78c404180823c6417d911e80833cac1219162807b310c9478d6c80773ee4018c30b017200c4029945680630bf4018857b015a0c2c05c8ead088e00ec3e291712412010201dc0ad1d5a1f14a9890cb0076581c8c1403b8af6106cc3f9615231d00c618580b905fa00c401e87c500760854a2091e6842b50f4aef8a1903025784a2090da807b02b4756803d0f8a45c4168843b042900c618580b9007a00c4a1d87d1040656a2018c0ad061602e4756807905fa1f14b0a8031231d02e618580b914b63f1205cc2fd0172036c7eb40b985fa02e42bd83130616111c1838fcd062a3f4424694f110b2217c43292792bca1284ac48fa309b20c4488443159f9a15ec01e8447083613745798859293d02e6189830b05fa036c7e68fd32f0e02e47e843139f8a0c2c52d830b00a601e417e8447062a15ec18c86ab01b60f5c189812f1fa24af48848fdb0ade34fa18cc03d15d60e5c43187d706310c56185807905fa0c7c06d803187ae0c4c18a8030863f0c2c01e82fd15d60e5c43187d700a60c6606d92731fa90c2e1848f250f8a0c2a18ac6d127f50c4e1eb81dd0bb21aaca4b92550c450c463ad9374861f34f4186c46f1ad909d63ad856f04e90996355987f080609920d2c1c103760692020c04122e2460c884843b00be12349eb856f10b2319443288f7219500eeaeb87d910ca5b8401d42d1a2e2460c168918a86173b44184c0d705f90c1e06d82fd85fa05ca181c16f2b050bf602587c504310bee01c934d041a10b217ac64105010bae486877a84e7219452595e5082209ca174cc87157e131c64642e7888e16f4aaa42e18d56111c2ec83d7078e1a64ad2943684cb111c2ec826520f50b7608e84850996065216dc09909c6105a16bc0011e4d0b4e2a483cc814f029c34c429597920a542638bc4859f11b400542cd8016107406e863902120cd433542c78e020b162c485ba856314fc2a48af4852f0a5c39742ad907e105a154c31d0bea557a14ec29d06390a961478291038a0cea14ec79d035e0ae494a41e383c621ba131c1a108e22dcc5ad826316690a6625981132a3d0a565548a9f097e2a82125c4a704950a2e20186410c7e54f41d842879ada5a0c6b74281809e10641ee8c69315e0eaa13ec64105e909ce31f93770942170a12cc419009e111c1e8988126ba0eb424e84950fa661640e9424f843e049a009c44307ae4d74009424b876e21ac44284d0848b583c1614243a69a3aac3df42418002055211fc0d71e41089e7e08fbb30de) (q (ReplayFast.packedGroup 6 0x47b487892170876053c26c9551245a1f643ee807f0fbd01ee03d803b00da01bc01c805300620104002857b00be016c02b9531041a04ec3e887db2886436caa891de80f700ec036806f007200c402080050af6017c02d80572a62036c8b890cb230601ec21d814f09b21f643ee87df221201fe432930324f215bcb52850080df01b40188041000a15ec02f805b0832036c80f8fd7041a409cb429373202215bc01e9887040d01b60188041000a15ec02f80d700b610647be8f830e464dcc7b7856f310e0c3a02bc031008200142bd805f00b654c406d80d707a20584037807f0072015c878922d0076485c0a784d90ade4f3caa840578062001402080d701b615ec02f805b07a20584037807f0072014ca988085041a04ec3e887db00ae01b490e955121e9015e02b9158810b036c2bd91090e46015c69e856f230501fe01880050082035c06d857b00be016c1e8816100de54c479b8f7d1f061c8c9b98f6f0a5e15bc5c681b91a5605bc1b8911280df3b8c80f8fd700da409a02fc4193109016e00295310076016c02f806f010a450c9a687df24f21f7498187d910ca4c5403f803923de43cc21d95812d4a053c26c84c52c0902160028041006200ec02f806f01b615ec22782fb22121c8c87f875b0ade059c237828680df0104002803b01ae54c402f806f1e3e01ce297875b0ade02843f087df263649e49e993ec80df035c794405f9f863f240188005089e01042bd80db0076017c7db820d0e463efc3ad856f02ce4b0401e405f810a010202dc03b000a0104a9880db00b6017c039806f05f64d343ef9279228601fec7090ba80df00e412190c900de4602039c05b00be010406d910905f6455202fc05b000a0104018803b01ae1064a9883d1089e15ec2398f2902c2017c3918f0d1eda62040a7856f2899017e78f875b0ade14bc6b98b8d0a9e326a02dc005008215ec01883d10076036c06b805b00be0f440b080db01ae3f247e1806d8e46083410e8c2880bf02bc7e8405b883205847708edd1dce1c8cc71875b0ade35646b98a450e060baa02bc0d9008a113c2bd84dd230e1c8c02b8a091a7a132c9c28d3480af0364022844f0af613748c3872315de28240da938505e10106056806d008200ec0f780570a2209dc1348005089e00c435680d5024e089410d803904fa017ca9887d900b5015e0208269000a08d4039801d040208941068053007204ec3e887db007607bcaa8805680e7010411a8269000a00ec0f7807301aa0892039d53107ce068a020c0ad008201b2021c4d908760e14029800104065844a7c87d10f9e08ec44392ff0126219418893fd0c6618d4b09848f090e4f8a012c019004a172c03940418082001401882bd009654c49a687d900fe0984127821f0d5a113c044827d0086017c26c8278811300e40c695510fbe49e4c70813480ff4dcc030405f809e09cc52585b30515010e21d8385012220dc3178a4a808300ec021804b0072010402f81ed030e06f4037c14f0eb615bc1fd405f8086090c0254043857a02a2020d531000900ee002937300610016002914d0062010420c84470076014c0028043032e1aac1ee9381025e036c2af805f087e014c048806f094e539c435886f11261f5c3f79467047201fc26a85350626164203fd611230501bea2b917080bf3fec37e8fd6808700ec002804300be01bc12f91ec80df078c897405f800a3f12021c031008200ec029800507a2058402180393106017c75e92170a320964878405fb10600e41e8816100a6017c0378519025a43d2037ce4904b1017e096921c8087407c09690268083001410c403b800a00ec06b8f248077001404a8224800b00c402080050076017c021806f00a6515c2f5807f0d56087c733916d05ea0b9a03fc0010296070c12e825708764d3498a81a70fc21f64090811f047a08ec98d8865106a149445287828087017c01d8005006210fc03f934d034e1f6411c924510ca577c50c94e70302022422384190d560f74239812f0abe44a426a82ab21661aac3788e3300864432044c07f000a00ec05c407f80be00ec00280310162111c20c86ab07ba4e0409780d70abe01fc78f84d50556030429780a101121f7c789927926d903061ee8419270206cc06b8d951b323c5c021c043050101fe7aa8da71b563d7401f84d505561d6c03f8f3c81630104054407f8502582cb82852e80bf0014020805f220201fc17d914a80ff010402f806f847e00740eb405f80760014037805f269a0bec3ec886500fd017e0208005007601bc058843f01ae3c6c02f84a7076e62c443340b1803a021c9a682fb0fb25d0c09e406f807600140208031016201bc060825f22dd030620c9109310e04b423687230ad20c34096406f83f602c201dc005008200c4150803b032e055c05b93e10b2a01bc0eb81e1269a1f8498d93fd03bd01be05b93e10b2a0a8c372844b07a64d74c8b885700a212842ec8157032e0a8421f80c1269a069c3ec823910e61a8c3c3950b265601ba060c13309aa1584aaa82050fb100ee01880410542001401d80c1027e074c125934d05f61f843ef9225263649e42b7875b27fa4fb42ca83f7316e566a125cf751ef6092caaa41d38542030409f81d305f6620c90741d38542620c7b5413f83120bec0eb40c185423ccc1219188807700c402082a1000a04fc01d80c1049a) (ReplayFast.packedGroup 6 0x6bc3008109012205040df88bf01b6035c321806f00ae029c98a852e814f3e9c7f4986f1fc5024e7e493151ea101be013806e8063000c005841d000a18e4223841705c2009403f8103011a02240318af5036a1d1448d81ab01ba06bc30081090122050403680310ad2476c8068d4b237102464228833022d0236001800b083a18e4223841705c2018c06e95ad0a1a06bc57a85d5037e0eec159955f004e516c748407f8006002c223841d004a1d1431c8417000a0b84031857d011201f423681c101f24aec1988c8480fb05740b785e880df516c8d540258006002c20e8639088e105c00282e100c603743358025020618040d740258006002c20e8639088e105c037800500060374005841d0c7219ac2d785a9088e56b420b81af037615f40fb81c101f20a3c71181c50c06157c2ca82e1004a0ffc1b282630062089c90c814f216101be002800301ba002c20e86390cd616bc2d484472b5a06bc30081bb0afa07dc0e080f9051e388c0d9855f0006002c06d80050c720b8426980d7088e0374056829530d601bcb7082151fa501be8b5917f0ece431a012c0030016037420e86390cd6165406b84471b06516c7e48f5d2f3e46aa002c00301ba18e400584472b5a107405680050af662e406b83e9004a00a400d8413014e1e54037807d011a05c403f408d8e062334c1e96e3281e1554b9a81ab03360c0c161407f8016111c2bd80dd083a62e431c8413014e008c06d849300fe0bbc14782d901da52b42a88d3880ff554c00584470af6037420e98b90c72104c053883101b606fc0788a3f222a08b4182407d80de002c2bd80dd083a62e406b83e9088e18e420980a70f2a006c014919b00fa06d419980fa80fb104c8cd80dd00f703144c8406f801615ec06e841d01ae111c31c841301b6058c335806f0e0e01ec0b881a92dc6155203dc0dd0016107431c866b26325282037c413233602440574025801615ec06e841d3172035c1f480db0c72111cad6841700fa01bc044807b05a65cd494e8033004901be0058639083a0d0c2bd80dd3172035c1f4807d088e105c335806f036a5cf403dc2b103e101be31c80dd00161074223857b02c662e406b83e900fa19ac20b94a10016037406b80db043a15ec223863900de02e407c889d064d01be005857b01ba1074c5c80d707d2036c31c84472b5a06fc03d8797322a0096b9a8af901264dc2002c07f00de001405880c1011a05bc0da988b0049023605880c1041e000c084800500de01fc005844701b6037431c80ad018a121447882c1147e0234ad99124818b026400d802901fa03dc0df8331147e0084c7d40258132006c014800302121d5c081800b01ae0fa406e8af5032a03ec1df80ef1812450c2b09111238643b40128f748183000c002806f00fe040c00580d707d2111c20e80dd0c72105c0d783bf01122bd40da80030162042400580db045a001403780030016111c20e87450c72105c48d80b1021201fc08180d707d203740d783bf15ea04ac2a180fd006e036c10e8af92f9a06ac0df84d30eae0c942a580c1045215bc44580c5040614bc76b40c5818a6442060d1091f92080cb708f508173050c57a40b180de000c163804c800b01bc001807f015a0012049cda1043d00163b987790206002c06b83e901b60012037c00300fe002c06d80dd015a058c037809182de08b2037c63901ba002c20e866b0122024c0df806e812718e406e800b083a19ac04880d701b6024ca5080af843a25c4055d7cd015320ec5bc409381220374005841d0c7219ac22384170126037431c800b088e10743358091082e040c06b83e9035e0efc06d8af50356171c115807a81271c1c0fb409181ba002c20e86390cd605c4bbb97bb09360b140d7407f837601fa046d0230b423fc2037c0dd0016111c31c96032942626c34c858900dd01fe001800b0afa111c20e80dd0c7202b403a807f021219ac0e0808505de03e420b80898e0607da042c331045901fe03a800b0afa111c06e863908da07040a494a103ba03e446e87090bbe16ea03dc0dd0c72002c22381172c1e1a642ef82c70b76058c3849697067608b203ac0db001501be1ba80f880db478c80a8d4b238101ae15a88dc80b7002c223841d01ba18e4305861703164b4caaf866a80af015c11486950c1e06848844057906606bc96984172abe253449989491aa624d2020c5e100810136005844701ba18e4c6b86988087388c14881408083182c0c540058016111c06e8639045a042416385bb11ba1b841534003800a034400182188063450485b87672251000e00180d10009000e002800300ae00c49b9808d2a62018402085eb035a05340bf824900d605dc02181648083014c0b482db02c9009626c81512b0d000e0b5800500ae01040b6804100b6015c002804d0062014c00184670dfa05da001c05300f2000413f816900c206dc124961105b6167c2b087cf0006494443281ad0392539c071832b02ee5ad403a802480b701040bc404d82d600c402b8041000a2064056849930064f149cb804d02ea02ac211822f2586002412a856900b6055c30085ab053206bca2e86f680b701e410e827f035a310c0c281b31745015e0b980050062033c52d81788083033c002403b8b4e167c0e54031800a032c043400580620014020857b2a62017c02d805700da01bc01c803b00f6)))) (q (q (ReplayFast.packedGroup 6 0x2c2238103297a00acc858109082600a431c83d100624dcca078331092a03cc07a40258c7203740058447297a040c1e8803101ae0094084803304e255ba019c1030016035c01281090c725f9c223946901ba52f41e8803101b601041d0940f069a0cb4198821d009a0aec9758032809b56b402681c705da15340cd8244809b56b4074812502564dc41bc87488083040c00580d72ade009600583d101ba18e422395ad07460d347654021800618e406e800b088e009c0028037297a040c1e88031055200840128109036a09c404840318db61d0cc664025800600dc01081b50016001408183d1004e111c20e863928d21d1402b804c8043000c005844701ba001401b810307a2009ca5e86390552042406b80db015a00c400d8099011a642c51f89cb00824f1401083311f920bbc01280b30a5d00c600180270016111c06e8005006e040c1e894bd0c720aa408480d7083a02b4a348745035e163c02b80312add015e001800b088e001401b94bd02060f4406e8639004e0aa408480db11c901360318af502ba4d4a020c085128100de01380050006002c20e80dd015a007c00d8037075a00ae3328990803f002c2bd857d088e107431c94690e8a00ac0e281bb008251840058447083a037431c85b1003d010606e81af0c72002c22395ad083a177ca3085b50cca4b14bd78e2329924d4c23e8cce8057002c06e857b0c72111ca3481af0afa0f441ee82a900560b3417c98cd0bca0ae4aaf402b8c72037400584470afa15eca3483d107ba0aa408481af0b1e0f7c20e8745005600c6a0793530742246c19888ed03ea03d408880768057002c2bd844701ba0f4431c83dd055255ba013c0050006037431c800b088e56b420e80ad02c619acc0f802701b6040c06b83d107460e7c10e831d0bea00ac209809112e2146c0da80aa805751a41a6874d0cae1e72013c00500060374005841d0c7219ac2d685b5303e058c22386430af6009c00d802b045a00dc46481c50376070402080310639010600d8023088e0f241658321141228344e18d5313a900de1678002805701d400140278006002c06e816301b608b400186390016037422395ad000a15f42bd9469083a19acc0f801f038a06ecc408495090a036c15083d109a6157c15295c500ce1d346c18fc9004a58140a790be804b48548758f732f9a10fc0c2803918e5007e18e85f507fd001600180050023034400540058006002c22380dd0c7202b400280110052006c01286f9003e036c08183ef0c160a5a012c011003600a400280030016107406e86390cd61bec00f81030c2e642461a82ef01f605c4a50401fad62517c0dd80f480230014001800b088e107431c841700221be43a2801f0206009440583ef03ee01040b7945f256603e2012c0030016001420e8639088e105c0088745003e040c02d83ee803f1be42be857b2d62517c0fb807d01f10046005841d0c72111c20b80dd0cd60044081861707dd0046005841d01ba18e42bd97270bfe06ba002c00301ba18e400584472b5a107400280250af649fc00f802b08260f8c0088027006e23c438196e3281e15540b781ab05de0cc44c8403781ba02440da807a804f104c0b88e9d0162124c14782b726ca58041774011803e104c001800b004a036c00286390af6037420e927f01fe111c0b1866b0b5e08b4aa9816f004e1214b718555030206c40d58951002201b47e495b3029e435a013c01f0006002c01280db01ba058c0028639045a05bcaa9857b24fe111c04881bf147e02a4036401f8006002c012857b01ba1074002927f088e18e420b880b00ae022400f81b503720ac4013945b00de01b4b708ffe803f000c005841d0c72111c20b80251016015c0448069003e06fc07c83292575007e001800b083a18e42238417004a202c02b8089068601a4002857b24fe0374ad680b9024a04acaf78033003e1dfc96286d30586176c34e81e70c49007e001800b0c72009420e8343088e01a400280dd2b5a007cbd780de803f000c02b8775000a0094005841d01ba15ec31c8447082e202c04480b924fe04ac3ab84d301ae02b42a1801f07c6220c1a6804d006e01ac4458e2e80d715bc7294057800600940058639083a0d0c22380690af60374c5c800501b656b4056866b0c0201ac96c404d9d0e377c6a58e78804b000c005800501ae037431c84472b5a02b40128023005641ec1f1805701b6040c053808d147e02bc058807f090a23c4a07816f009a3f243008109066256cc177811d012501fe2098099003600a404881b50226031403f98f7016a0082058c1710ee61db47b38f3e815f0acc4a28e90814f000c02b81030016111c06d8005004a008c83d8413083a037431c80ad02c619ac300822d03164b4c46e816f0f3a0afcbdd86dd11e212e45a098f7037e20ec51f806c812306540488a1f099e243a048c2dd09922482046c35d02bd02164a484c3127d01fe07b811328b9015e001800b000a0094011907b003600a423681bb038203dc4e5859c806320cc4e589631242241c4818d5312490096001800b083a001422380dd0c72105c26982e100c600943ab874500fe036c081808d0112246c57a81b5035e1804084808501fa00dc01880572dc2643444540578062000c03f800b083a18e42238417000a0b840318025011a022457a81ab0e8a246c0da810301ba) (q (ReplayFast.packedGroup 6 0x22a017c0c90096030c01780c9018e021c028945702f100be0cf80972ed2048401784dd2462107c349402f813e048405f80c70192002cbb482512dfa114404b9531009e02ec403802f006a07040e281bb01f2517c1188047006e09ac05e8781051a2d3c2668b48808f1c740314035805e025c090804f100e067c04f80bf018e0324bb482512dfa030cbaf93712ebe013c005825108a2025c1188047006a0ec4200855500ae045442b812680af03eca2f8232806b013c403839d2e8a04ac0728034808f0eac1d7840132025d142aa8695006a046423f8b44805f0484064819f013e02fc063800b2ed200bc1cd8231008e6404c348c8a808f06ec0e28121005e0e6c04f80c9001612743bd84512a6202ec05f80c704620cf405e8b46805f027c064800b024212743bd8495090a025c027880708a254c405d80c3010e02fc063802f0abe07040e281bb00b654f49bb80470a8a0eb409986990462051c19e8c7f04d6091c02b821080b7041413c826f0072043a023c121073e125424e804f019202fc063800b012e16ac09682310e560ba2017c121092a127404b804f100e027cbb48251033e5bf4baf93712a7a00bc1cf93ab025a1cac574402f88a2025c090804f100e125424e819f2ebe4ddc20b809f2a7a032400580bf018e030c1d681350462048457e8097009e201c04f819f2ebe54f424a849d26ee030c06481330b2600bcb7e976904a24dc4005877b08a254c405d80c7008e28cc08d94b9060609ac02d862505be049202dc10b29122142023c0c30192048404b804f100e027c0cf975f2a7a04cc24a849d26ee5bf4bb4825126e2002c3bd84512a6202ec06385270a92016c34c8101055e051c09b830102de04f409f8047099e2a5c55d82d51595011e64e8ba7008e31d209fcc7917520b54655413d969e2d2c2678a7c826f09ac1c0829f10a104d602783ad02624ea41698d388267177c2ea83ea825b0e7c2c5858902322d12095d3832756049e10e827f17c62f942658aac824b04940dc82e5067e0e02092c851067209aa04fc09f09ce1e54a1081bb03821b7c36a86dd012e048436698c10192002cbb482512dfa082402780370f0226140bd409f89ce1e54a1081c5038203240cf80c30dbe1b5404b81210d9a021c228855d121a190436d80bf018e5da411c83a707360494098872b0d32633425894b901d60bb40fc809f0916091a04fc039013e1f84997826702f103ae0758848824b094404b8afd25d6073408c41218192031c005802a823f04c45f4411da21202c43c58092822f032403a40bbacf60bfc1b080ba80ab0644607805482270344029411188de11c469e4109a9ca196c327896728d1041eb738136800f13c401340018002001a07ec001059103de000903c81eb000477e40f38002425a078c001210503be000906081db000482d40e980023bb2073c00120550386000903a81bf000481640d9800240da06ac0012069033e000905e819b000470840cb8002410a062c00120f9030600090388173000484a40b58002426a059c0011f1102c60009062815f000485640ad80024142055c00120a902a6000903e814f0004826409d8002411204dc00120fd024e000905c81230004825408d80024272044c00121250216000909e80ff000482b407d8002420203dc001210d01de000905280eb0004775406f8002429a036c001215501ae000904e80d3000478040678002383a013c001004d018e0318ac3192e1334647406380c62b042638c9480c7130425f8ac880b704540be936480af0744030405380020562026c0010016009a021c001209101063c5856518b611c462440058d6210741ee8004806f03dc07c80e12f6100ce00090a2806305c42128451033e137405293192522096c1598425012e041a014c15318a1009e0ac801d818e0072012c0a324f6051200fc08f070614b4a78401d80c20084012801f003a021c0aa81790056013c9a687dd260600c4c1581932c72511c2a582f30812009c0144031a69a1f7c93c87dd26061f8498d816f003a00c4014809b046200ac027816f012e01c4b73829307a65dacaf894c70bba04641e28035068e60dc1af8337067a03ac073945f0eae09b4b9096eb034500c635e827f043a2ce40a781a31cee06f2015d75702e50096010802502f1009e0f98668804b00740438025004e4d343ee930300521134c468169250608e433481ac804f009401c801d2aa21f749818027005360a40bb4027b11a09fc0b4928327b60272012d34d0fba2174a788172803f007c030802102aa09ac00e802503d20892012c26b02a600e405187e12636084a00fc01f004302fc025401f803a007c0bc8087287e05da00fc09b04d601c42268061045a054c25b8173311a00740438179040605a410e8b290b324a0a008c0110349006e02193de802315ec13240058af662e2001c8bd009e10741e8844331020eb424a821d299225ac034801e80030044002805328ae0004001801b220d00460088003000203447e3401b81b60042002c01b0009007e02783d1088662041b796470199006e06b801180060902002c2d70007000c00880030042002c2238005015a006ca5e83ee8037002c20e80dd0c725c9ca38981f0036007a010c0050006002c22380dd0c7202b40138037020652f41e880310042009400d802b0212642c138801b01ba) (ReplayFast.packedGroup 6 0xae00781788053003c1104025801e0872011c1990001007e0ce8000803b1134000401b80e2000200ac00f043a005426584c5185d0056007801905c61584be64013801e08c2008c0bf0001003e0638000801b158426a80392c15001e0648000800b025c000c0130032000c04881130166097c0028001014d001604e8007000a18e402982e120f6008c0944005813a00340008053000e1074221800301ae001405680b901121ac41eb80b50f160a12006c001013a001c029857d24fe029a000c00d0196014c012800101960036089948501650006029800d000203141e8801f002603b400380dd0bd6020c00c4001800e003431c8053088e10740098019000600b400083d10136158400780db00fd003e08980b3001e165402e400f800e044c05980dd0c72014c20e956f0cd6121401f400180a6111c00380dd0c7256b4040804f0bd6044c059841d075a040c2d6855f037606ccc438b77029e0004071801a8003014c000801c801b02b400f800d0cee0a84007400d82e2014c2be8003012217ac029801500ee17ac0914007800e014c0069883002203c44f0803326d60064014800301b6021407794e7281a3a9a012d88301390046003800d278a1654029936b003200a49a687e1263619343ab857d03b5001e029802f00a6035c065802b001a009407e8ead00a6106c001857d012600c403f844307ae00440978007023a0a0a018c0030126097c00c402b8196014c06b800d005200640b89458805300bc029400d801a010a012c00d00a6032c014802501e500a602980d701960064015817100a60344059802928b203ba015c053004b034446b80b2801b014c017800d003f036c029400d803e014c00680d70031003600680ef00f200149a68003010a013c02984190fc21f643e3886529ce03c41e89881016e0eb4019859500da08349da400d8026006400280a900064d343f087dd0fbe4c6c9819279001a60a40278053083200941e89881016e0eb4242806f29da0232012c05300fa01ec0158024801b4d343ee93030fc2205401c800c805b134c26a84d9082e026406a402980a6034c75680b28027035c029400f800a010a003d1090d6e01ba002c031000a02b40038113016618c400c934d011e1f644da800f0fba4c0c101813a800f02b421e84d5000a18c408980b3003200e404784f1004e00b471380070ac20754014807f21ee00f4c408013090a043c06f403d9cee033a002c1130166001400fd6e10195001e00f80aa800b00b400c80ad022602cc01e80a7008a001c002802d003200c401e80a707a208742b0820b031d00160168019015a044c059806b006200f400380a70a4e011c22183d126ba0dbc00286e503b206ec0d9821d044605846a28b770b6a16b40a7806501be010407b4047814e011604e8349015101061068040807b13c401e8026807f1d5c30884fe807b01ac45e8019022602cc01c80cb25e653c2018c003012100b627880db004d00ae2428274804b10641ee899e804300b417f401d8222235200cc117010d001622183d12ab1000e00180190196006408980b3005654c425b81130166053c0734003803a00640178003003a035c08b805928ae00c2001c01d01ae008408b8031008e006400284190af611140018067019a01f41e8821d0406556408494608007006404e801d088a15ec01083d12ab20114023802526ba035c08b8031041a000a018c01d01ae008408b8047003200142bd802b019e00c403f83d1043a082c0c140318032011c00e8021000a033c01280b101ae496408b4025803a035c01081170072011c00c80050af600ac08180ff07a20094067807f01be55443ee93032939009600c802b003a008400280d7022e15ec06e810307a20094106944300f615bc391803c804b50fc03e4021803a15ec010805f01ae011c01580192a6200940a7852f01be036401c934d0fc21f7440a930300a1009600e80212a6201242bd805f0832035c023802b003200fc07480df0072033c884856f0e46009487b9887006100fe01f804900560074a9880d70032015c039806880af012401580a10fbe49e43ee93030fc2205400e80212a6215ec02f801900a20364c70806e80a30124006c20d027600341974049803a15ec010805f0056035c023801901de03d402480330072028c3ee93031d4e03c41e8806d02c2592a024c02b0032053ca9880c080430084024802b003201449a687df24f254c407098e1015d0146024953100a200749a687e12636085c2ca841907a25182028c019013a00ac318803926661d6c9a687d9011e0064a7584d901ed012600e80d7003201d2023c0db003900c60b78b8c805700640158042805f0344059402b803200ac05980d1003900ae00c801d08364dcc74e84852b66032a010c01900d500760298019819200bc00c84f10039006602b802f0186114404b8021008e13742bc932d2aea107c3a5879b057638c400c807126ca4bac1d583b10a3601241f585b10aed008601080570e32014401780c3033e114404b802b00e2031c9928e3104721e6c36e86cd0db6009c18d975703fe597c78c402b805e00ac013805b005e13742bc932d0942031c0fe813903fe00c4bab405b8186021a015c02b00c100c6212815b062d00ae130802b005e00c202bc02f014a009a028c0c90491011e013802f817e00ba01ac13104fe))) (q (ReplayFast.packedGroup 4 0x2f40d582f7060a29f45a58005002900361358011006a025400c8025009608e403a80bd001a4a0c015400d812a006400181ed046a06243b1800c8093013c0178025004e000c030805b009207740e680628077127424a839b26ee008403b833a806b0134012c02b012a00bc0348024805f00e40bb40258022025400c8025005e013c1f68be102e200d40869459039500d6027807f02e61684611865b184d00be03c802f0b2a4f141f6803b006a01ea017c079004a017c01783ed184616e401ac00b000601c2017c011006a00e4000801300ba00ba025c011009501fe31b807a80fb01640b9407b80b2073a01cc0110e42025400c95550fb21f7443293033052025400c800329ce00e2032c0650051001600280ea804300140104001820e0002007c00f023d00d6007803480ef001415640759c820002039c289000101c6a5180008013003c004406f8cd20002036c76b000101ae4ad800080d3003c13f406795fa0002032c00503c9018e00283c480c35dac000405f8526000202ec0052fdd016eaf8800080b30004007975680af003ca694053a64a0002028d63100010126b118000808f0014a6d4045a8660002021d321000101062298000807f003c098403d800a105a01cc00f038500ce129800080630944000402f801e08b2016c00f046d) (q (ReplayFast.packedGroup 3 0x11f401e400580024efc001801702c9000601a805902e600440128027008200d404a80390002013c017805f009200140b7800d006600c49b880370736002401080e3060601940348013001d002601c8001005e013c02f8011004a009c006803100664dc4002816f006e1254024839b093a011c9bb8041012a000c01a806b00ee4d4c3a6801506fa00fc995857f005200240348054802b004c19e400d800a05bc024804f005e017c00d8025004e01040018039000201cc037805300da5cd400f81ab008600dc14d803a800b013c017801b002200940138041006a0254001826b005a0034039806f00a601440368045079e) (ReplayFast.packedGroup 1 0xe00e40bb80010006002c033807c8007009c00093bf00fa05c400080030036007400281eb0012008c02b805280131094a1484b50ca2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36505 : (runProg 6 (evenMask 217) (s36505,get4 s36505 0) p36505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h36 h38 h44 h56 h72 h74 h80 h82 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7010,(R u1 Z3 1)⟩,⟨(R u18 Z1000 18),(R Z4572 u36 36),Z7810,(R u18 Z1000 18)⟩,⟨(R u101 Z1891 101),Z5341,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2676,Z6131,Z2676,Z2676⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3694,Z7141,(R (R Z164 u8 8) u36 36)⟩,⟨(R u72 Z1247 72),Z4908,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u121 Z2109 121),(R Z5462 u22 22),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2829 u56 56),(R Z6568 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z512,Z4072,(R (R Z7573 u21 21) u85 85),Z512⟩,⟨Z1500,Z5036,Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z5641,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2977 121),(R Z6747 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R Z4299 u56 56),Z7674,Z724⟩,⟨(R Z1654 u128 128),Z5167,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2490 57),Z5866,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3208 u128 128),(R Z6880 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3547,Z7032,(R u65 Z23 65)⟩,⟨Z1040,Z4612,Z7843,Z1040⟩,⟨(R u101 Z1937 101),(R Z5375 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2693,Z6273,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3786,Z7165,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1367 27),Z4929,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2170,(R (R Z5495 u22 22) u56 56),Z2170,Z2170⟩,⟨Z2857,Z6619,Z2857,Z2857⟩⟩,⟨⟨(R u44 Z585 44),Z4110,(R (R Z7594 u21 21) u85 85),(R u44 Z585 44)⟩,⟨Z1531,Z5066,Z1531,Z1531⟩,⟨Z2379,Z5699,Z2379,Z2379⟩,⟨(R u44 Z3066 44),(R (R Z6813 u21 21) u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4406 u56 56),Z7735,(R u80 Z760 80)⟩,⟨Z1753,Z5201,Z1753,Z1753⟩,⟨(R u18 Z2557 18),Z5990,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3263,(R (R Z6919 u21 21) u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R (R Z7096 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z1167,(R Z4659 u56 56),Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z5398,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2740 101),(R (R Z6426 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z383 72),Z3820,Z7333,(R u72 Z383 72)⟩,⟨(R u91 Z1391 91),(R Z4957 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2227 44),Z5529,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z2910 u128 128),Z6694,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z665,Z4162,(R (R Z7618 u21 21) u85 85),Z665⟩,⟨Z1552,(R Z5089 u22 22),Z1552,Z1552⟩,⟨Z2414,(R Z5773 u36 36),Z2414,Z2414⟩,⟨(R u57 Z3123 57),Z6835,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4472,(R Z7758 u128 128),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1800,Z5253,Z1800,Z1800⟩,⟨Z2594,Z6030,Z2594,Z2594⟩,⟨Z3319,(R (R Z6966 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7115,(R u1 Z103 1)⟩,⟨Z1201,Z4700,Z1201,Z1201⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5417,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2795,Z6464,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3873,Z7372,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1425 91),Z4996,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),Z5578,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2942 121),Z6727,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4246,Z7647,(R u80 Z700 80)⟩,⟨(R u91 Z1591 91),Z5115,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2436 44),Z5820,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3177,Z6858,Z3177,Z3177⟩⟩,⟨⟨(R u27 Z945 27),Z4530,Z7785,(R u27 Z945 27)⟩,⟨Z1860,(R (R Z5317 u22 22) u36 36),Z1860,Z1860⟩,⟨Z2639,Z6081,Z2639,Z2639⟩,⟨Z3378,Z6988,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7014,(R u1 Z8 1)⟩,⟨(R u18 Z1004 18),(R Z4578 u36 36),Z7815,(R u18 Z1004 18)⟩,⟨(R u101 Z1895 101),Z5352,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2680,Z6140,Z2680,Z2680⟩⟩,⟨⟨(R u72 Z185 72),Z3745,Z7146,(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4914,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2119 44),(R (R Z5466 u22 22) u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2837,Z6582,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z524 27),Z4080,(R (R (R Z7577 u21 21) u85 85) u128 128),(R u27 Z524 27)⟩,⟨Z1506,Z5040,Z1506,Z1506⟩,⟨Z2356,(R Z5659 u56 56),Z2356,Z2356⟩,⟨(R u121 Z2981 121),Z6773,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z744,Z4308,Z7678,Z744⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5173,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2516 121),Z5930,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3214,(R (R Z6888 u21 21) u85 85),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7036 u128 128),(R u65 Z28 65)⟩,⟨Z1137,Z4624,(R Z7847 u128 128),Z1137⟩,⟨(R u101 Z1941 101),(R Z5379 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2697,(R (R Z6403 u21 21) u85 85),Z2697,Z2697⟩⟩,⟨⟨(R u72 Z289 72),Z3792,Z7170,(R u72 Z289 72)⟩,⟨(R u91 Z1378 91),Z4934,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2177 44),(R (R Z5505 u22 22) u56 56),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2889,(R Z6625 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4122,(R (R Z7599 u21 21) u85 85),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1539,(R Z5073 u22 22),Z1539,Z1539⟩,⟨Z2388,(R Z5734 u56 56),Z2388,Z2388⟩,⟨Z3093,(R (R (R Z6817 u21 21) u85 85) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4428,Z7739,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1759,(R Z5219 u22 22),Z1759,Z1759⟩,⟨Z2568,Z5995,Z2568,Z2568⟩,⟨Z3270,Z6923,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R (R Z7101 u21 21) u85 85),(R u65 Z65 65)⟩,⟨(R Z1174 u21 21),Z4665,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1995 101),Z5402,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6438 u21 21) u85 85),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3830,Z7339,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1396 27),(R Z4963 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2235 44),Z5541,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2925 57),(R Z6706 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z670,Z4178,(R (R (R Z7622 u21 21) u85 85) u128 128),Z670⟩,⟨(R u27 Z1560 27),(R Z5093 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2420,(R (R Z5779 u36 36) u56 56),Z2420,Z2420⟩,⟨(R u121 Z3138 121),Z6843,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,Z4488,(R Z7762 u128 128),Z830⟩,⟨Z1813,(R Z5274 u36 36),Z1813,Z1813⟩,⟨Z2606,(R (R Z6052 u21 21) u85 85),Z2606,Z2606⟩,⟨Z3337,(R (R (R Z6970 u21 21) u85 85) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7124,(R u65 Z117 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z4712 u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u72 Z2053 72),(R Z5430 u22 22),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2799,Z6477,Z2799,Z2799⟩⟩,⟨⟨(R u74 Z489 74),Z3879,(R Z7376 u128 128),(R u74 Z489 74)⟩,⟨(R u91 Z1429 91),(R Z5013 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),(R Z5588 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2946,Z6732,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z704 74),Z4272,Z7652,(R u74 Z704 74)⟩,⟨Z1606,Z5122,Z1606,Z1606⟩,⟨(R u44 Z2441 44),(R Z5843 u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3181,(R Z6862 u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u91 Z970 91),Z4542,Z7789,(R u91 Z970 91)⟩,⟨(R Z1868 u108 108),(R (R Z5323 u22 22) u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2646,Z6094,Z2646,Z2646⟩,⟨Z3385,Z6996,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7024,(R u1 Z15 1)⟩,⟨Z1022,(R Z4588 u36 36),Z7834,Z1022⟩,⟨(R u101 Z1901 101),Z5358,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2684,Z6156,Z2684,Z2684⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3752,(R Z7151 u128 128),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4918,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,(R Z5474 u22 22),Z2148,Z2148⟩,⟨Z2845,(R Z6598 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z546 91),Z4088,(R (R Z7583 u21 21) u85 85),(R u91 Z546 91)⟩,⟨Z1513,Z5048,Z1513,Z1513⟩,⟨Z2366,Z5680,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6777,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z751 80),(R (R Z4354 u22 22) u56 56),Z7683,(R u80 Z751 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5178,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2532 121),Z5958,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3234,Z6892,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7058,(R u65 Z32 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4644,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1960 37),Z5383,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2703 37),(R (R Z6413 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3799,(R (R Z7322 u21 21) u85 85),(R Z321 u8 8)⟩,⟨(R u91 Z1382 91),Z4940,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2214,Z5509,Z2214,Z2214⟩,⟨Z2897,Z6653,Z2897,Z2897⟩⟩,⟨⟨Z619,Z4138,(R (R Z7603 u21 21) u85 85),Z619⟩,⟨Z1544,(R Z5078 u36 36),Z1544,Z1544⟩,⟨Z2398,(R Z5748 u56 56),Z2398,Z2398⟩,⟨(R Z3102 u108 108),Z6823,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4440,Z7744,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1763,Z5240,Z1763,Z1763⟩,⟨Z2579,Z6005,Z2579,Z2579⟩,⟨Z3277,Z6929,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R (R Z7105 u21 21) u85 85),Z88⟩,⟨Z1193,Z4670,Z1193,Z1193⟩,⟨(R u101 Z1999 101),Z5407,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2781,(R (R (R Z6445 u21 21) u85 85) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3854,Z7349,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1400 27),Z4983,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z5547 u36 36) u56 56),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2933 121),(R (R Z6718 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z681,Z4210,(R (R Z7627 u21 21) u85 85),Z681⟩,⟨(R u27 Z1570 27),(R Z5100 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2427,(R (R Z5785 u36 36) u56 56),Z2427,Z2427⟩,⟨(R u121 Z3149 121),(R Z6847 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u18 Z898 18),Z4504,Z7771,(R u18 Z898 18)⟩,⟨Z1845,Z5293,Z1845,Z1845⟩,⟨Z2619,Z6062,Z2619,Z2619⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7132,(R u65 Z127 65)⟩,⟨Z1236,Z4722,Z1236,Z1236⟩,⟨(R u72 Z2057 72),(R Z5441 u22 22),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2803,Z6487,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z501 74),Z3884,Z7392,(R u74 Z501 74)⟩,⟨Z1470,(R Z5019 u36 36),Z1470,Z1470⟩,⟨Z2329,(R Z5594 u56 56),Z2329,Z2329⟩,⟨(R u57 Z2952 57),Z6738,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4278,Z7657,(R u80 (R u74 Z710 74) 80)⟩,⟨Z1621,Z5136,Z1621,Z1621⟩,⟨Z2449,(R Z5849 u56 56),Z2449,Z2449⟩,⟨Z3194,Z6872,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z979 91),Z4552,(R Z7795 u128 128),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z5328,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2656,Z6106,Z2656,Z2656⟩,⟨Z3403,(R Z7000 u128 128),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,Z7028,(R u65 Z19 65)⟩,⟨(R Z1036 u82 82),Z4598,(R Z7839 u128 128),(R Z1036 u82 82)⟩,⟨(R u101 Z1932 101),(R Z5369 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2688,(R (R Z6241 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3759,Z7161,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1330 u10 10),Z4923,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2161 74),(R (R Z5490 u22 22) u56 56),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2853,Z6611,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),Z4098,(R (R Z7589 u21 21) u85 85),(R u91 Z558 91)⟩,⟨(R Z1522 u22 22),Z5054,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2374,Z5690,Z2374,Z2374⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6808 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4378,Z7701,(R u80 Z755 80)⟩,⟨(R Z1737 u38 38),(R Z5187 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u18 Z2545 18),(R (R Z5980 u21 21) u85 85),(R u18 Z2545 18),(R u18 Z2545 18)⟩,⟨(R Z3258 u128 128),Z6897,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z7065,(R u1 Z36 1)⟩,⟨Z1148,Z4652,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5390,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2729 101),(R (R Z6418 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z326,Z3814,(R (R Z7327 u21 21) u85 85),Z326⟩,⟨(R u91 Z1387 91),Z4949,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2221 u108 108),Z5525,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2906 u128 128),Z6678,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z640,Z4148,(R (R Z7608 u21 21) u85 85),Z640⟩,⟨Z1548,(R Z5084 u56 56),Z1548,Z1548⟩,⟨Z2406,(R Z5765 u36 36),Z2406,Z2406⟩,⟨(R u57 Z3110 57),Z6827,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4458,Z7754,(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1788 u36 36),Z5245,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2590 u82 82),Z6018,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R Z3286 u56 56),(R (R Z6961 u21 21) u85 85),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z7110,(R u1 Z92 1)⟩,⟨(R Z1197 u85 85),Z4682,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5413 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2790,Z6459,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z398 72),Z3862,Z7362,(R u72 Z398 72)⟩,⟨(R u91 Z1421 91),Z4989,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2285 37),(R Z5562 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2938 121),Z6722,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4236,(R (R (R Z7631 u21 21) u85 85) u128 128),(R Z695 u16 16)⟩,⟨(R u91 Z1584 91),Z5107,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2432,Z5799,Z2432,Z2432⟩,⟨Z3166,Z6852,Z3166,Z3166⟩⟩,⟨⟨(R (R u18 Z908 18) u22 22),Z4520,(R Z7775 u128 128),(R (R u18 Z908 18) u22 22)⟩,⟨Z1851,Z5300,Z1851,Z1851⟩,⟨Z2626,Z6068,Z2626,Z2626⟩,⟨Z3372,Z6980,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R Z7136 u128 128),Z141⟩,⟨Z1242,Z4904,Z1242,Z1242⟩,⟨(R u121 Z2093 121),(R Z5451 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2819,Z6546,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z508 74),Z3891,(R (R Z7568 u21 21) u85 85),(R u74 Z508 74)⟩,⟨(R Z1495 u85 85),Z5029,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2342,Z5633,Z2342,Z2342⟩,⟨(R u121 Z2973 121),Z6743,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4288,Z7663,(R u74 Z714 74)⟩,⟨(R Z1631 u16 16),(R Z5161 u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u80 Z2465 80),Z5854,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3204,Z6876,Z3204,Z3204⟩⟩,⟨⟨Z989,(R Z4562 u36 36),Z7806,Z989⟩,⟨(R u37 Z1886 37),(R Z5336 u56 56),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6122,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3434,Z7005,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7011,(R u1 Z5 1)⟩,⟨(R u18 Z1001 18),(R (R Z4574 u36 36) u56 56),(R Z7811 u128 128),(R u18 Z1001 18)⟩,⟨(R u101 Z1892 101),Z5346,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2677,Z6134,Z2677,Z2677⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3696,Z7142,(R (R Z166 u8 8) u36 36)⟩,⟨Z1249,Z4909,Z1249,Z1249⟩,⟨Z2112,(R Z5463 u22 22),Z2112,Z2112⟩,⟨(R Z2830 u56 56),Z6572,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4074,(R (R Z7574 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1501,Z5037,Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z5644,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2978 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z735,(R Z4300 u56 56),Z7675,Z735⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5169,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2493 57),(R Z5869 u56 56),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3209,(R Z6882 u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3548,(R Z7033 u128 128),(R u65 Z24 65)⟩,⟨(R Z1041 u82 82),Z4614,Z7844,(R Z1041 u82 82)⟩,⟨(R u101 Z1938 101),(R Z5376 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2694,(R Z6289 u128 128),Z2694,Z2694⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3787,Z7167,(R (R Z272 u22 22) u38 38)⟩,⟨(R u27 Z1368 27),Z4930,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2171 44),(R Z5496 u22 22),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2858,Z6620,Z2858,Z2858⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4112,(R (R Z7595 u21 21) u85 85),(R (R Z586 u10 10) u16 16)⟩,⟨Z1533,Z5067,Z1533,Z1533⟩,⟨Z2380,(R Z5703 u56 56),Z2380,Z2380⟩,⟨(R u44 Z3069 44),(R (R Z6814 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z765,(R Z4408 u56 56),Z7736,Z765⟩,⟨Z1754,(R Z5204 u56 56),Z1754,Z1754⟩,⟨Z2558,Z5991,Z2558,Z2558⟩,⟨Z3265,Z6920,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3595,(R (R Z7097 u21 21) u85 85),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1168,(R Z4660 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1985 101),(R Z5399 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2753,(R (R Z6429 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3822,Z7334,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1393 91),(R Z4958 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2229 44),(R Z5532 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2911 u128 128),(R Z6698 u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z666,Z4166,(R (R Z7619 u21 21) u85 85),Z666⟩,⟨(R u27 Z1554 27),(R Z5090 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2415,(R Z5774 u36 36),Z2415,Z2415⟩,⟨(R u121 Z3132 121),Z6839,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z822 80),(R Z4474 u36 36),Z7759,(R u80 Z822 80)⟩,⟨Z1801,Z5255,Z1801,Z1801⟩,⟨Z2597,(R (R Z6049 u21 21) u85 85),Z2597,Z2597⟩,⟨Z3321,(R (R Z6967 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7116,(R u1 Z104 1)⟩,⟨Z1206,Z4704,Z1206,Z1206⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5421 u22 22) u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2796,Z6473,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3874,Z7373,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1426 91),Z4997,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z5579,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2943 121),Z6728,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4250,Z7648,(R u80 Z701 80)⟩,⟨(R u91 Z1592 91),Z5119,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2437,(R Z5828 u56 56),Z2437,Z2437⟩,⟨Z3178,Z6859,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z954 27),Z4536,(R Z7786 u128 128),(R u27 Z954 27)⟩,⟨(R Z1865 u108 108),(R Z5318 u22 22),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2642,Z6085,Z2642,Z2642⟩,⟨Z3380,Z6992,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7015 u128 128),(R u1 Z9 1)⟩,⟨(R u18 Z1005 18),(R Z4580 u36 36),(R Z7816 u128 128),(R u18 Z1005 18)⟩,⟨(R u101 Z1896 101),(R Z5353 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2681,Z6146,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z186 72),Z3746,Z7147,(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4915,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,(R (R (R Z5469 u22 22) u36 36) u56 56),Z2122,Z2122⟩,⟨Z2839,Z6584,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z529 27),(R Z4082 u36 36),(R (R Z7578 u21 21) u85 85),(R u27 Z529 27)⟩,⟨Z1507,Z5042,Z1507,Z1507⟩,⟨Z2358,(R Z5665 u36 36),Z2358,Z2358⟩,⟨(R u121 Z2982 121),Z6774,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4326 u22 22),Z7679,(R Z745 u16 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5174 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2523 121),Z5953,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3219,Z6889,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R (R Z7055 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1141,Z4628,(R Z7848 u128 128),Z1141⟩,⟨Z1957,(R Z5380 u36 36),Z1957,Z1957⟩,⟨Z2698,(R (R Z6404 u21 21) u85 85),Z2698,Z2698⟩⟩,⟨⟨Z298,Z3793,(R Z7171 u128 128),Z298⟩,⟨(R u91 Z1379 91),Z4935,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2179 44),(R Z5506 u22 22),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2891,(R Z6626 u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4127,(R (R Z7600 u21 21) u85 85),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1540,Z5075,Z1540,Z1540⟩,⟨Z2389,Z5735,Z2389,Z2389⟩,⟨(R (R Z3099 u108 108) u128 128),Z6819,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4432 u36 36),(R Z7740 u128 128),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1760,Z5227,Z1760,Z1760⟩,⟨Z2570,Z5996,Z2570,Z2570⟩,⟨Z3271,Z6924,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3614,(R (R Z7102 u21 21) u85 85),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1181,Z4666,Z1181,Z1181⟩,⟨(R u101 Z1996 101),(R Z5404 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6440 u21 21) u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3835,Z7340,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1397 27),(R Z4964 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2236 44),(R Z5544 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2929 57),(R Z6710 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z671,Z4180,(R (R Z7623 u21 21) u85 85),Z671⟩,⟨(R u27 Z1564 27),(R Z5095 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2421,(R Z5780 u36 36),Z2421,Z2421⟩,⟨(R u121 Z3142 121),Z6844,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4490,(R Z7767 u128 128),(R u65 Z872 65)⟩,⟨Z1814,Z5285,Z1814,Z1814⟩,⟨Z2615,Z6053,Z2615,Z2615⟩,⟨Z3339,Z6972,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7128,(R u65 Z118 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z4714 u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨Z2054,(R Z5431 u22 22),Z2054,Z2054⟩,⟨Z2800,Z6479,Z2800,Z2800⟩⟩,⟨⟨(R u74 Z495 74),Z3881,(R Z7387 u128 128),(R u74 Z495 74)⟩,⟨(R u91 Z1430 91),(R Z5014 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z5589,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2947 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,(R Z4274 u36 36),Z7654,Z707⟩,⟨Z1608,Z5124,Z1608,Z1608⟩,⟨Z2443,Z5844,Z2443,Z2443⟩,⟨Z3183,Z6869,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z971 91),Z4544,(R Z7790 u128 128),(R u91 Z971 91)⟩,⟨(R Z1869 u108 108),(R Z5324 u22 22),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2647,Z6095,Z2647,Z2647⟩,⟨Z3386,Z6997,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7025,(R u1 Z16 1)⟩,⟨Z1025,Z4592,Z7835,Z1025⟩,⟨(R u101 Z1902 101),Z5360,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2685,Z6158,Z2685,Z2685⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3754,Z7158,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4919,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2150 74),(R (R Z5477 u22 22) u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2847,Z6605,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z548 91),Z4092,(R (R Z7585 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1516,Z5049,Z1516,Z1516⟩,⟨Z2367,Z5687,Z2367,Z2367⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6778 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4360 u22 22),Z7688,(R u80 Z752 80)⟩,⟨Z1712,Z5180,Z1712,Z1712⟩,⟨Z2537,(R (R Z5977 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3237,Z6893,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7060,(R u65 Z33 65)⟩,⟨(R Z1145 u85 85),Z4646,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R Z5386 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2706 37),(R (R Z6414 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3810,(R (R Z7323 u21 21) u85 85),(R Z322 u8 8)⟩,⟨(R u91 Z1383 91),Z4945,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2217 u108 108),Z5514,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2898,Z6655,Z2898,Z2898⟩⟩,⟨⟨Z621,Z4142,(R (R (R Z7604 u21 21) u85 85) u128 128),Z621⟩,⟨Z1545,Z5079,Z1545,Z1545⟩,⟨Z2401,(R Z5749 u56 56),Z2401,Z2401⟩,⟨(R (R Z3103 u108 108) u128 128),Z6824,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4444,Z7745,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1765,Z5241,Z1765,Z1765⟩,⟨Z2581,Z6007,Z2581,Z2581⟩,⟨Z3280,Z6930,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R (R (R Z7106 u21 21) u85 85) u128 128),(R u1 Z89 1)⟩,⟨Z1194,Z4672,Z1194,Z1194⟩,⟨(R u101 Z2000 101),(R Z5408 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2783,(R (R (R Z6446 u21 21) u85 85) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z395 72),Z3858,Z7351,(R u72 Z395 72)⟩,⟨(R u27 Z1401 27),Z4984,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2276,(R Z5548 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z691,Z4212,(R (R Z7628 u21 21) u85 85),Z691⟩,⟨(R u27 Z1571 27),Z5102,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2429,Z5789,Z2429,Z2429⟩,⟨(R u121 Z3150 121),Z6848,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R u18 Z904 18) u22 22),Z4512,Z7772,(R (R u18 Z904 18) u22 22)⟩,⟨Z1847,(R Z5294 u56 56),Z1847,Z1847⟩,⟨Z2620,Z6065,Z2620,Z2620⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,Z7133,(R u65 Z129 65)⟩,⟨(R u72 Z1239 72),Z4724,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2058,(R Z5443 u22 22),Z2058,Z2058⟩,⟨Z2804,Z6488,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z504 74),Z3886,(R Z7394 u128 128),(R u74 Z504 74)⟩,⟨Z1476,Z5021,Z1476,Z1476⟩,⟨Z2332,Z5595,Z2332,Z2332⟩,⟨(R u57 Z2953 57),Z6739,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4280,Z7658,(R u80 Z711 80)⟩,⟨Z1624,Z5141,Z1624,Z1624⟩,⟨(R u44 Z2452 44),Z5850,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3201,(R Z6873 u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z980 91),(R Z4556 u36 36),Z7803,(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z5333,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2662,(R (R Z6117 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3408,Z7001,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7029,(R u65 Z20 65)⟩,⟨(R Z1037 u82 82),Z4600,Z7840,(R Z1037 u82 82)⟩,⟨(R u101 Z1933 101),Z5370,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2690,Z6251,Z2690,Z2690⟩⟩,⟨⟨Z247,Z3763,(R Z7162 u128 128),Z247⟩,⟨(R u74 Z1345 74),Z4924,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2162 74),(R Z5491 u22 22),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2854,Z6614,Z2854,Z2854⟩⟩,⟨⟨Z560,Z4100,(R (R Z7591 u21 21) u85 85),Z560⟩,⟨(R Z1525 u22 22),Z5060,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2376,Z5691,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6809 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4380,Z7702,(R u80 Z757 80)⟩,⟨Z1749,(R Z5188 u56 56),Z1749,Z1749⟩,⟨(R u18 Z2551 18),Z5982,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨(R Z3259 u128 128),Z6898,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3578,Z7066,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1154,Z4656,Z1154,Z1154⟩,⟨(R u37 Z1971 37),Z5391,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2732 101),(R (R Z6419 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z352,Z3816,(R (R Z7328 u21 21) u85 85),Z352⟩,⟨(R u91 Z1388 91),(R Z4954 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z5526,Z2222,Z2222⟩,⟨(R Z2907 u128 128),Z6682,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z642,(R Z4152 u36 36),(R (R Z7609 u21 21) u85 85),Z642⟩,⟨Z1549,Z5085,Z1549,Z1549⟩,⟨Z2407,(R (R Z5770 u36 36) u56 56),Z2407,Z2407⟩,⟨(R u57 Z3112 57),Z6829,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4460,Z7755,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1791,Z5249,Z1791,Z1791⟩,⟨(R Z2591 u82 82),Z6020,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R Z3289 u56 56),(R (R Z6962 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z7112,(R u1 Z99 1)⟩,⟨(R Z1198 u85 85),Z4686,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5414 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2792,Z6460,Z2792,Z2792⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3864,Z7367,(R u80 (R u72 Z399 72) 80)⟩,⟨(R u91 Z1422 91),(R Z4992 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2291 37),Z5567,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2939 121),Z6723,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4240 u56 56),Z7643,(R (R Z697 u10 10) u16 16)⟩,⟨(R u91 Z1585 91),Z5108,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2433,(R Z5811 u56 56),Z2433,Z2433⟩,⟨Z3172,Z6853,Z3172,Z3172⟩⟩,⟨⟨(R (R u18 Z909 18) u22 22),Z4524,Z7782,(R (R u18 Z909 18) u22 22)⟩,⟨Z1854,Z5304,Z1854,Z1854⟩,⟨Z2627,Z6070,Z2627,Z2627⟩,⟨Z3373,(R Z6981 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z155,Z3689,Z7137,Z155⟩,⟨(R u72 Z1243 72),Z4905,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2096 121),(R Z5452 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,Z6554,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z509 74),Z4050,(R (R Z7569 u21 21) u85 85),(R u74 Z509 74)⟩,⟨Z1496,(R Z5032 u56 56),Z1496,Z1496⟩,⟨Z2345,(R Z5634 u56 56),Z2345,Z2345⟩,⟨(R u121 Z2974 121),Z6744,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4290,Z7664,(R u74 Z715 74)⟩,⟨(R u80 Z1635 80),Z5162,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u80 Z2470 80),(R Z5857 u56 56),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3205 u128 128),(R Z6877 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u18 Z990 18),(R Z4564 u36 36),(R Z7807 u128 128),(R u18 Z990 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5337,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6124,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3437,Z7006,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z7012,(R u1 Z6 1)⟩,⟨(R u18 Z1002 18),(R (R Z4575 u36 36) u56 56),Z7812,(R u18 Z1002 18)⟩,⟨(R u101 Z1893 101),Z5347,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2678,Z6136,Z2678,Z2678⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3729,Z7143,(R (R Z167 u8 8) u36 36)⟩,⟨Z1254,Z4912,Z1254,Z1254⟩,⟨Z2117,(R (R Z5464 u22 22) u36 36),Z2117,Z2117⟩,⟨(R Z2831 u56 56),Z6577,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z520 27),Z4076,(R (R Z7575 u21 21) u85 85),(R u27 Z520 27)⟩,⟨Z1503,(R Z5038 u56 56),Z1503,Z1503⟩,⟨(R Z2354 u38 38),(R Z5648 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2979 121),Z6767,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4302,Z7676,Z739⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5170,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2499 57),(R Z5870 u56 56),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3210 u128 128),(R Z6883 u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7034,(R u65 Z25 65)⟩,⟨Z1135,Z4616,(R Z7845 u128 128),Z1135⟩,⟨(R u101 Z1939 101),(R Z5377 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2695,(R (R Z6401 u21 21) u85 85),Z2695,Z2695⟩⟩,⟨⟨(R u72 Z285 72),Z3789,Z7168,(R u72 Z285 72)⟩,⟨(R u27 Z1369 27),Z4931,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u44 Z2172 44),(R (R Z5503 u22 22) u56 56),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2886,Z6621,Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4114,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1535,Z5070,Z1535,Z1535⟩,⟨Z2381,Z5705,Z2381,Z2381⟩,⟨(R u44 Z3072 44),(R (R Z6815 u21 21) u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z770,Z4412,Z7737,Z770⟩,⟨Z1755,Z5205,Z1755,Z1755⟩,⟨(R u18 Z2559 18),Z5993,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3267,Z6921,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R (R Z7098 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R Z1169 u21 21),Z4662,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1986 101),Z5400,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6433 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z385 72),Z3823,Z7335,(R u72 Z385 72)⟩,⟨Z1394,(R Z4959 u22 22),Z1394,Z1394⟩,⟨(R u44 Z2230 44),(R Z5538 u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2918 57),Z6702,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z668,Z4170,(R (R Z7620 u21 21) u85 85),Z668⟩,⟨(R u27 Z1558 27),(R Z5091 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2416,(R (R Z5775 u36 36) u56 56),Z2416,Z2416⟩,⟨(R u121 Z3136 121),Z6840,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4476 u36 36),Z7760,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1811,(R Z5269 u36 36),Z1811,Z1811⟩,⟨Z2600,(R (R Z6050 u21 21) u85 85),Z2600,Z2600⟩,⟨Z3322,(R (R Z6968 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7118,(R u65 Z115 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4710 u56 56),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2043,(R Z5424 u22 22),Z2043,Z2043⟩,⟨Z2797,Z6475,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3875,Z7374,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1427 91),Z4999,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R Z5582 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2944 121),Z6729,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4252,Z7649,(R u74 Z702 74)⟩,⟨(R u91 Z1597 91),Z5120,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2438,(R Z5832 u56 56),Z2438,Z2438⟩,⟨Z3179,Z6860,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z964 91),(R Z4538 u56 56),Z7787,(R u91 Z964 91)⟩,⟨(R Z1866 u108 108),(R Z5320 u22 22),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2644,Z6086,Z2644,Z2644⟩,⟨Z3382,Z6993,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3463,Z7022,(R u1 Z10 1)⟩,⟨Z1008,(R Z4582 u36 36),(R Z7817 u128 128),Z1008⟩,⟨(R u101 Z1898 101),Z5356,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2682,Z6150,Z2682,Z2682⟩⟩,⟨⟨Z191,Z3749,Z7148,Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4916,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2128 44),(R (R Z5470 u22 22) u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2840,Z6586,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z531 27),(R Z4084 u36 36),(R (R Z7579 u21 21) u85 85),(R u27 Z531 27)⟩,⟨Z1510,Z5044,Z1510,Z1510⟩,⟨Z2361,(R Z5669 u36 36),Z2361,Z2361⟩,⟨Z2998,Z6775,Z2998,Z2998⟩⟩,⟨⟨(R Z747 u16 16),(R Z4344 u22 22),Z7680,(R Z747 u16 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5175,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2525 121),Z5955,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3221,Z6890,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z7056,(R u65 Z30 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4636 u56 56),(R Z7850 u128 128),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1958,(R Z5381 u36 36),Z1958,Z1958⟩,⟨Z2699,(R (R Z6405 u21 21) u85 85),Z2699,Z2699⟩⟩,⟨⟨Z300,Z3794,(R Z7172 u128 128),Z300⟩,⟨(R u91 Z1380 91),(R Z4937 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2207,(R Z5507 u22 22),Z2207,Z2207⟩,⟨Z2892,(R Z6627 u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z605 74),(R Z4131 u22 22),(R (R Z7601 u21 21) u85 85),(R u74 Z605 74)⟩,⟨Z1541,Z5076,Z1541,Z1541⟩,⟨Z2392,Z5741,Z2392,Z2392⟩,⟨(R Z3100 u128 128),Z6820,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z809 80),Z4436,Z7742,(R u80 Z809 80)⟩,⟨Z1761,Z5228,Z1761,Z1761⟩,⟨Z2573,Z5998,Z2573,Z2573⟩,⟨Z3274,Z6927,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R (R Z7103 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1183,Z4667,Z1183,Z1183⟩,⟨(R u101 Z1997 101),Z5405,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6441 u21 21) u85 85),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3837,Z7341,(R u72 Z392 72)⟩,⟨(R u27 Z1398 27),Z4967,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2239 44),(R Z5545 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2931 121),Z6713,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z679,Z4182,(R (R Z7624 u21 21) u85 85),Z679⟩,⟨(R u27 Z1565 27),(R (R Z5098 u22 22) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2424,(R (R Z5783 u36 36) u56 56),Z2424,Z2424⟩,⟨(R u121 Z3143 121),Z6845,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4500 u56 56),(R Z7768 u128 128),(R (R Z878 u82 82) u85 85)⟩,⟨Z1815,Z5290,Z1815,Z1815⟩,⟨Z2616,Z6055,Z2616,Z2616⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,Z7129,(R u65 Z125 65)⟩,⟨Z1232,(R Z4716 u56 56),Z1232,Z1232⟩,⟨(R u72 Z2055 72),(R Z5432 u22 22),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2801,Z6480,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z498 74),Z3882,Z7388,(R u74 Z498 74)⟩,⟨Z1446,(R (R Z5017 u36 36) u56 56),Z1446,Z1446⟩,⟨(R u101 Z2322 101),Z5591,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2950 57),Z6736,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4275 u36 36),Z7655,(R u80 (R u74 Z708 74) 80)⟩,⟨Z1615,Z5131,Z1615,Z1615⟩,⟨(R u44 Z2446 44),(R Z5847 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3192,Z6870,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z973 91),Z4546,Z7791,(R u91 Z973 91)⟩,⟨(R Z1870 u108 108),(R Z5325 u22 22),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2649,(R Z6098 u128 128),Z2649,Z2649⟩,⟨Z3388,Z6998,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R Z7026 u128 128),(R u1 Z17 1)⟩,⟨Z1033,Z4594,(R Z7836 u128 128),Z1033⟩,⟨(R u101 Z1903 101),(R Z5363 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2686,Z6162,Z2686,Z2686⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,Z7159,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4921,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2152 74),(R Z5478 u22 22),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2850,Z6608,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z554 91),Z4094,(R (R (R Z7587 u21 21) u85 85) u128 128),(R u91 Z554 91)⟩,⟨Z1519,(R Z5051 u56 56),Z1519,Z1519⟩,⟨Z2368,Z5688,Z2368,Z2368⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6806 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4368 u22 22),Z7695,(R u80 Z753 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5184,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2541,(R (R Z5978 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3251,Z6895,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7063,(R u65 Z34 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4648,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),Z5387,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2708 37),(R (R Z6416 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3811,(R (R Z7324 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R u91 Z1384 91),Z4947,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2219 u108 108),Z5516,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2901,Z6666,Z2901,Z2901⟩⟩,⟨⟨Z631,Z4146,(R (R Z7606 u21 21) u85 85),Z631⟩,⟨Z1546,Z5081,Z1546,Z1546⟩,⟨Z2403,(R Z5758 u36 36),Z2403,Z2403⟩,⟨Z3105,Z6825,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4446,Z7746,(R u80 (R u72 Z814 72) 80)⟩,⟨(R Z1786 u36 36),Z5242,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2584,Z6014,Z2584,Z2584⟩,⟨Z3283,(R Z6931 u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7108,(R u1 Z90 1)⟩,⟨(R Z1195 u85 85),(R Z4678 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,Z5409,Z2009,Z2009⟩,⟨Z2784,Z6457,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3859,Z7354,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u27 Z1402 27),Z4985,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2278 37),(R Z5550 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2935 121),Z6720,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4222,(R (R (R Z7629 u21 21) u85 85) u128 128),(R (R Z692 u10 10) u16 16)⟩,⟨(R u27 Z1572 27),Z5103,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2430,(R Z5792 u56 56),Z2430,Z2430⟩,⟨Z3155,Z6850,Z3155,Z3155⟩⟩,⟨⟨(R (R u18 Z905 18) u22 22),(R Z4514 u36 36),Z7773,(R (R u18 Z905 18) u22 22)⟩,⟨Z1848,Z5295,Z1848,Z1848⟩,⟨Z2621,Z6066,Z2621,Z2621⟩,⟨Z3357,Z6978,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z7134,(R u65 Z130 65)⟩,⟨Z1240,Z4728,Z1240,Z1240⟩,⟨(R u57 Z2067 57),(R Z5447 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2805,Z6534,Z2805,Z2805⟩⟩,⟨⟨(R u74 Z506 74),Z3887,(R Z7396 u128 128),(R u74 Z506 74)⟩,⟨Z1483,Z5022,Z1483,Z1483⟩,⟨Z2339,Z5596,Z2339,Z2339⟩,⟨(R u57 Z2954 57),Z6740,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4284,Z7661,(R u80 Z712 80)⟩,⟨(R Z1627 u16 16),(R Z5144 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2459 u16 16),Z5851,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3202,Z6874,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z982 91),(R Z4558 u36 36),Z7804,(R u91 Z982 91)⟩,⟨(R u37 Z1881 37),Z5334,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6118 u21 21) u85 85),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3432,Z7003,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7030 u128 128),(R u65 Z21 65)⟩,⟨(R Z1038 u82 82),(R Z4608 u56 56),(R Z7841 u128 128),(R Z1038 u82 82)⟩,⟨(R u101 Z1934 101),Z5372,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2691,Z6264,Z2691,Z2691⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3767,Z7163,(R (R Z269 u8 8) u38 38)⟩,⟨(R u74 Z1352 74),Z4925,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2163 74),(R Z5493 u22 22),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2855,Z6617,Z2855,Z2855⟩⟩,⟨⟨Z565,Z4104,(R (R Z7592 u21 21) u85 85),Z565⟩,⟨Z1528,Z5061,Z1528,Z1528⟩,⟨Z2377,Z5695,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6810 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4382 u36 36),Z7703,(R u80 Z758 80)⟩,⟨Z1750,(R Z5189 u56 56),Z1750,Z1750⟩,⟨Z2553,Z5984,Z2553,Z2553⟩,⟨(R Z3260 u128 128),Z6899,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R Z7067 u128 128),(R u1 Z39 1)⟩,⟨Z1156,(R Z4657 u56 56),Z1156,Z1156⟩,⟨(R u37 Z1972 37),Z5394,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2734 101),(R (R Z6420 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z380 72),Z3817,(R (R Z7329 u21 21) u85 85),(R u72 Z380 72)⟩,⟨(R u91 Z1389 91),(R Z4955 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2224 44),Z5527,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2908,Z6690,Z2908,Z2908⟩⟩,⟨⟨Z643,Z4154,(R (R Z7610 u21 21) u85 85),Z643⟩,⟨Z1550,Z5086,Z1550,Z1550⟩,⟨Z2409,(R Z5771 u36 36),Z2409,Z2409⟩,⟨(R u57 Z3117 57),Z6830,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z819 80),Z4464,Z7756,(R u80 Z819 80)⟩,⟨Z1797,Z5251,Z1797,Z1797⟩,⟨(R Z2592 u82 82),Z6022,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R Z3290 u56 56),(R (R Z6963 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7113,(R u1 Z100 1)⟩,⟨Z1199,Z4688,Z1199,Z1199⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5415,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2793,Z6461,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z402 72),Z3866,(R Z7369 u128 128),(R u72 Z402 72)⟩,⟨(R u91 Z1423 91),Z4994,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),(R Z5568 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),Z6725,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4242,Z7644,(R u80 (R u74 Z698 74) 80)⟩,⟨(R u91 Z1586 91),(R Z5111 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2434,(R Z5813 u56 56),Z2434,Z2434⟩,⟨Z3173,(R Z6855 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z936,Z4526,Z7783,Z936⟩,⟨Z1856,Z5305,Z1856,Z1856⟩,⟨Z2630,Z6072,Z2630,Z2630⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3690,Z7139,(R Z162 u8 8)⟩,⟨Z1245,(R Z4906 u22 22),Z1245,Z1245⟩,⟨(R u121 Z2102 121),(R Z5457 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,Z6562,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z510 74),Z4060,(R (R Z7570 u21 21) u85 85),(R u74 Z510 74)⟩,⟨(R Z1498 u85 85),Z5033,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2348,Z5635,Z2348,Z2348⟩,⟨(R u121 Z2975 121),Z6745,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4296,Z7665,(R u74 Z716 74)⟩,⟨(R u80 Z1644 80),Z5165,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2476 80),Z5860,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3206 u128 128),Z6878,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u18 Z992 18),(R Z4566 u36 36),Z7808,(R u18 Z992 18)⟩,⟨(R u101 Z1889 101),Z5339,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2674,Z6129,Z2674,Z2674⟩,⟨Z3441,Z7007,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,Z7013,(R u1 Z7 1)⟩,⟨(R u18 Z1003 18),(R (R Z4576 u36 36) u56 56),(R Z7814 u128 128),(R u18 Z1003 18)⟩,⟨(R u101 Z1894 101),Z5349,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2679,Z6138,Z2679,Z2679⟩⟩,⟨⟨(R u72 Z184 72),Z3743,(R Z7144 u128 128),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4913,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2118 44),(R (R Z5465 u22 22) u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2834,Z6578,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z522 27),Z4078,(R (R Z7576 u21 21) u85 85),(R u27 Z522 27)⟩,⟨Z1504,Z5039,Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z5650,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2980 121),Z6771,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z742,Z4304,(R Z7677 u128 128),Z742⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5172,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2511,(R Z5871 u56 56),Z2511,Z2511⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,(R Z7035 u128 128),(R u65 Z26 65)⟩,⟨Z1136,Z4622,Z7846,Z1136⟩,⟨(R u101 Z1940 101),(R (R Z5378 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2696,(R (R Z6402 u21 21) u85 85),Z2696,Z2696⟩⟩,⟨⟨(R u72 Z287 72),Z3791,(R Z7169 u128 128),(R u72 Z287 72)⟩,⟨(R u27 Z1377 27),Z4932,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2175 44),(R (R Z5504 u22 22) u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2888,Z6623,Z2888,Z2888⟩⟩,⟨⟨(R u74 Z593 74),Z4116,(R (R Z7597 u21 21) u85 85),(R u74 Z593 74)⟩,⟨Z1537,Z5071,Z1537,Z1537⟩,⟨Z2382,(R (R Z5713 u36 36) u56 56),Z2382,Z2382⟩,⟨Z3074,(R (R Z6816 u21 21) u85 85),Z3074,Z3074⟩⟩,⟨⟨Z776,Z4416,Z7738,Z776⟩,⟨Z1756,(R Z5215 u22 22),Z1756,Z1756⟩,⟨(R u18 Z2560 18),Z5994,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3268,Z6922,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3603,(R (R Z7099 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1170 u21 21),Z4664,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1987 101),Z5401,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6434 u21 21) u85 85),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3824,Z7337,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u27 Z1395 27),(R (R Z4962 u22 22) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2233 44),Z5540,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2923 57),Z6704,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z669,Z4172,(R (R Z7621 u21 21) u85 85),Z669⟩,⟨(R u27 Z1559 27),(R (R Z5092 u22 22) u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,(R Z5776 u36 36),Z2418,Z2418⟩,⟨(R u121 Z3137 121),Z6842,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4486,Z7761,(R u80 Z826 80)⟩,⟨Z1812,(R Z5270 u36 36),Z1812,Z1812⟩,⟨Z2604,(R (R Z6051 u21 21) u85 85),Z2604,Z2604⟩,⟨Z3326,(R (R Z6969 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7119,(R u65 Z116 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z4711 u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u72 Z2047 72),(R (R Z5427 u22 22) u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2798,Z6476,Z2798,Z2798⟩⟩,⟨⟨(R u74 Z488 74),Z3876,Z7375,(R u74 Z488 74)⟩,⟨(R u91 Z1428 91),Z5000,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),(R Z5583 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2945 121),(R Z6730 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4254 u22 22),Z7650,(R u74 Z703 74)⟩,⟨(R u91 Z1598 91),Z5121,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2440 44),Z5841,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3180,Z6861,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z967 91),(R Z4540 u56 56),Z7788,(R u91 Z967 91)⟩,⟨Z1867,(R Z5321 u22 22),Z1867,Z1867⟩,⟨Z2645,Z6087,Z2645,Z2645⟩,⟨Z3384,Z6995,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7023,(R u1 Z11 1)⟩,⟨Z1014,(R Z4584 u36 36),Z7833,Z1014⟩,⟨(R u101 Z1899 101),Z5357,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2683,Z6154,Z2683,Z2683⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3750,Z7149,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4917 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2129 44),(R Z5473 u22 22),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z541 91),Z4086,(R (R Z7580 u21 21) u85 85),(R u91 Z541 91)⟩,⟨Z1512,Z5045,Z1512,Z1512⟩,⟨Z2362,Z5675,Z2362,Z2362⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6776,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4346 u22 22),Z7682,(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5176,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2529 121),Z5956,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3233,Z6891,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z7057,(R u65 Z31 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4640,(R Z7852 u128 128),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),Z5382,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2700,(R (R Z6410 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨Z318,Z3795,(R (R Z7320 u21 21) u85 85),Z318⟩,⟨(R u91 Z1381 91),Z4939,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2211,(R Z5508 u22 22),Z2211,Z2211⟩,⟨Z2895,(R Z6628 u128 128),Z2895,Z2895⟩⟩,⟨⟨Z618,Z4134,(R (R Z7602 u21 21) u85 85),Z618⟩,⟨Z1542,Z5077,Z1542,Z1542⟩,⟨Z2394,(R Z5747 u56 56),Z2394,Z2394⟩,⟨(R (R Z3101 u108 108) u128 128),Z6821,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z810 80),Z4438,Z7743,(R u80 Z810 80)⟩,⟨Z1762,Z5235,Z1762,Z1762⟩,⟨Z2578,Z6000,Z2578,Z2578⟩,⟨Z3276,Z6928,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3616,(R (R Z7104 u21 21) u85 85),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1184,Z4668,Z1184,Z1184⟩,⟨(R u101 Z1998 101),Z5406,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2780,(R (R Z6442 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3841,Z7347,(R u80 (R u72 Z393 72) 80)⟩,⟨(R u27 Z1399 27),Z4979,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2242 44),(R Z5546 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2932 121),Z6715,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z680,Z4184,(R (R Z7625 u21 21) u85 85),Z680⟩,⟨(R u27 Z1566 27),(R Z5099 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2425,(R (R Z5784 u36 36) u56 56),Z2425,Z2425⟩,⟨(R u121 Z3144 121),Z6846,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u18 Z887 18),Z4502,Z7770,(R u18 Z887 18)⟩,⟨Z1817,Z5292,Z1817,Z1817⟩,⟨Z2618,Z6056,Z2618,Z2618⟩,⟨Z3351,Z6974,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7131,(R u65 Z126 65)⟩,⟨Z1234,(R Z4720 u56 56),Z1234,Z1234⟩,⟨(R u72 Z2056 72),(R (R Z5439 u22 22) u56 56),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2802,Z6485,Z2802,Z2802⟩⟩,⟨⟨(R u74 Z499 74),Z3883,Z7390,(R u74 Z499 74)⟩,⟨(R Z1469 u21 21),(R Z5018 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,Z5593,Z2325,Z2325⟩,⟨(R u57 Z2951 57),Z6737,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4276 u36 36),Z7656,(R u80 (R u74 Z709 74) 80)⟩,⟨Z1617,Z5135,Z1617,Z1617⟩,⟨(R u44 Z2447 44),(R Z5848 u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3193,Z6871,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z977 91),Z4548,(R Z7793 u128 128),(R u91 Z977 91)⟩,⟨(R u37 Z1878 37),Z5327,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2651,(R Z6100 u128 128),Z2651,Z2651⟩,⟨Z3390,Z6999,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,Z7027,(R u1 Z18 1)⟩,⟨Z1035,Z4596,Z7837,Z1035⟩,⟨(R u101 Z1904 101),Z5366,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2687,(R Z6166 u128 128),Z2687,Z2687⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3757,Z7160,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,(R Z4922 u22 22),Z1307,Z1307⟩,⟨Z2160,(R Z5485 u22 22),Z2160,Z2160⟩,⟨Z2852,Z6609,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z557 91),Z4096,(R (R Z7588 u21 21) u85 85),(R u91 Z557 91)⟩,⟨(R Z1521 u22 22),(R Z5053 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2369,(R Z5689 u56 56),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6807 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4374,Z7699,(R u80 Z754 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5185,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2542,(R (R Z5979 u21 21) u85 85),Z2542,Z2542⟩,⟨Z3257,Z6896,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7064,Z35⟩,⟨(R Z1147 u82 82),Z4650,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1969 37),Z5388,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R (R Z6417 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3813,(R (R Z7326 u21 21) u85 85),(R Z324 u8 8)⟩,⟨(R u91 Z1385 91),(R Z4948 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2220 u108 108),Z5523,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2904,Z6674,Z2904,Z2904⟩⟩,⟨⟨Z639,Z4147,(R (R Z7607 u21 21) u85 85),Z639⟩,⟨Z1547,Z5082,Z1547,Z1547⟩,⟨Z2404,(R Z5761 u36 36),Z2404,Z2404⟩,⟨(R u57 Z3106 57),Z6826,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z815 80),(R Z4456 u56 56),(R Z7747 u128 128),(R u80 Z815 80)⟩,⟨(R Z1787 u36 36),Z5244,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2589 u82 82),Z6016,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R Z3285 u56 56),(R (R Z6959 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7109,(R u1 Z91 1)⟩,⟨(R Z1196 u85 85),(R Z4680 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2011,(R Z5412 u56 56),Z2011,Z2011⟩,⟨Z2786,Z6458,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3861,(R Z7361 u128 128),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1404 27),Z4986,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2284 37),(R Z5555 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2936 121),Z6721,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4226,(R (R Z7630 u21 21) u85 85),(R (R Z694 u10 10) u16 16)⟩,⟨(R u91 Z1580 91),(R Z5105 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,Z5793,Z2431,Z2431⟩,⟨Z3158,Z6851,Z3158,Z3158⟩⟩,⟨⟨(R (R u18 Z906 18) u22 22),(R Z4516 u36 36),Z7774,(R (R u18 Z906 18) u22 22)⟩,⟨Z1850,Z5296,Z1850,Z1850⟩,⟨Z2623,Z6067,Z2623,Z2623⟩,⟨Z3359,Z6979,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3666,Z7135,Z139⟩,⟨(R u72 Z1241 72),Z4732,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u57 Z2074 57),(R (R Z5450 u22 22) u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2806,Z6538,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z507 74),Z3890,(R (R Z7567 u21 21) u85 85),(R u74 Z507 74)⟩,⟨(R Z1494 u85 85),Z5026,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2341,(R Z5604 u56 56),Z2341,Z2341⟩,⟨(R u57 Z2955 57),Z6742,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4286,Z7662,(R u80 Z713 80)⟩,⟨(R Z1629 u16 16),(R (R Z5153 u36 36) u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2463,(R Z5853 u56 56),Z2463,Z2463⟩,⟨Z3203,Z6875,Z3203,Z3203⟩⟩,⟨⟨Z985,(R Z4560 u36 36),Z7805,Z985⟩,⟨(R u37 Z1885 37),Z5335,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6120 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3433,Z7004,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7031,(R u65 Z22 65)⟩,⟨(R Z1039 u82 82),Z4610,(R Z7842 u128 128),(R Z1039 u82 82)⟩,⟨(R u101 Z1936 101),(R Z5373 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2692,Z6269,Z2692,Z2692⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3784,Z7164,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1355 u82 82),Z4928,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2164 u108 108),(R Z5494 u22 22),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2856,Z6618,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z574 44),(R Z4108 u56 56),(R (R Z7593 u21 21) u85 85),(R u44 Z574 44)⟩,⟨Z1530,Z5065,Z1530,Z1530⟩,⟨Z2378,Z5696,Z2378,Z2378⟩,⟨Z3052,(R (R Z6812 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z759 80),Z4398,Z7733,(R u80 Z759 80)⟩,⟨Z1752,Z5196,Z1752,Z1752⟩,⟨(R u18 Z2554 18),Z5989,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨(R Z3262 u128 128),(R Z6900 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3589,(R (R Z7095 u21 21) u85 85),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1158,(R Z4658 u56 56),Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z5397,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2738 101),(R (R Z6425 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3818,(R (R (R Z7331 u21 21) u85 85) u128 128),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1390 91),(R (R Z4956 u22 22) u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2226 44),(R Z5528 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z2909 u128 128),Z6693,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z644,Z4158,(R (R (R Z7611 u21 21) u85 85) u128 128),Z644⟩,⟨Z1551,Z5087,Z1551,Z1551⟩,⟨Z2411,(R Z5772 u36 36),Z2411,Z2411⟩,⟨(R u57 Z3118 57),Z6833,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4468,Z7757,(R u80 (R u72 Z820 72) 80)⟩,⟨Z1799,Z5252,Z1799,Z1799⟩,⟨(R Z2593 u82 82),(R Z6028 u128 128),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3317,(R (R Z6965 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z7114,(R u1 Z101 1)⟩,⟨(R Z1200 u85 85),Z4690,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5416,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2794,Z6463,Z2794,Z2794⟩⟩,⟨⟨(R Z429 u10 10),Z3868,Z7371,(R Z429 u10 10)⟩,⟨(R u91 Z1424 91),Z4995,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),Z5572,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2941 121),Z6726,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4244,Z7646,(R u80 Z699 80)⟩,⟨(R u91 Z1590 91),Z5112,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,(R Z5819 u56 56),Z2435,Z2435⟩,⟨Z3174,Z6857,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z941 27),Z4528,Z7784,(R u27 Z941 27)⟩,⟨Z1857,Z5310,Z1857,Z1857⟩,⟨Z2632,Z6078,Z2632,Z2632⟩,⟨Z3376,Z6983,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3691,Z7140,(R (R Z163 u8 8) u36 36)⟩,⟨(R u72 Z1246 72),Z4907,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u121 Z2106 121),(R Z5461 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),(R Z6566 u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z511 74),Z4070,(R (R Z7572 u21 21) u85 85),(R u74 Z511 74)⟩,⟨(R Z1499 u85 85),Z5034,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2350 u38 38),Z5636,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2976 121),Z6746,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,(R Z4297 u56 56),Z7673,Z717⟩,⟨(R u80 Z1646 80),Z5166,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5863 u56 56),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3207 u128 128),Z6879,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z995,(R Z4568 u36 36),Z7809,Z995⟩,⟨(R u101 Z1890 101),Z5340,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2675,Z6130,Z2675,Z2675⟩,⟨Z3443,(R Z7008 u128 128),Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36505 ok36505)
