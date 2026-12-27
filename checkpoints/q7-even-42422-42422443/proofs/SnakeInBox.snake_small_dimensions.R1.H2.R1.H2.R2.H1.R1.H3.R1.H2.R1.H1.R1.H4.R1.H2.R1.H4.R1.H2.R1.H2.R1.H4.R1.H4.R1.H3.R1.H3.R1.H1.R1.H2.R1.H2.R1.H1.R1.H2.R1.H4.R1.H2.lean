import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s23815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060728886) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 125351037239350) (lf 3154485291) (lf 3154485291)) (node (lf 64327135043605) (lf 1022431475360464928) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 6789149504627947126816) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1138699) (lf 8926511190) (lf 1138699) (lf 1138699)) (node (lf 1098981675520901284) (lf 9150666026733141884986) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1892579) (lf 5903624713299868942348) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 103365904662576) (lf 3178785) (lf 3178785))) (node (node (lf 10256632912558071889926) (lf 1035930175722176556) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295642878112) (lf 138546787303508) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9150666052579048063144) (lf 87970459942926) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)) (node (node (lf 1564833) (lf 95665967972398) (lf 1564833) (lf 1564833)) (node (lf 1663115) (lf 1117024657439916144) (lf 1663115) (lf 1663115)) (node (lf 132507057856721) (lf 6936696430122569564182) (lf 132507057856721) (lf 132507057856721)) (lf 102258474057735))) (node (node (node (lf 1335435) (lf 102263642112058) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 1135039055815114806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526426882133) (lf 1022438072832983078) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020088513050675347516) (lf 7674728328156437577760) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112709673787531) (lf 1135032458745249797) (lf 112709673787531) (lf 112709673787531)) (node (lf 1405154423445192728) (lf 1135019264605585484) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 57731273252903) (lf 6936696424625011425292) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 104465953177656) (lf 3178801) (lf 3178801))) (node (node (lf 10268893333) (lf 138546787287084) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 126452293746772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 8117423154432903200782) (lf 1941675) (lf 1941675)) (lf 3457383)) (node (node (lf 1319057) (lf 95665968119854) (lf 1319057) (lf 1319057)) (node (lf 130306155323533) (lf 1044959917515800588) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 7010609507207108591638) (lf 974899) (lf 974899)) (lf 8926511148))) (node (node (node (lf 188423) (lf 131948912164871) (lf 188423) (lf 188423)) (node (lf 8781505959783715618958) (lf 1035930175722340410) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810587) (lf 1022435875286089788) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 7231970443788607258660) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 131950321844336) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844221082) (lf 1117004866230616140) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076843046387410583718) (lf 103363488743436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 114361826410556) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 125352782102572) (lf 12550627475) (lf 12550627475)) (node (lf 1035937878814244998) (lf 1135039055815114838) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 8117261028144852451348) (lf 8389501005) (lf 8389501005)) (lf 3506547)) (node (node (lf 56628540203047) (lf 1080966172666970166) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412365) (lf 1022418280415428628) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131109) (lf 8117288053041151606810) (lf 8121131109) (lf 8121131109)) (lf 1080959577006932014))) (node (node (node (lf 1106053) (lf 126452763508820) (lf 1106053) (lf 1106053)) (node (lf 3959873587) (lf 1116994970223034426) (lf 3959873587) (lf 3959873587)) (node (lf 16913244364) (lf 1022435876628267088) (lf 16913244364) (lf 16913244364)) (node (lf 3244303) (lf 7674692302657953431590) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 95665967710252) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705583) (lf 1035953265466703950) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404901) (lf 6936651389728249266190) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457359) (lf 127556503011396) (lf 3457359) (lf 3457359))) (node (node (lf 6241394701) (lf 837765193437495342) (lf 6241394701) (lf 6241394701)) (node (lf 14027399367) (lf 136347898544224) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 103364025614356) (lf 8523735119) (lf 8523735119)) (lf 3539325)) (node (node (lf 3825541157) (lf 138546787237942) (lf 3825541157) (lf 3825541157)) (node (lf 131955422724240) (lf 1022405086678351898) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523800679) (lf 101165404979226) (lf 8523800679) (lf 8523800679)) (lf 9060483126)))) (node (node (node (node (lf 548875) (lf 102263507566650) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 138546787385398) (lf 11745452195) (lf 11745452195)) (node (lf 102762974708232082422267924) (lf 15235022880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 136904835801273) (lf 7969741125347505913888) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9597722763) (lf 131948912312325) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520786580) (lf 1116994970625966138) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 64328477483077) (lf 8117234002149041668108) (lf 64328477483077) (lf 64328477483077)) (node (lf 3309861) (lf 107763951239216) (lf 3309861) (lf 3309861))) (node (node (lf 83573018345606) (lf 102263037575212) (lf 83573018345606) (lf 83573018345606)) (node (lf 104465954111648) (lf 131948912312404) (lf 104465954111648) (lf 104465954111648)) (node (lf 909421) (lf 91268994875406) (lf 909421) (lf 909421)) (lf 3440993)) (node (node (lf 1269903) (lf 1080959575597416494) (lf 1269903) (lf 1269903)) (node (lf 100344827939109294114947140) (lf 1022398488668962828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1085498367919587536) (lf 7969714098252183502870) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 8926167084))) (node (node (node (lf 1597603) (lf 1080976069681348684) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 138546921832502) (lf 34637904994319) (lf 34637904994319)) (node (lf 103971162662587912732344344) (lf 1022431476434206768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088509751603462204) (lf 7969885240535582031904) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 112159850864772) (lf 125352782102535) (lf 112159850864772) (lf 112159850864772)) (node (lf 1515673) (lf 112158642454604) (lf 1515673) (lf 1515673)) (node (lf 135805726957799) (lf 87970325725196) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309873) (lf 7231979464182001549372) (lf 3309873) (lf 3309873))) (node (node (lf 10805780629) (lf 131948912230444) (lf 10805780629) (lf 10805780629)) (node (lf 125907840344261) (lf 1135043453861691476) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 107761669537806) (lf 1859787) (lf 1859787)) (lf 3342697)) (node (node (lf 11476967587) (lf 1026916381008625710) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132676) (lf 1022405085873045518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 103364159832086) (lf 2007267) (lf 2007267)) (lf 837765197128482862))) (node (node (node (lf 1237127) (lf 138547391594574) (lf 1237127) (lf 1237127)) (node (lf 26941189365777) (lf 102263037739066) (lf 26941189365777) (lf 26941189365777)) (node (lf 1810525) (lf 12617277500) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 118758262374436) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 136348368355448) (lf 5436219409) (lf 5436219409)) (node (lf 1548349) (lf 136347495596110) (lf 1548349) (lf 1548349)) (node (lf 66527500755045) (lf 114358605185036) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 127555966140476) (lf 3227973) (lf 3227973))) (node (node (lf 4093911067) (lf 1135039055815114796) (lf 4093911067) (lf 4093911067)) (node (lf 1646665) (lf 138546921832534) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 7010483405318030360596) (lf 16980517101) (lf 16980517101)) (lf 3408249)) (node (node (lf 127005338427555) (lf 112155823800374) (lf 127005338427555) (lf 127005338427555)) (node (lf 62128917192781) (lf 1022431474555158548) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564565) (lf 6789149501329412243482) (lf 7852564565) (lf 7852564565)) (lf 1135002772669693998))) (node (node (node (lf 1646727) (lf 136348502523988) (lf 1646727) (lf 1646727)) (node (lf 1466515) (lf 1080966172667281466) (lf 1466515) (lf 1466515)) (node (lf 53332287299617) (lf 1044959922616074328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178773) (lf 7674701309857208188966) (lf 3178773) (lf 3178773))) (node (node (lf 10403094675) (lf 5637586988) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 1117019159478976590) (lf 1564847) (lf 1564847)) (node (lf 132506789404873) (lf 6493947546356924235790) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342673) (lf 118761215164496) (lf 3342673) (lf 3342673))) (node (node (lf 6241624085) (lf 8412553062806469427246) (lf 6241624085) (lf 6241624085)) (node (lf 14564270277) (lf 1035953267077333092) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 108861583835156) (lf 16175194287) (lf 16175194287)) (lf 3441023)) (node (node (lf 7046897705) (lf 125351037141046) (lf 7046897705) (lf 7046897705)) (node (lf 5704933395) (lf 1022431474957811738) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 7969849208440028119066) (lf 7986798647) (lf 7986798647)) (lf 126452763508790)))) (node (node (node (node (lf 1204357) (lf 1080966174076698682) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 1117018059967332406) (lf 12550758539) (lf 12550758539)) (node (lf 48934106488855) (lf 1022425978070679588) (lf 48934106488855) (lf 48934106488855)) (node (lf 9187586568371679461560) (lf 7969786161343779700768) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476787339) (lf 138547525812320) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1135019264605536332) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678076771388835266596) (lf 82472767504396) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 118759067680816) (lf 3309863) (lf 3309863))) (node (node (lf 3825410071) (lf 125351037091884) (lf 3825410071) (lf 3825410071)) (node (lf 5570601027) (lf 1035953265466703956) (lf 5570601027) (lf 5570601027)) (node (lf 909387) (lf 96766553096206) (lf 909387) (lf 909387)) (lf 3375461)) (node (node (lf 1564823) (lf 1080959575597432878) (lf 1564823) (lf 1564823)) (node (lf 121510062301387) (lf 1022407284762116108) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085498367650955440) (lf 7674593214670058078230) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 126452897726508))) (node (node (node (lf 172037) (lf 112159246762060) (lf 172037) (lf 172037)) (node (lf 97318524510375) (lf 8486421110491804434490) (lf 97318524510375) (lf 97318524510375)) (node (lf 16644776136) (lf 1022421581366280248) (lf 16644776136) (lf 16644776136)) (node (lf 139104060407996) (lf 114359947362336) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 9961593105863866925062) (lf 1135033558995271782) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1531963) (lf 112158642536524) (lf 1531963) (lf 1531963)) (node (lf 128108608413863) (lf 6936723446222775697420) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227961) (lf 8560145037491505184828) (lf 3227961) (lf 3227961))) (node (node (lf 14563942553) (lf 125351037239340) (lf 14563942553) (lf 14563942553)) (node (lf 1026932878448541828) (lf 131948912312406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 118756785979406) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 1351717) (lf 9298239972726016966702) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 1022418280012775438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7969885235038023893014) (lf 2023635) (lf 2023635)) (lf 918829990555516974))) (node (node (node (lf 204807) (lf 5772050439) (lf 204807) (lf 204807)) (node (lf 11216124826914795094032) (lf 1035930175722389562) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057741) (lf 1044959920871243838) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 6936768496512700645414) (lf 3211529) (lf 3211529))) (node (node (lf 14026940559) (lf 138547525828732) (lf 14026940559) (lf 14026940559)) (node (lf 8389107757) (lf 126450683002958) (lf 8389107757) (lf 8389107757)) (node (lf 66527500738633) (lf 6124985643284297842702) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162439) (lf 8117504245614475083838) (lf 3162439) (lf 3162439))) (node (node (lf 6241345557) (lf 138546921832492) (lf 6241345557) (lf 6241345557)) (node (lf 7047028807) (lf 125352782102624) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 6789149498030877360148) (lf 16980484301) (lf 16980484301)) (lf 3187075)) (node (node (lf 1035923583082487942) (lf 1080976068271767606) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101553901283135817486237712) (lf 15234924564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549861) (lf 91269800181786) (lf 16980549861) (lf 16980549861)) (lf 102263641554998))) (node (node (node (lf 1646725) (lf 6443155463) (lf 1646725) (lf 1646725)) (node (lf 12685041813) (lf 8486529196882861523002) (lf 12685041813) (lf 12685041813)) (node (lf 1585320401323032608) (lf 15235514460) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3162391) (lf 114360350015526) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 131948911968300) (lf 14161207443) (lf 14161207443)) (node (lf 12819341473) (lf 1135039055815114830) (lf 12819341473) (lf 12819341473)) (node (lf 136905372803301) (lf 7969687072256372719630) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473749) (lf 127558113624156) (lf 3473749) (lf 3473749))) (node (node (lf 10478164998020239884300) (lf 837765196658720814) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 15638143177) (lf 1117018060370149476) (lf 15638143177) (lf 15638143177)) (node (lf 62129454063665) (lf 127553281785876) (lf 62129454063665) (lf 62129454063665)) (lf 8925921287)) (node (node (lf 15637749927) (lf 8456405046) (lf 15637749927) (lf 15637749927)) (node (lf 48933972369477) (lf 1022407286104293408) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 118757591285786) (lf 2039929) (lf 2039929)) (lf 136348368306230)))) (node (node (node (node (lf 1204359) (lf 1135009369605242938) (lf 1204359) (lf 1204359)) (node (lf 33538393350157) (lf 1117019159478976566) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511405016791359471638) (lf 1022418281623388198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 101165807632416) (lf 1040507) (lf 1040507))) (node (node (lf 7453250302387237781643) (lf 1035953267681312868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730988573316399126) (lf 1026932871938080844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003074085041039229092) (lf 7969687071156861091852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 7674692312553558081592) (lf 3506477) (lf 3506477))) (node (node (lf 5972893717) (lf 6443139116) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 125352782102612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 7674692289463813898254) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506533)) (node (node (lf 6509830169) (lf 1035923578652721198) (lf 6509830169) (lf 6509830169)) (node (lf 121510062301381) (lf 1022425976460066828) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 6936804516513626652694) (lf 958547) (lf 958547)) (lf 138546786959365))) (node (node (node (lf 1220741) (lf 125351037091847) (lf 1220741) (lf 1220741)) (node (lf 7010555477762724118670) (lf 918836587021303866) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136354006106264) (lf 1022424880169648188) (lf 136354006106264) (lf 136354006106264)) (node (lf 1720444884832141374) (lf 6789149506826970382372) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214731791) (lf 1135039055815114757) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550665770) (lf 9150666036628746534988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135805189808295) (lf 96766418878476) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 107764756545596) (lf 3359035) (lf 3359035))) (node (node (lf 1270046982567772170) (lf 8456503340) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 98530627489893313900199942) (lf 125352782102614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 6789077440436839301140) (lf 7584194605) (lf 7584194605)) (lf 3482023)) (node (node (lf 15369281699) (lf 1135002772065714222) (lf 15369281699) (lf 15369281699)) (node (lf 61028331806735) (lf 1044959917650018318) (lf 61028331806735) (lf 61028331806735)) (node (lf 1728691) (lf 118757322850326) (lf 1728691) (lf 1728691)) (lf 95666572099630))) (node (node (node (lf 204817) (lf 9060483156) (lf 204817) (lf 204817)) (node (lf 16174686377) (lf 102263037788218) (lf 16174686377) (lf 16174686377)) (node (lf 6241820749) (lf 1022435875957178438) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 7674674288259443916838) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 95663954444332) (lf 11879587985) (lf 11879587985)) (node (lf 2072765) (lf 8456421454) (lf 2072765) (lf 2072765)) (node (lf 108807456308923179341512744) (lf 8117234003248553295886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375437) (lf 127556100358206) (lf 3375437) (lf 3375437))) (node (node (lf 2214764557) (lf 1026916379263418414) (lf 2214764557) (lf 2214764557)) (node (lf 5973352521) (lf 1117024657037197408) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 8117360107336654782484) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 3288670247) (lf 5772001334) (lf 3288670247) (lf 3288670247)) (node (lf 132505178579089) (lf 1022420479572934678) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 8117360110635189665818) (lf 8523817079) (lf 8523817079)) (lf 8926117942))) (node (node (node (lf 1384601) (lf 126452897726550) (lf 1384601) (lf 1384601)) (node (lf 16443187365) (lf 1026922978078392378) (lf 16443187365) (lf 16443187365)) (node (lf 843875) (lf 6789041407241773760524) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 101166881374256) (lf 3293463) (lf 3293463))) (node (node (lf 10182981044251920580612) (lf 102260219002924) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12685090993) (lf 138546921832526) (lf 12685090993) (lf 12685090993)) (node (lf 136904835899561) (lf 6789122473134578204686) (lf 136904835899561) (lf 136904835899561)) (lf 3473751)) (node (node (lf 1319067) (lf 95663954706478) (lf 1319067) (lf 1319067)) (node (lf 5167996939) (lf 9298276032309361573990) (lf 5167996939) (lf 5167996939)) (node (lf 13577312604388730732592) (lf 7969687076654419230742) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3624239109)) (node (node (lf 12416589993) (lf 131948912230454) (lf 12416589993) (lf 12416589993)) (node (lf 51133264076821) (lf 1022420480244023328) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543863466033208) (lf 6493992592248802672672) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 138547525812278))))) (node (node (node (node (node (lf 286727) (lf 918836587491065914) (lf 286727) (lf 286727)) (node (lf 3959791659) (lf 126450683084854) (lf 3959791659) (lf 3959791659)) (node (lf 102762974726248130400632900) (lf 1022435873407041568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641238745) (lf 6936723457217891975200) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1006739467) (lf 9060728918) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675520901268) (lf 9298239979323086733370) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1859779) (lf 6936642381429482881036) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 104465416306736) (lf 3244321) (lf 3244321))) (node (node (lf 10256777027746147745798) (lf 1080966172666970156) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104466222612656) (lf 8456421460) (lf 104466222612656) (lf 104466222612656)) (node (lf 8855486620552901755048) (lf 6125057700878335901710) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163)) (node (node (lf 12819062935) (lf 95663283666990) (lf 12819062935) (lf 12819062935)) (node (lf 1679437) (lf 1135039055949430896) (lf 1679437) (lf 1679437)) (node (lf 132507057856689) (lf 7010483406417541988374) (lf 132507057856689) (lf 132507057856689)) (lf 102263641554988))) (node (node (node (lf 1597579) (lf 112159246368844) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 131949851967542) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 1044959919260631078) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675216444) (lf 7969876233336327274528) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 79174300680324) (lf 1135032459349426276) (lf 79174300680324) (lf 79174300680324)) (node (lf 11511308765289750265880) (lf 112158642438220) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214782563847118798918) (lf 7010483400919983849484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 114361557975096) (lf 3211569) (lf 3211569))) (node (node (lf 10805780631) (lf 8456405036) (lf 10805780631) (lf 10805780631)) (node (lf 97926090784102505085681668) (lf 1117024657037197396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958115) (lf 104463134605326) (lf 1958115) (lf 1958115)) (lf 3178857)) (node (node (lf 1335331) (lf 8486529190285791756334) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 15234859020) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 7674692293861860409366) (lf 811059) (lf 811059)) (lf 95666437537838))) (node (node (node (lf 319495) (lf 131950455947342) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 1080966172667134010) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728667) (lf 990895278759051324) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 103365099356196) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 131950456062064) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844155546) (lf 1135019264740130892) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9076870067985174806694) (lf 8117423153333391573004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 8117540273311982485564) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 1080990361923141676) (lf 12550627467) (lf 12550627467)) (node (lf 1035937878814244998) (lf 131949851967574) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 84672327663636) (lf 8389500973) (lf 8389500973)) (lf 3539315)) (node (node (lf 88858040197222780681601030) (lf 1116994970222805046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843434573) (lf 1022420479438716948) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131093) (lf 87971265249306) (lf 8121131093) (lf 8121131093)) (lf 1116988374025961518))) (node (node (node (lf 1187975) (lf 131950321729620) (lf 1187975) (lf 1187975)) (node (lf 3691405347) (lf 1135009369000951866) (lf 3691405347) (lf 3691405347)) (node (lf 53332555800657) (lf 1044959922079203408) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260687) (lf 7969840207837843128358) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 102258474139692) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672815) (lf 1117018059967332430) (lf 69823216672815) (lf 69823216672815)) (node (lf 136904835916005) (lf 7305586271203111387150) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178833) (lf 114362497499206) (lf 3178833) (lf 3178833))) (node (node (lf 6241624097) (lf 837765193840148526) (lf 6241624097) (lf 6241624097)) (node (lf 14564270279) (lf 138546921832544) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 7969849205141493235732) (lf 8523735087) (lf 8523735087)) (lf 3359103)) (node (node (lf 7046766629) (lf 8456355894) (lf 7046766629) (lf 7046766629)) (node (lf 1080978823225868432) (lf 1022418280818081818) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800663) (lf 7969840201240773361690) (lf 8523800663) (lf 8523800663)) (lf 125351036895237)))) (node (node (node (node (lf 286739) (lf 102260353220615) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 8456503350) (lf 12550791339) (lf 12550791339)) (node (lf 102762974726246480931749908) (lf 1022408385884373028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521933528) (lf 91270202834976) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403029131) (lf 131948912312327) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796967) (lf 1135009369135480890) (lf 31339772796967) (lf 31339772796967)) (node (lf 57731139018789) (lf 81373255860236) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 8560181059691454447664) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 112155823800364) (lf 1253401) (lf 1253401)) (node (lf 103366442483872) (lf 136347495694420) (lf 103366442483872) (lf 103366442483872)) (node (lf 893027) (lf 6936768483318561112078) (lf 893027) (lf 893027)) (lf 3473761)) (node (node (lf 1564827) (lf 1116988373153251374) (lf 1564827) (lf 1564827)) (node (lf 100344827939109294114947084) (lf 1022399588180606988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1085498367919587504) (lf 87970996813846) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 8926265388))) (node (node (node (lf 7158066364012550996100) (lf 1117004866700378188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 918836583800078394) (lf 34637770711055) (lf 34637770711055)) (node (lf 103972048106303450790821912) (lf 1044959919931719728) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 139104597410012) (lf 108862389141536) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1171471) (lf 125353386295396) (lf 1171471) (lf 1171471)) (node (lf 2039993) (lf 1026932871938179148) (lf 2039993) (lf 2039993)) (node (lf 131407277777095) (lf 7231862344203410636812) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408183) (lf 7305766440476973973564) (lf 3408183) (lf 3408183))) (node (node (lf 12416393365) (lf 136347495612460) (lf 12416393365) (lf 12416393365)) (node (lf 918844288368394372) (lf 136347898544212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859755) (lf 8560181040999756775438) (lf 1859755) (lf 1859755)) (lf 3391851)) (node (node (lf 12013838499) (lf 8855473078959908634670) (lf 12013838499) (lf 12013838499)) (node (lf 8117504253868195217548) (lf 1022407284896333838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 7674701301061115166742) (lf 2007251) (lf 2007251)) (lf 837765192095219719))) (node (node (node (lf 1368199) (lf 138547525812302) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 102260353433658) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332555767885) (lf 15235252284) (lf 53332555767885) (lf 53332555767885)) (node (lf 3514795) (lf 120957285662756) (lf 3514795) (lf 3514795))) (node (node (lf 9731956877) (lf 136348502573176) (lf 9731956877) (lf 9731956877)) (node (lf 4094124077) (lf 138546787287118) (lf 4094124077) (lf 4094124077)) (node (lf 57731273498665) (lf 118756651761676) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 8117450202418946539582) (lf 3260741) (lf 3260741))) (node (node (lf 6241394715) (lf 131949851967532) (lf 6241394715) (lf 6241394715)) (node (lf 4899528773) (lf 1035953265466703968) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 8117288049742616723476) (lf 16175177933) (lf 16175177933)) (lf 3424633)) (node (node (lf 783718705347707014) (lf 112155958018102) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62128917192777) (lf 1022435872601735188) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980582645) (lf 7010510430214329516058) (lf 16980582645) (lf 16980582645)) (lf 95666438127662))) (node (node (node (lf 1187973) (lf 138547391594580) (lf 1187973) (lf 1187973)) (node (lf 12550824099) (lf 1116994970223116346) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401323098192) (lf 14496325720) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195157) (lf 7969849215037097885734) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 5771804716) (lf 12013707411) (lf 12013707411)) (node (lf 12819325103) (lf 1135033558256894030) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 6789095451536813932558) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277139) (lf 120960238452816) (lf 3277139) (lf 3277139))) (node (node (lf 6241624077) (lf 8855274920576303972398) (lf 6241624077) (lf 6241624077)) (node (lf 15638012101) (lf 9298240002412830916708) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 114359142055956) (lf 16040911023) (lf 16040911023)) (lf 3473791)) (node (node (lf 11342766245) (lf 131948912214070) (lf 11342766245) (lf 11342766245)) (node (lf 12470386349580669698066) (lf 1022435873004388378) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 7986667575) (lf 104463939911706) (lf 7986667575) (lf 7986667575)) (lf 126452897726518)))) (node (node (node (node (lf 1335429) (lf 1080966174210916410) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 1135032458745249846) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 65426780905495) (lf 1044959919126413348) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531562716496056) (lf 96767761055776) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 13624270987) (lf 8926511200) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680279) (lf 112158642389068) (lf 34638307680279) (lf 34638307680279)) (node (lf 130307766132901) (lf 6789095450437302304780) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 120958090969136) (lf 3391789) (lf 3391789))) (node (node (lf 5972893719) (lf 131948912164908) (lf 5972893719) (lf 5972893719)) (node (lf 13356277955) (lf 1080989262411497556) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 7305739393590442262542) (lf 909355) (lf 909355)) (lf 3391845)) (node (node (lf 1564815) (lf 1116988373153267758) (lf 1564815) (lf 1564815)) (node (lf 114912724082829) (lf 1022408384273760268) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085497268139327664) (lf 8117315072439892623382) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 131950321729580))) (node (node (node (lf 303109) (lf 8926167118) (lf 303109) (lf 303109)) (node (lf 97318524510351) (lf 8855355991966666555450) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564262040) (lf 1022435875017654328) (lf 14564262040) (lf 14564262040)) (node (lf 1139544861982818492) (lf 118757993938976) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 783705509597364358) (lf 126452293746693) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638710399003) (lf 1026932873683042380) (lf 34638710399003) (lf 34638710399003)) (node (lf 135805726941383) (lf 7010510422517748121612) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277113) (lf 104466221613116) (lf 3277113) (lf 3277113))) (node (node (lf 14564139161) (lf 131948912312364) (lf 14564139161) (lf 14564139161)) (node (lf 1026932878649892996) (lf 138546787385430) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584194661) (lf 120955809267726) (lf 7584194661) (lf 7584194661)) (lf 3408241)) (node (node (lf 55528357404707) (lf 1080959576537169966) (lf 55528357404707) (lf 55528357404707)) (node (lf 8707854109071898083468) (lf 1022420479036063758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 108861718052886) (lf 2023603) (lf 2023603)) (lf 95666437783598))) (node (node (node (lf 335879) (lf 9060401236) (lf 335879) (lf 335879)) (node (lf 11216124826914660876304) (lf 1080966172667183162) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510321741) (lf 15235268670) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 8560081975002093977638) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 95661135872044) (lf 10805715085) (lf 10805715085)) (node (lf 1548475) (lf 131948912230478) (lf 1548475) (lf 1548475)) (node (lf 66527500738601) (lf 6493920524759159963662) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260743) (lf 114361960628286) (lf 3260743) (lf 3260743))) (node (node (lf 4093861901) (lf 95662746550318) (lf 4093861901) (lf 4093861901)) (node (lf 5436416069) (lf 1080990361923141728) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 7010510426915794632724) (lf 7584211047) (lf 7584211047)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 1135019264605519926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298454544) (lf 1022401787874983958) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2072821) (lf 7010555466210603302938) (lf 2072821) (lf 2072821)) (lf 112155286749189))) (node (node (node (lf 1253521) (lf 9060483158) (lf 1253521) (lf 1253521)) (node (lf 12685090981) (lf 8855464078357723643962) (lf 12685090981) (lf 12685090981)) (node (lf 1585320401054597152) (lf 15571116136) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 120957419880486) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 136347495350316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308721) (lf 131949851967566) (lf 12819308721) (lf 12819308721)) (node (lf 132506789388489) (lf 8117261024846317568014) (lf 132506789388489) (lf 132506789388489)) (lf 3490133)) (node (node (lf 10805797015) (lf 918829987132964910) (lf 10805797015) (lf 10805797015)) (node (lf 1663051) (lf 1135032458879664228) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 6125012669280108625942) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 138547525812229)) (node (node (lf 11879653541) (lf 6443155510) (lf 11879653541) (lf 11879653541)) (node (lf 46734814781461) (lf 1022408385615937568) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 120956614574106) (lf 66527500640313) (lf 66527500640313)) (lf 136348502523958)))) (node (node (node (node (lf 1335431) (lf 1135009369739460666) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 1135033558256894006) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104419007622332438) (lf 1022420480646676518) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007675) (lf 8117414157129253093408) (lf 1007675) (lf 1007675))) (node (node (lf 1155085) (lf 1080989263820882020) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 1035940071327039564) (lf 1515577) (lf 1515577)) (node (lf 9003056068993060733092) (lf 8117261023746805940236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 7969840217733447778360) (lf 3522861) (lf 3522861))) (node (node (lf 3825475609) (lf 125351037141036) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 1080990361923141716) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 7969840194643703595022) (lf 1958125) (lf 1958125)) (lf 3359079)) (node (node (lf 6509830161) (lf 1080959575597514798) (lf 6509830161) (lf 6509830161)) (node (lf 114912724033677) (lf 1022431474018287628) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 7674674279463350894614) (lf 958515) (lf 958515)) (lf 138547391594540))) (node (node (node (lf 1351813) (lf 126450682937349) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 102260219166778) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136354006106264) (lf 1022425979681292348) (lf 136354006106264) (lf 136354006106264)) (node (lf 1720444884832075838) (lf 7305658340891777351716) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3288473615) (lf 1135039056419192944) (lf 3288473615) (lf 3288473615)) (node (lf 94905178115550791936065562) (lf 9298239989218691383372) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076870068535266394310) (lf 101164465455116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 8117459208518689669180) (lf 3391803) (lf 3391803))) (node (node (lf 1269907) (lf 1080989262411497516) (lf 1269907) (lf 1269907)) (node (lf 98531217785703672605851654) (lf 1080990361923141718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 82473304375316) (lf 8389501029) (lf 8389501029)) (lf 3359091)) (node (node (lf 1026913085091496068) (lf 918836583665713206) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 43435743043599) (lf 15234875406) (lf 43435743043599) (lf 43435743043599)) (node (lf 1108019663920054450) (lf 120956346138646) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026916381478387758))) (node (node (node (lf 335889) (lf 125353251864660) (lf 335889) (lf 335889)) (node (lf 16174686353) (lf 102261024538682) (lf 16174686353) (lf 16174686353)) (node (lf 8389369941) (lf 1022438074980466758) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149))) (node (node (lf 14027071633) (lf 1026916379263352876) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 131948912312398) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 81373390077966) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391821) (lf 108864805060676) (lf 3391821) (lf 3391821))) (node (node (lf 4093911061) (lf 1116988373153005614) (lf 4093911061) (lf 4093911061)) (node (lf 7047094345) (lf 1135039055815114848) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 96766955749396) (lf 8523735143) (lf 8523735143)) (lf 3441021)) (node (node (lf 3825541159) (lf 6443089974) (lf 3825541159) (lf 3825541159)) (node (lf 131955422757064) (lf 1022438071759241238) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121147495) (lf 96767358402586) (lf 8121147495) (lf 8121147495)) (lf 9060335670))) (node (node (node (lf 1646745) (lf 136347495612423) (lf 1646745) (lf 1646745)) (node (lf 16443187349) (lf 8855473085556978401338) (lf 16443187349) (lf 16443187349)) (node (lf 811075) (lf 7674485122781442850828) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 7231970450385677025328) (lf 3326231) (lf 3326231))) (node (node (lf 83572884127876) (lf 102260353220652) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685090977) (lf 6443155540) (lf 12685090977) (lf 12685090977)) (node (lf 136905372803273) (lf 6936696425724523053070) (lf 136905372803273) (lf 136905372803273)) (lf 3490135)) (node (node (lf 1319063) (lf 1035923578652573742) (lf 1319063) (lf 1319063)) (node (lf 13758980291) (lf 1117019159881777254) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074449) (lf 84672461881366) (lf 132507192074449) (lf 132507192074449)) (lf 8925921324)) (node (node (lf 15637815465) (lf 136347495612470) (lf 15637815465) (lf 15637815465)) (node (lf 64327403610181) (lf 1022421579755667488) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872496542763149099064) (lf 7231862355198526914592) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 8456159237))))) (node (node (node (node (node (lf 155659) (lf 102263641718842) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 131948912312374) (lf 3959808043) (lf 3959808043)) (node (lf 102762089264516544363790356) (lf 1022438072430329888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641238713) (lf 7010510433512864399392) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812045835) (lf 126450683084805) (lf 1812045835) (lf 1812045835)) (node (lf 1098979476094877844) (lf 1080966173606936634) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 7305793455477668479024) (lf 3195173) (lf 3195173))) (node (node (lf 84023517546404981246148614) (lf 1116994970222805036) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466222612640) (lf 125351037239380) (lf 104466222612640) (lf 104466222612640)) (node (lf 9150634525732254580904) (lf 90169483231246) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375457)) (node (node (lf 1269911) (lf 95663954755630) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 1135043453995942008) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057660081) (lf 7305631311597431685142) (lf 132507057660081) (lf 132507057660081)) (lf 112159112134700))) (node (node (node (lf 1335443) (lf 112159112200268) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 1135043453861691446) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769429) (lf 15235072038) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050138345532) (lf 107762877497376) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 918813498284261508) (lf 1135032458745249799) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1405189058262794264) (lf 1080976068271849548) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 108203214782563847118798886) (lf 7674566187574735667212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 118759604551736) (lf 3244337) (lf 3244337))) (node (node (lf 12416393367) (lf 6443155500) (lf 12416393367) (lf 12416393367)) (node (lf 97926681079912863791333380) (lf 1135039055815114836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 7305793436785970806798) (lf 1958091) (lf 1958091)) (lf 3228009)) (node (node (lf 2617548835) (lf 8855464071760653877294) (lf 2617548835) (lf 2617548835)) (node (lf 130305886822541) (lf 1022398488803180558) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 7969840199041750106134) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95666571755566))) (node (node (node (lf 581639) (lf 136348368306254) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1116994970222968890) (lf 1450033) (lf 1450033)) (node (lf 1663131) (lf 990895280369664060) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 7674728330355460833316) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 1135043454465704056) (lf 3288604689) (lf 3288604689)) (node (lf 846779546229620890) (lf 5772050510) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1908841) (lf 104463000387596) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 118759872987196) (lf 3547567) (lf 3547567))) (node (node (lf 2214813717) (lf 126452293746732) (lf 2214813717) (lf 2214813717)) (node (lf 126457260597382) (lf 1135043453861691478) (lf 126457260597382) (lf 126457260597382)) (node (lf 7315497005) (lf 6789122476433113088020) (lf 7315497005) (lf 7315497005)) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 1135009369000722486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 855765299705135124) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 90170288537626) (lf 8389566565) (lf 8389566565)) (lf 1116988374160179246))) (node (node (node (lf 1253511) (lf 136348368306260) (lf 1253511) (lf 1253511)) (node (lf 1532083) (lf 1026922976333529146) (lf 1532083) (lf 1532083)) (node (lf 53332555800609) (lf 15235416144) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293455) (lf 103365233573926) (lf 3293455) (lf 3293455))) (node (node (lf 5570256915) (lf 112155286749228) (lf 5570256915) (lf 5570256915)) (node (lf 12819325103) (lf 125352782102606) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659657) (lf 82472901722126) (lf 128108608659657) (lf 128108608659657)) (node (lf 3244369) (lf 118760544075846) (lf 3244369) (lf 3244369))) (node (node (lf 4093812749) (lf 837765193974366254) (lf 4093812749) (lf 4093812749)) (node (lf 15638012103) (lf 9150621013826612281444) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 104463537258516) (lf 7449731119) (lf 7449731119)) (lf 3383707)) (node (node (lf 3825606697) (lf 5772050486) (lf 3825606697) (lf 3825606697)) (node (lf 1728595) (lf 1022420479841370138) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8117414153830718210074) (lf 8523800631) (lf 8523800631)) (lf 125353251864630)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026922978548154426) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1035953265466703926) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400518164) (lf 1022420480512458788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121531563521933496) (lf 6936768493214165762080) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476770955) (lf 136347495694343) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 112155958034508) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076773038304280644) (lf 6124994649384040972300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 108863462883376) (lf 3227943) (lf 3227943))) (node (node (lf 1677910037) (lf 1080976068271767596) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 138546787385428) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 7674638246268285353998) (lf 892971) (lf 892971)) (lf 3490145)) (node (node (lf 12819030159) (lf 1135002771931168814) (lf 12819030159) (lf 12819030159)) (node (lf 100344827939107644646129676) (lf 1022401787203895308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8892402629997261095088) (lf 6936723451720333836310) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 125353251864620))) (node (node (node (lf 1089541) (lf 1135019264605519879) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 918836584202731578) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103972048137830297584074776) (lf 15235153968) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104597409980) (lf 7969930276531855818784) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 9961448974183116652550) (lf 1080990363332509798) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16711622825) (lf 1080976068271931468) (lf 16711622825) (lf 16711622825)) (node (lf 131407277777063) (lf 90169349013516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 7674701321951836094524) (lf 3424567) (lf 3424567))) (node (node (lf 14563877013) (lf 138546787303468) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 138546921832532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 108861181181966) (lf 1663147) (lf 1663147)) (lf 3457387)) (node (node (lf 11476983971) (lf 1035923580263383086) (lf 11476983971) (lf 11476983971)) (node (lf 8707800064226900869260) (lf 1022408384407977998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 104463671476246) (lf 2007219) (lf 2007219)) (lf 837765197262700590))) (node (node (node (lf 1630343) (lf 8926511182) (lf 1630343) (lf 1630343)) (node (lf 62125695672337) (lf 102261024522298) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057749) (lf 12617474108) (lf 68725987057749) (lf 68725987057749)) (node (lf 3383707) (lf 127554355527716) (lf 3383707) (lf 3383707))) (node (node (lf 10805715087) (lf 138546921832453) (lf 10805715087) (lf 10805715087)) (node (lf 68723570860077) (lf 8456405070) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642343) (lf 120955675049996) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 8117459209618201296958) (lf 3293509) (lf 3293509))) (node (node (lf 1812111373) (lf 1135043453861691436) (lf 1812111373) (lf 1812111373)) (node (lf 5436416071) (lf 1080989262411497568) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 87970862596116) (lf 16980484325) (lf 16980484325)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 112156629106742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 1022438071625023508) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114405) (lf 7674593216869081333786) (lf 16712114405) (lf 16712114405)) (lf 95666572345390))) (node (node (node (lf 1253509) (lf 138547525812308) (lf 1253509) (lf 1253509)) (node (lf 12550824083) (lf 1135009369001033786) (lf 12550824083) (lf 12550824083)) (node (lf 12986944727638820388896) (lf 15235481688) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227925) (lf 104464745218086) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 6442893356) (lf 14161191059) (lf 14161191059)) (node (lf 12819341497) (lf 126452293746766) (lf 12819341497) (lf 12819341497)) (node (lf 136904835915977) (lf 7010456380421731205134) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 127557308317776) (lf 3375445) (lf 3375445))) (node (node (lf 10478164998020239933460) (lf 9150422825756193669166) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 14564335817) (lf 1080989263351119972) (lf 14564335817) (lf 14564335817)) (node (lf 131957436235950) (lf 118757188632596) (lf 131957436235950) (lf 131957436235950)) (lf 3506559)) (node (node (lf 11879653543) (lf 136347495596086) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 1044959918455324698) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 7969930273233320935450) (lf 16712130791) (lf 16712130791)) (lf 131950321729590)))) (node (node (node (node (lf 1597573) (lf 1116994971095728186) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 125352782102582) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104419557713788998) (lf 15235055652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1121530463204868280) (lf 6936804522011184791584) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476885643) (lf 9060728928) (lf 11476885643) (lf 11476885643)) (node (lf 34638307581975) (lf 112155958083660) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108474179749) (lf 6936669403027247153164) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 127555160834096) (lf 3440941) (lf 3440941))) (node (node (lf 2214797333) (lf 138546787237932) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1117018059967332436) (lf 13624729795) (lf 13624729795)) (node (lf 811083) (lf 101164599672846) (lf 811083) (lf 811083)) (lf 3424613)) (node (node (lf 855771900466610318) (lf 95665968037934) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 112713566560397) (lf 1022418279878557708) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 91269531746326) (lf 974965) (lf 974965)) (lf 131950455947308))) (node (node (node (lf 565253) (lf 5772001287) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 9150503897146556252218) (lf 97318524477583) (lf 97318524477583)) (node (lf 16644776088) (lf 15235219512) (lf 16644776088) (lf 16644776088)) (node (lf 1720444884832141422) (lf 120957017227296) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1187857) (lf 126452293746695) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 8855473095452583051340) (lf 33539064487963) (lf 33539064487963)) (node (lf 135805726941351) (lf 91268860657676) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309881) (lf 8117450201319434911804) (lf 3309881) (lf 3309881))) (node (node (lf 1269787) (lf 136347495694380) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 8456503382) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 127552879132686) (lf 8389533805) (lf 8389533805)) (lf 3441009)) (node (node (lf 10773096719422698307588) (lf 9298276001523035996206) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535523139599) (lf 1022425976594284558) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859795) (lf 8117504223624242528278) (lf 1859795) (lf 1859795)) (lf 95666572001326))) (node (node (node (lf 598023) (lf 8926265428) (lf 598023) (lf 598023)) (node (lf 11879702697) (lf 1116994970223018042) (lf 11879702697) (lf 11879702697)) (node (lf 8389402717) (lf 1022425980218163268) (lf 8389402717) (lf 8389402717)) (node (lf 3260681) (lf 96768163708966) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 837765192095219756) (lf 11879456909) (lf 11879456909)) (node (lf 16980091067) (lf 136347495612494) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 6789068429939049660430) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 118760007204926) (lf 3293511) (lf 3293511))) (node (node (lf 6241345549) (lf 95663149203502) (lf 6241345549) (lf 6241345549)) (node (lf 5973286981) (lf 1135033558256894048) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 91269397528596) (lf 8523751535) (lf 8523751535)) (lf 3375485)) (node (node (lf 1384489) (lf 112158642372662) (lf 1384489) (lf 1384489)) (node (lf 101553901350691461164236816) (lf 1022405086409916438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007269) (lf 7674638252865355120666) (lf 2007269) (lf 2007269)) (lf 112159112134710))) (node (node (node (lf 1384593) (lf 125351037157383) (lf 1384593) (lf 1384593)) (node (lf 12685090965) (lf 9150611983537613340730) (lf 12685090965) (lf 12685090965)) (node (lf 12986944727638820388896) (lf 5903597691702104670220) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227927) (lf 127554489745446) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 138546787041324) (lf 1220629) (lf 1220629)) (node (lf 12819308705) (lf 1135043453861691470) (lf 12819308705) (lf 12819308705)) (node (lf 132506789388457) (lf 84671925010446) (lf 132506789388457) (lf 132506789388457)) (lf 3359063)) (node (node (lf 10805797007) (lf 9298077843139431333934) (lf 10805797007) (lf 10805797007)) (node (lf 5302231115) (lf 9298240003512342544486) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992432) (lf 7010456384819777716246) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666437472300)) (node (node (lf 12416524453) (lf 125351037157430) (lf 12416524453) (lf 12416524453)) (node (lf 51133264076869) (lf 1022413883174158368) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872496543863466164312) (lf 127553684439066) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 138546787041285)))) (node (node (node (node (lf 1597575) (lf 102263037575173) (lf 1597575) (lf 1597575)) (node (lf 90673421184014633310388236) (lf 126452293746742) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1777753) (lf 1022424878693253158) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 103364830920736) (lf 2072701) (lf 2072701))) (node (node (lf 5167751181) (lf 1117018060839911524) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136297) (lf 1080976068271833164) (lf 66524279136297) (lf 66524279136297)) (node (lf 9003074083391570215076) (lf 84671790792716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 103366441533496) (lf 3408175) (lf 3408175))) (node (node (lf 5972959257) (lf 131948912214060) (lf 5972959257) (lf 5972959257)) (node (lf 55530505150531) (lf 1117019159478976596) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941731) (lf 8117414147233648443406) (lf 1941731) (lf 1941731)) (lf 3408231)) (node (node (lf 1297089471455625232) (lf 1116988373153349678) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 130306960662733) (lf 1022435872064864268) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 7969822184643240591382) (lf 974947) (lf 974947)) (lf 138547525812268))) (node (node (node (lf 1613957) (lf 126452897726542) (lf 1613957) (lf 1613957)) (node (lf 8781442908838841073806) (lf 102260353384506) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1810643) (lf 1022431477239513148) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 8560036937906308562980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957263) (lf 1135039055815114759) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124557991190806554) (lf 1080976069211586636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870068535266394278) (lf 7231970430594467725324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 108864268189756) (lf 3440955) (lf 3440955))) (node (node (lf 1269899) (lf 1117018059967332396) (lf 1269899) (lf 1269899)) (node (lf 98531217821732469624815622) (lf 126452293746774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 6936669407425293664276) (lf 7315693645) (lf 7315693645)) (lf 3391859)) (node (node (lf 1368103) (lf 102261024309302) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551622) (lf 1022401787740766228) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007157) (lf 7010483408616565243930) (lf 2007157) (lf 2007157)) (lf 1035923580733145134))) (node (node (node (lf 598033) (lf 125351037140999) (lf 598033) (lf 598033)) (node (lf 1080961229026295952) (lf 1035930175722405946) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8389369933) (lf 1044959921408114758) (lf 8389369933) (lf 8389369933)) (node (lf 3162383) (lf 101166210285606) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 1116988373152940076) (lf 14027202705) (lf 14027202705)) (node (lf 34638576148527) (lf 138546787385422) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807751488355205487591464) (lf 5682272792713718054926) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440973) (lf 114362363281476) (lf 3440973) (lf 3440973))) (node (node (lf 6241394709) (lf 1135002771930923054) (lf 6241394709) (lf 6241394709)) (node (lf 7047159881) (lf 131949851967584) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 101165002326036) (lf 7449927759) (lf 7449927759)) (lf 3473789)) (node (node (lf 7046766631) (lf 131948912164918) (lf 7046766631) (lf 7046766631)) (node (lf 114912656949392) (lf 1044959918186889238) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121147479) (lf 7674674281662374150170) (lf 8121147479) (lf 8121147479)) (lf 8926167094))) (node (node (node (lf 1646761) (lf 136348502523990) (lf 1646761) (lf 1646761)) (node (lf 12684927125) (lf 9298194943326812946490) (lf 12684927125) (lf 12684927125)) (node (lf 811043) (lf 8117206980551277395980) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 7674692308155511570480) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 102261024309292) (lf 1237015) (lf 1237015)) (node (lf 12685025441) (lf 131948912230484) (lf 12685025441) (lf 12685025441)) (node (lf 136905372803241) (lf 7674566188674247294990) (lf 136905372803241) (lf 136905372803241)) (lf 3178841)) (node (node (lf 12819112079) (lf 1116988373153202222) (lf 12819112079) (lf 12819112079)) (node (lf 1679563) (lf 1135033558391292006) (lf 1679563) (lf 1679563)) (node (lf 132507192074417) (lf 6125039690877872898070) (lf 132507192074417) (lf 132507192074417)) (lf 102258474057733)) (node (node (lf 15637881001) (lf 138546787303478) (lf 15637881001) (lf 15637881001)) (node (lf 48933972254741) (lf 1022424878290599968) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456473) (lf 7674584212968361459744) (lf 136905775456473) (lf 136905775456473)) (lf 8926511158))))) (node (node (node (node (node (lf 286731) (lf 102263507550266) (lf 286731) (lf 286731)) (node (lf 3959775267) (lf 136347495694390) (lf 3959775267) (lf 3959775267)) (node (lf 102762974726248130400632852) (lf 1044959918857977888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 7674593220167616217120) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1812062219) (lf 126452897726560) (lf 1812062219) (lf 1812062219)) (node (lf 1098981675118133396) (lf 9298276008120105762874) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8560172052492199690288) (lf 3227941) (lf 3227941))) (node (node (lf 10256777044238889312262) (lf 1135009369000722476) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 104466222547104) (lf 126450683084884) (lf 104466222547104) (lf 104466222547104)) (node (lf 9150666052578913616040) (lf 6936723447322287325198) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408225)) (node (node (lf 12819062927) (lf 1026916379263664174) (lf 12819062927) (lf 12819062927)) (node (lf 44535388872717) (lf 1022395190134030348) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 7674566193072293806102) (lf 132506789224625) (lf 132506789224625)) (lf 112159246352428))) (node (node (node (lf 1597587) (lf 1026932874152804428) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 136347898544182) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526426865737) (lf 1022418282294476848) (lf 66526426865737) (lf 66526426865737)) (node (lf 114852565098911132447113276) (lf 7674737335355692335136) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 112159649513604) (lf 125353252077668) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515689) (lf 1117004865827684428) (lf 1515689) (lf 1515689)) (node (lf 108203214782563297027211302) (lf 8117288045344570212364) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 120958627840056) (lf 3260721) (lf 3260721))) (node (node (lf 14563877015) (lf 125351037157420) (lf 14563877015) (lf 14563877015)) (node (lf 125907840311491) (lf 131949851967572) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958059) (lf 8560172033800502018062) (lf 1958059) (lf 1958059)) (lf 3309929)) (node (node (lf 11208532131) (lf 9298185929530488422446) (lf 11208532131) (lf 11208532131)) (node (lf 130306960629901) (lf 1022399588314824718) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023669) (lf 8117414151631694954518) (lf 2023669) (lf 2023669)) (lf 837765192095219717))) (node (node (node (lf 1171591) (lf 136348502523982) (lf 1171591) (lf 1171591)) (node (lf 26941189365801) (lf 1135009369000886330) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960373571738) (lf 1044959920737026108) (lf 120960373571738) (lf 120960373571738)) (node (lf 3416479) (lf 7969876235535350530084) (lf 3416479) (lf 3416479))) (node (node (lf 5436088337) (lf 1135043454599921784) (lf 5436088337) (lf 5436088337)) (node (lf 855786745484361882) (lf 6443139150) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129454243941) (lf 8560172032700990390284) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 120958896275516) (lf 3195205) (lf 3195205))) (node (node (lf 2214813709) (lf 1117024657037197356) (lf 2214813709) (lf 2214813709)) (node (lf 126457193447558) (lf 136347898544214) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177957) (lf 6936696429023057936404) (lf 16175177957) (lf 16175177957)) (lf 3375481)) (node (node (lf 88859811120685952419553286) (lf 102263037575222) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412305) (lf 1022425976996937748) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 6494001596149522546714) (lf 8389566549) (lf 8389566549)) (lf 1135002772535476270))) (node (node (node (lf 1384583) (lf 136347495596039) (lf 1384583) (lf 1384583)) (node (lf 1466531) (lf 1035930175722487866) (lf 1466531) (lf 1466531)) (node (lf 53332555735073) (lf 1022438076188426328) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326223) (lf 7305766428382346068006) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 5234933804) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 1080990361923141710) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 6125012664882062114830) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260753) (lf 127556637229126) (lf 3260753) (lf 3260753))) (node (node (lf 6241296397) (lf 837765194645454894) (lf 6241296397) (lf 6241296397)) (node (lf 14027399365) (lf 9298194966416557129828) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343)) (lf 3408255)) (node (node (lf 7046832169) (lf 6443139126) (lf 7046832169) (lf 7046832169)) (node (lf 5839167571) (lf 1022425977399590938) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 103364428267546) (lf 7986798679) (lf 7986798679)) (lf 125351036895239)))) (node (node (node (node (lf 1138821) (lf 1035930177802911802) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 1080989262411497526) (lf 12550758563) (lf 12550758563)) (node (lf 48934106587159) (lf 1022424878559035428) (lf 48934106587159) (lf 48934106587159)) (node (lf 1121531563521802424) (lf 7674638256163890004000) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13624254603) (lf 138547391594592) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930775) (lf 1117004865827618892) (lf 34638441930775) (lf 34638441930775)) (node (lf 107598678076773038304280612) (lf 7010438364923710062604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 114361021104176) (lf 3260711) (lf 3260711))) (node (node (lf 2214797335) (lf 1117004865827602476) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 8456503380) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 7969786151448175050766) (lf 909411) (lf 909411)) (lf 3514795)) (node (node (lf 1237135) (lf 95665968021550) (lf 1237135) (lf 1237135)) (node (lf 100344827939109294114897932) (lf 1022405085738827788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1085498367919390896) (lf 7305658333195195957270) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 126452763508780))) (node (node (node (lf 106501) (lf 112159112544332) (lf 106501) (lf 106501)) (node (lf 91277957943849737030778894) (lf 918836585008037946) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103972048137830297449857048) (lf 1022420481854636088) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 139104597278908) (lf 8560226086891635212320) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 9961593089371192508422) (lf 1135033558861054054) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16711622809) (lf 1135019264605683788) (lf 16711622809) (lf 16711622809)) (node (lf 135805324288167) (lf 6494001588452941152268) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178809) (lf 8117423179721670639676) (lf 3178809) (lf 3178809))) (node (node (lf 12416458905) (lf 8456421420) (lf 12416458905) (lf 12416458905)) (node (lf 1026930679425286276) (lf 126450683084886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986468854513834) (lf 114358739402766) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3285391)) (node (node (lf 12013854883) (lf 9150666020136072118318) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 1022413881966198798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651)) (lf 918829990421299246))) (node (node (node (lf 139271) (lf 9060728910) (lf 139271) (lf 139271)) (node (lf 11215841098488869093392) (lf 1026922976333430842) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321749) (lf 972881979761164350) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 6789194543922755797030) (lf 3178761) (lf 3178761))) (node (node (lf 11879456911) (lf 138547391611004) (lf 11879456911) (lf 11879456911)) (node (lf 8389107771) (lf 125351037157454) (lf 8389107771) (lf 8389107771)) (node (lf 66528037642341) (lf 127552744914956) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 108864402407486) (lf 3342661) (lf 3342661))) (node (node (lf 4093861909) (lf 136347898544172) (lf 4093861909) (lf 4093861909)) (node (lf 5973286983) (lf 1135032458745249888) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 6494001592850987663380) (lf 15906676941) (lf 15906676941)) (lf 3473785)) (node (node (lf 1035920284480454790) (lf 1026932871938015286) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553310987325458780586000) (lf 1044959918052671508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 7969741122048971030554) (lf 2040053) (lf 2040053)) (lf 102263507337270))) (node (node (node (lf 1384581) (lf 8926511188) (lf 1384581) (lf 1384581)) (node (lf 12685090995) (lf 102263037886522) (lf 12685090995) (lf 12685090995)) (node (lf 1585320401323098144) (lf 1044959922884509788) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3277077) (lf 108862791794726) (lf 3277077) (lf 3277077))) (node (node (lf 12013723795) (lf 125351036895276) (lf 12013723795) (lf 12013723795)) (node (lf 12819341489) (lf 1117024657037197390) (lf 12819341489) (lf 12819341489)) (node (lf 136904835915945) (lf 7674539167076483022862) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424597) (lf 120960775323736) (lf 3424597) (lf 3424597))) (node (node (lf 10478164998019837231116) (lf 9297996778346138517550) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 15638077641) (lf 9298276031209849946212) (lf 15638077641) (lf 15638077641)) (node (lf 1974385) (lf 120956211920916) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 12416524455) (lf 138546787287094) (lf 12416524455) (lf 12416524455)) (node (lf 1728659) (lf 15234973722) (lf 1728659) (lf 1728659)) (node (lf 16645021926) (lf 114359544709146) (lf 16645021926) (lf 16645021926)) (lf 131950455947318)))) (node (node (node (node (lf 1138823) (lf 1135009369000722437) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1080990361923141686) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419557713788950) (lf 1022413883576811558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1024123) (lf 7969822190140798730272) (lf 1024123) (lf 1024123))) (node (node (lf 13624369291) (lf 1035953267547095140) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 112156629172300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003074085041039229124) (lf 7010456379322219577356) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 7010609525898806263864) (lf 3457325) (lf 3457325))) (node (node (lf 3825410069) (lf 5772050476) (lf 3825410069) (lf 3825410069)) (node (lf 14161600707) (lf 1135032458745249876) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 7010609502809062080526) (lf 811051) (lf 811051)) (lf 3457381)) (node (node (lf 1318945) (lf 1026916379263762478) (lf 1318945) (lf 1318945)) (node (lf 121509793849485) (lf 1022420478901846028) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 96767089967126) (lf 958563) (lf 958563)) (lf 136348368306220))) (node (node (node (lf 1155205) (lf 9060483150) (lf 1155205) (lf 1155205)) (node (lf 131403519221927) (lf 9298077849736501100602) (lf 131403519221927) (lf 131403519221927)) (node (lf 136354006106264) (lf 1022421581634715708) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544902529086) (lf 127554087092256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140973581) (lf 126452897923174) (lf 1140973581) (lf 1140973581)) (node (lf 34638576050203) (lf 1035940072937799756) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143297191) (lf 8117360102938608271372) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326265) (lf 8560172059089269456956) (lf 3326265) (lf 3326265))) (node (node (lf 3959644171) (lf 138546787385388) (lf 3959644171) (lf 3959644171)) (node (lf 56630687948871) (lf 1035953265466703958) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 5903633724897170210836) (lf 7584194637) (lf 7584194637)) (lf 3457393)) (node (node (lf 10773348921001831055364) (lf 1116988373556199470) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523106831) (lf 1022431474152505358) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 114359276273686) (lf 1859763) (lf 1859763)) (lf 95666572017710))) (node (node (node (lf 139269) (lf 6443139079) (lf 139269) (lf 139269)) (node (lf 16174686383) (lf 1135009369000935482) (lf 16174686383) (lf 16174686383)) (node (lf 68725718556749) (lf 15235317828) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 6936804525309719674918) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 95663149137964) (lf 14026940557) (lf 14026940557)) (node (lf 16980091067) (lf 138546787303502) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 7010429358823966933006) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 120959030493246) (lf 3342663) (lf 3342663))) (node (node (lf 6241624091) (lf 95663954509870) (lf 6241624091) (lf 6241624091)) (node (lf 7047028805) (lf 126452293746784) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 7010555462912068419604) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 2751782949) (lf 5637783606) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579145) (lf 1022418280549646358) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023543) (lf 7969786158045244817434) (lf 2023543) (lf 2023543)) (lf 112155286749191))) (node (node (node (lf 1646737) (lf 126450683002885) (lf 1646737) (lf 1646737)) (node (lf 12416491669) (lf 9298185936127558189114) (lf 12416491669) (lf 12416491669)) (node (lf 827491) (lf 6493893502061884063756) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 8560118009296671146032) (lf 3277079) (lf 3277079))) (node (node (lf 5704425491) (lf 8456159276) (lf 5704425491) (lf 5704425491)) (node (lf 12819243169) (lf 136347898544206) (lf 12819243169) (lf 12819243169)) (node (lf 136904835899593) (lf 6493974567954688507918) (lf 136904835899593) (lf 136904835899593)) (lf 3424599)) (node (node (lf 12819112091) (lf 95663149400110) (lf 12819112091) (lf 12819112091)) (node (lf 5167996995) (lf 1080990362862747750) (lf 5167996995) (lf 5167996995)) (node (lf 13577312605488510795824) (lf 7674539171474529533974) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666571690028)) (node (node (lf 15637749925) (lf 126450683002934) (lf 15637749925) (lf 15637749925)) (node (lf 64327672078421) (lf 1022418281220735008) (lf 64327672078421) (lf 64327672078421)) (node (lf 13872496543863466164280) (lf 6125057710773940551712) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 138547391594550)))) (node (node (node (node (lf 1204363) (lf 102263507894330) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 1117024657037197366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287348821) (lf 1022425978204897318) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 104464342564896) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 81000834017446539126980612) (lf 1117018059967332359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524279136281) (lf 1117004865827668044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 7674701319752812838968) (lf 3457327) (lf 3457327))) (node (node (lf 5973155865) (lf 136347495596076) (lf 5973155865) (lf 5973155865)) (node (lf 55531042054213) (lf 1135033558256894036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941707) (lf 103363622961166) (lf 1941707) (lf 1941707)) (lf 3424615)) (node (node (lf 1319065) (lf 1135002771931267118) (lf 1319065) (lf 1319065)) (node (lf 121510062301325) (lf 1022438071088152588) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 101165136543766) (lf 974931) (lf 974931)) (lf 8456077317))) (node (node (node (lf 122887) (lf 131950321729614) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 102261024473146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810635) (lf 972880880249536572) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371))) (node (node (lf 2214731789) (lf 1135039056553410672) (lf 2214731789) (lf 2214731789)) (node (lf 855787295844221098) (lf 9298276018015710412876) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8781695141208057757862) (lf 8117414146134136815628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 7969930291925018607676) (lf 3473723) (lf 3473723))) (node (node (lf 1532059) (lf 1135032458745249836) (lf 1532059) (lf 1532059)) (node (lf 109964519030918) (lf 1117024657037197398) (lf 109964519030918) (lf 109964519030918)) (node (lf 7315693613) (lf 7010456383720266088468) (lf 7315693613) (lf 7315693613)) (lf 3424627)) (node (node (lf 56628540153895) (lf 1026922976333217846) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 1022405086275698708) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 7674566195271317061658) (lf 8389599349) (lf 8389599349)) (lf 1035923580867362862))) (node (node (node (lf 79791760605869320014184452) (lf 126450682986501) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 1080966172667199546) (lf 1466419) (lf 1466419)) (node (lf 16980353229) (lf 15235334214) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 7010609516003201613862) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1135002771930857516) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705591) (lf 8456503374) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807751488355205353373736) (lf 5903633721598635327502) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457357) (lf 120959433146436) (lf 3457357) (lf 3457357))) (node (node (lf 4093911053) (lf 95665967775790) (lf 4093911053) (lf 4093911053)) (node (lf 13490512069) (lf 1135043453861691488) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 8117414150532183326740) (lf 7449927727) (lf 7449927727)) (lf 3506557)) (node (node (lf 3288670245) (lf 136347495546934) (lf 3288670245) (lf 3288670245)) (node (lf 131955422757008) (lf 15234940950) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147447) (lf 7969822186842263846938) (lf 8121147447) (lf 8121147447)) (lf 8926183478))) (node (node (node (lf 7379454317793767374980) (lf 138547391594582) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846777896962130068) (lf 1035930177333149754) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1876195) (lf 78074720927756) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 7969840213335401267248) (lf 3490077) (lf 3490077))) (node (node (lf 47832447000599) (lf 1026922976333217836) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416589985) (lf 136347495612500) (lf 12416589985) (lf 12416589985)) (node (lf 9150666052579048063176) (lf 7969714093854136991758) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227993)) (node (node (lf 1319055) (lf 1135002771931119662) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 9298276037806919712880) (lf 1663171) (lf 1663171)) (node (lf 132507191877809) (lf 6789122477532624715798) (lf 132507191877809) (lf 132507191877809)) (lf 102263507337260)) (node (node (lf 1400875) (lf 8456421430) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 1022425977802244128) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456441) (lf 6494001599448057430048) (lf 136905775456441) (lf 136905775456441)) (lf 8456159239))))))
set_option maxRecDepth 524288 in
private def p23815 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35440a28e009f2f06f4122822c9f1f32a40a68dc29f0f139c79ac5670b1522be31085a19e6a1682370c03900763e3a31ec63d09ce3e5c7c3856904ae22bc467855b0bc21864036806b007200ec03780711f360aac07687f71b6a0b24169823b103207fc31b82df0dc13e7630d820505ba0ae27cdc2f5007200ec17880ec9f331dbc7a64f979f0e095c15582e906113e1e31e84e7115e1f1c2af84c5007a3e444518477007200ec2e782ab01da0a143fb82c905a6097c2f481c10f36206425282010c360b747c34f95894a3e1e7c382b89f27149c2c74e3b8d3e1afa31ec63d0076305431e803d1f22228c62b848b18e521260eb8c22897b159c25e463d919e18f44244d0388963c7a658c5e31e6d18f631e869d8ad2095c2c5463d807a3e444518061002601bc3cd863d115e17b42b381cb097918f629f800f00c201ac05987c7002601bc24f81cd1a061fdc038801500c2127c1a085e10402158430c803700760b8c0e0869d0c7a085410b8cb09a07178429f87c70402158430c82c90fee0b8c0e086490c6e0b4c40c469d8bc2158430c82e30382340c71d83bb0d393e4623f85cd09e2125a7c7c2ab05091c5e39c8716815f00fc05746538e8a194c02f4f8387a61b96372805e8e2b1c543a6875a8dfb1bf4338c7510ce104be0978f828e7b1d6439e85a48cd71d4c335442f86aa10ba332c251015a1aa438186649f1b037c0814f8b85c625ba7bfc9c51efe28a27c4c5e10bd228a2356c74d0d591cfe3a6873f0b491bfe3a286fe8cbb1d4432e4f878ec61afa37cc2dd1451128e2f384150df2128a32dc7530cb53e160988f8381b201fa7c0c2df1eff0b844ae4f7d8636100a7bdc6ed080d1aae78386aa8dcb194c3a286e49ef30be42c546878e8a1a1a455c8a7115601fa7bbc13300fd3dd612d825900fd3dce2b4823e9ee30c5c19f4f6f8c360b7c38642078406081c0da46f78e9a1bda7b6c13303f23dae06e807e9e731b1436047638e721c8231bc61b05be3ce22d0c7630d72186431b85a105713da657387548db71b6c7b3c7590e0d3cee23c8f3a9ecb17842ad86349ec714a42da84469ec30cdc2514f5f898e15d27aec5490c593d6e2298545013a3c9a7acc36b00fd3bd61df84c50b1109b677982c51dea09ac136467d8ea219f2144c28900bd3bce296820f04223bca358c7450d611ad638186b49eaf155431a4f558ad2163a396c72d0a31191e32387568587082c17282c28c77186431d41438422050c1624f538ac218ea386c5e50c71192e325870c895b017c25682a49e8315547a04f43883e105a21ac5431e8510c6218807b08693d462b186190bca0b8c31b4f4f8c32187c35d8f4d8c3217842ad8636894f11e425346298b8e18a21c0c1f103d612621bfc481090a0732136c26d07020dfc0154f4b8e3e1da27a4c483090a00aa7a3c5e30c691b7e39c86de9e8b14e41e18375013a0e2a7a1c6250eaa193632687630c693d062f286349e7f15d43ab87590e651cc677c87309e7b1554780c6190c6d1aee79a87628d3b11e4780464988f21aec35f86470c921a7438e872d045e129c1dd85188e3f1d3438f4eff9dfe146279dc337094d1be639087390df118f631e8f339e6608b279cc26105710af6102826105793cde1f384148c6b186431a4f358eca1d5234fc7390d3d3cce34f87390ed519560e5856b039d12b635982898e5e195213fc04b095a08dc0e640ed84fe16b414440eb81da03ac2dd4f3184ca0afa797c34f06b2389a796c039025601fa1a1c4b106ca0d0a794c1a7037617541414f25834e06ea18ac04d062a0cfa6fbc1d903be37da1a1c04b06853c8e0f282a08d0b0df4297400183be001c0008215036a1a141274343839e00a41a14f1786c20f82785c04d06ca01fa351ce370ae238c2051c03701451a1635187530d0936d60258db49def07ac02581a7039d36d60e7801300fd1b463a886d0855f15342e8862c855b0ab4157807e96770dbc03f4a7b94f6189c3aa864d0d721cec15c85170b4929ee285850d0b4a0ae439f874d0d79285e039843293570f9c20f8414877b2ddc30c83bd05b6285c2f286390ece191c35d82e714f6098417489ab1286081416582b8827b04ec09e802a95cf1d9435c43bd877a2dda55ac61904c2179415e86e19e1218da1decef7077a3bdc09f8a7b0c32110478b87630c9a1d547858b750aa20b647928632877b2b9c2b08ab507b6114c1e08375030a110478b8db50ec61dac59d864d0c921c14370846b08220ef21efcf0f08d50f6e1ed807707bd3bde7918ef70c9a1d8c78b4ef78c323bdc53d87551e162dd44a18f29156a117c795c2d91e293ca636c8545013a2b9c793c3c106ea0e2a792c6190eaa3c2c2e98b749e1711541678f0a9def18644a18f170ec619343aa8f2516ea115477b4f2585aa0b0c16085210b5a18b2791c44f16353c162a28f049e4309941434f1f883e11aa78ec47f092d3c6e33a87450cc13c661be84469e2f186459d8ae70bc6158431a4f158aa20df431985ab088d3c4e15582829e230da43054f0f9df21c12786c32700553c2e31185c716353c263b38f078eb21aea782c09d04413c0e1e0846a9e0318dc28c87671dff1d643954efd8b7e15043104efb84c20aea77cc7650ec53bde2a182d10c493bd622385b905893bce22383ed07de00aa280c315068d13fe27f807d0a01) (q (ReplayFast.packedGroup 6 0x406e2ec900ca03301cc07d50178b921cf280ac5c70c45404e2e9862ca023174c16c862ca01f166c28682ba89230c84248500d8c3e1aec31c500b8baa3c721c0c5cd07014026044802aa00f150c30f50058bda40027fbc2e51fed400e2108416a003173c155860e9fff09941624ffd9e96203a7fdc4790bd21cfa7fcc26505813fde1058fd48a17142c30f4ff58b7e171c5914ff38cae1d52261c1bd09853d0e1f38f429fe316fc7b34f138b9e3c4a7f7c1ef03a13fb628786349fd709941414fe9877e11c2335c66b0c9d3f9e1f384029fcb178c20f86391e1e11ba7f1c2650b753f863ab846e8dcb1b941e84fdf8ece191c30f4fdd8a76171430f4fdb811a028a1c0c5ed07013f662e385e3083e3f5e7e7846e9fab0b4c7984fd389c6182a7d9c2e51f653f46155860c9f9f1c1c38286471df23f3630f85090c691bc6190853d0b920f9c20186f10dda1c5c37a848d082a3f16262833509750e0627184bb0982146c2b583811f8a072a7e5c6bb0c413f262b584ba9f8f1bcc3af4fc5834e12627e1c313067d3bfe77f875e9f8307c40e546c386461b0c02f4fbf8a9a17443154fbd9c6638ac2088d8a892f13dc24b4fbb8a9e0ca478e4fb985360a027dbc6470e913ed611f82410412073a7d9c20b057d3eae71b8e330be63862354c6510d5209423a9c53d0ea53e662a186269f1b07a40ed84a48cbf190432f471988061bcc38c4f6788a23d862a0861e9e53154422f862a9e3f15443164eff8c9611aa77dc44d1e3d2ad60cb830894f7172c306476583f6140a3acc5c3084a17d2129c6510d52094a3a9c32109191d4629d86268e9b108c2fa474b86260d023a2ceff0e391d0e21085f48c931c847b345658aca19223a0c0451f55199605d8664886b185c21a473b8c2e29ea251c47909451ce601d8f28892f11fc24b47378bce3d82397c2df1569129623c84a48e5b05747cc472580823e32097c1f9025d081e0198206857b0b7415e470d8c321c32246c477091906de01981b6836b00cc0da4325806a0c92191c0350645027e017809e820b010408241038082040a083c041020d0406020810081f300c407c40ad807e02b2058c03f0161071602181c48387010c0e141c78086071a38dc61b1df50cee022833a867b011419e4339808a0ce231cc6190c711a4e3ac86928e271d6438946578eca195a387c7650e351bd63b286f4801b1cbc00646cb8e5e1b2a347c72f0d1d1a9e39786a68cc71cbc33146e78e5e1b9a369c72f0da51b263a287248d8b1d14364468d8e8a1a3233ac7450ce919b63a2866c8d371b1434d46fb8e1e1bea379c70f0de519fe387867e8e531ce439647278e721cda377c74d0e951b3e3a686ee8d871b0c36747038d861ca2374c6c30dd11b5e36186d68dd71c0c39346a98e061aa2348c7030d211a2638186888c831d4c32046c78ea61b1a31fc7510c7d1a2e3a8868a8b4b1d0c2d246598e82169232bc73b0b490fae37583ea80bf196402f46518cae017a327c65100bd190e327805e801b190c00646458c8a0032320c64100191b0636086c50ede3c027a9c6191ea50ae630d82b88577186c15d461f8c2e187a313c6170c4d189630b86249dfb185c77e448f88ee123a248c47709213e7e2418f9e8dc3173c37044bd890212f27b8c04d1ee109fe0f6827e8cab012c32a4fb181aa028a1c0c47f07013d1e2b08f468a0301342804f2583d63c921a1c1f106853ebe04580a28397012c0e541cd809607320e7c04b039d074e02581d2868f01341a34341809a0d0219fc04d067d0d16026834483a3012c0e841bb807606ea78ac45f1e29029e01b80a68633120c18c40fb807203ea059c0470165130e24084c28213012408440a5806e0292054c0370151126623f8498893711fc24d44c18902130225fc481097d12ee24084ba865b00f4196432b807a0caa198c03d06610cbe01e832e866700f4199449d88fe12727c8c5471f210dfe025837e9f5b086410a8cac8c7f18fc0064fab869a3e0a049c0930a5d02662dd80f301313ea670e8ec108d23b1204cc52b0a5202647a444a58ab612927d3c5cd09e2182a788cd23044e39b224bc5cd1e22125a7d2cddb1f47051c65c46159aba05146f046138c26169c30a4f9f86c60da418c4f99828a056464d4f95824e04943074db585921ae615580ec870b0e1434e84e705561ae2430c20305be18dc36086c51f311ae6035806f00da01c46da82570ad20ba4120817f061118f677c8710870b18f401e8f9100720184009803b00de3e7c2e782ab0dc203b412f85b303960b243068dc9098a1ae4390838510c21e8c16f87ca90c30b8416e87fc8e431dec3ba82dd0efd1ae630b8f670a860e1410182b90d721afc3b287390eaa1c8443087bb0b8a189c22d87b290c321843f28897101f11e440748618c2e11dc2e286270e56203c22d8860901f157c2f48fa48e57116c3ee43858a86185c01b803d101a1ea43e7880f08ee171410081c10abe17a4252871b0e3a1d943ac87110eaa1cac1c2848c9ecf1e3c3bd87750efe11e42af85e9038208147ca451985c23e8a1c2c6270a3211241b983850762200a3abcf670ead3e960e084a49f47158c457c617115d3e864018457100d3e7e2e782650dc13e6e2e2853b0c43185c3104dc98902372234bc7390d2d38060a68be08c47185c3114dc989ce17b425e4d519b92) (ReplayFast.packedGroup 6 0xcaa86bc369086543561a68338a1a704440f490d18202433e15190cd8d6a19e2865c4f10a8e162a864c363067d431e0fb8f0aa18b03a485250c3801e005c03f50c181d603ea85fc07300ee10ea85ec73d0e3a129a85dc3a306551b0e022830f0d8542e6046808f0a5d42de11580aca16b0edc05750b3844e02b204fc083070e027a858c03701a601fa857c5bf0c4142b62088102981f076c60750ab808642a632886b50541071634881c4a14f00cc089804106ba4082852c12d01f5285e03b8a16836f075c0d281b684670f841ee854b07610246048823301652cee06e8b3aa14700d41aa8288a143021c0564bdd88222f7284fcbeb08d22fa25dbc0b9176d42765df811918052c462668b10a1370434609c0df0201303e14682a09093303c4248c12a133047408a8bcaa12f0a242f986b305493d26096843a9a6b032405d8bb69a530e7c0524c0f83c607746054be5806a00cc6074bc39786056c0a48bbc97872f0c0a28be4985702fc0638b9a98470e8c1984bfd811202ca5e6cbcd185607646114bcd83ce077460b4b9f979611a45e448d78a66235a58ecb15098e2c725a9c0b705112d2e32e80ac913f227c5a584cf16a5227e26484cd1699223600f80a48ccb010c113866490f7122c5fe4871821e040a433cc7318da17cc61a485d98ae0ff4636485788fe120c197485198da31942348c088e970e641b3832c8e030a445ea46c98d922e7c0ac8bcc8d9305740b08b88897331bc0a584b889b7035c1ee437789f6162218ec53d063a0ddc1c644b997da31bc0ae8161179e2e84074808b1e9112de1b7858701ba0f8213cc5d10c65048e2aa85d91e01013e020804f19c903be32886b51e45039e28d8521047d0156189832e80a71b2c380404f809e011469680531a62015403d835f021234a40738cdb0b9e0ff443388510846215a02ac0531a62011469680431a120d0c69a80550212049468a86130be6219c43d841f11190156027802701ce336c2e785d5065e34a41fe886710ba17cc2458d1504f23412029c0451a5a013c09383630b9e10da027c0431a1201146968bbb009e049c1b18109004e03bc25c8340809f010c684804f03de07c43098d151a6234d42f9886710f6107c438404f809e340409180431a12014c0e780250211014e0218d09008a34b45dd84b901e1013e69880431a120114696874b093e12c425c9091009e34d2028c6830339013e5dd80ef096e0114696804f00a2015402988751a2a17cc433810900f6048466d819d07fa1a0c69486c90626136c243832e90eb0494078474b9a62010c68480451a5a1d2c69490971dee0d0c682849b1a6a122c42e88750842227a84bc343212e0494309509782120d0c0128613212b07bc0e748719a62010c68480451a5a21c442b8421111a42443a58d2907fa336c849c0e702420422848c4b10972182a25bc0431a1201146968bbb08d234bc1b0833f062a0d140138029096212dc084807900e6072c78b83dd0a96162c11885849ca308ac728508f84d6083c15f507d8b8241f2838c4250bb241c423745858b0a15fc297508d8bca3c02845c56709ce1622844ceff20d5404e16b90128b273f2c31a45918b26146c2c8473788f21cda843c5cb1eb942162dc843d08863bcc1634fb78c3e3edc2fa507f899e17d283bc13f058141d67808513057141ce2fb86ef0e6941b62f984029f730b643174f0d8aa2404246bc5550bb2133c8368f00828314d40a08f9b0b8a0b4430f845b11ad261e3b587690e2e1bbc24785f703623ee20a0d0750a6a05044c3845b1309261e312861f059e171c4b147b58b660a020a1d0770ed50506169853520fe112422d845d20e618842de8265130e1ed43d9897304da05040a1854f210206e47869084a1030994840508586fa050c1d883a901ae028a839c45b20e5420e0a090819e420a0409580faa0ff14d4312861f05a2171c46b47138e261cca820d0410ed141f6267848ca0f73be478044f98a9e0ea41d88f1d01ae13e427b807ea0f311541678624a0ef1c9c2ba50758a6a41ac22a862520e70b4446b50719e1e18d2398c7310c6941be0968432a0db1cc42b9506b889a171c30f5069877a2d4a833c4fd070a01fa301c6030bfa16ea832c0eb20c103c608480ef81e203bc2dd46d78112032c05146678dae199a831c0df01f10ece28d852507590eae1d9851f07550e5e1d383970a5d418609480fa8b0300bc06186428af716042bd852ea0bf175424e467b8dae19ea82ec0790871416e080800b038541661b28344922f41642128423122d416648f841f1255415e0988438a0ab01f403a83e0a08f14d482350538ba618ca1c9c393074214ba828c1e10066010408882888cdb19b4330504f83d6072a826c0e901f5412e04580a48b3b16742d190499e023c2678482b8a08f3cfc30f504583ea06ea821c5c7089a188a7acc03d1eb1410637785f6a07f1424780503d8cae1d1a81dc2610e75383e05d80b91c1d40e604380aea06f031c05e8cf698c70d6463150358a86171c310474b86be1d2a819c6ef0ed140c62e28f4ea05f0b44816c5430c4940ae35d8624a0530f9c203502781a602a2812c0cb0151408e2b18f00954b0f04552502183c60a2280fc5bf0c453e6616886fd8b8e3e62248c53d092110ae37e842a95fb407457e8425167d4076211841f164528ce52183c11465))) (q (ReplayFast.packedGroup 6 0xbac19547198b860c8438c91369efb170c36786ef0bf617e4262859f1efa3c72898c3e72261451e1f39002a28b0df41d7506d8ea60c848365143884245063a1913fa276100a89ed0b9014d1cee13085c70e7544ce2e3861707ce44ca2d1c5170b460ae239dc3e70e750c962458324a277131418d8f1ca27317b425d507d8a9e438a39dc5eb0e750fc62fa83f120f91a3e0e1868f0ced40ee2ef903a8a2314441c5440b806200d4205513388f244ca106c20d041200aa32cc4030de619623a1c5c30e85447e2e1911ea26f0c8483e5135803e03ea3a1c5dd0e8544ce2f3873e8c8b1a2432251318842101a195d05f06561262801c5dd20050cae1b5832a8e270c8438946858a961a122a2c09d0a8a087a6afcd5f197e056470d512f82ca059c70d4dd9825641326accb7f16d613245ba4cb7899e2de21d2cd591bb2053465b4395872a0e94297512da1720292389c533099e41f43898574a257035405451298a3614941d4512786d20cba892c5590ae90bae0dc802a84170bac1055123a1723ec2890c05f0dd20f3a189c5cd09c60e0424c849b06be0c4c2a7832aa23f177421085f8a23b035c7d7511b877e0eaa85ec4cd16d11bee03c81ef01f60a1220dc5eb08f20cdc85e8659052a1bec20d51198116029a822c265223203a47909045050544661329081037601e40fa80fb05053e5e2b3858d1f2e12f23dac5a70f69445e26285748417082c79851158bb217944f65113848a1642888c53b0b8a123a0a1c5550a66048c2678142a20b152448e5073a0e615d234dc69b0ec13f2e7e58f009623133c58850bd88f242f2833c4fb20cd3f7e29a8fde9e5314d4794405386aa014a361c34b0d85434608890d0a1ef179488250b3823e43da842c35d21092bee2e38afa911f1764447459d810e42ca287c50f0b391ce60f58738a2070984881508d8aaa4232196c36706590fde1cf83f68c0f02f430350ad822642b204fc0bd013d443e22a84a2a1770da485d507d8a6641f239bc55d0e6d3e6622d8f98a21b07cc0dd4e0f817a383a81bc0c9206d3e362f08f8c894b17842524725821a1c9215ec61b0579442e05d825116972d2c350510982524132048c0cf0121013e01f804e80ab0d7c02a4bfd81962ff2883c36910ad3f0e1af8fc29e4b00ec792510585be1b0431b510384060b7c15c4fdf9fbe42326b1c2691ac53ca67e5908c952f440c58289190a8615145868a970ba23ca2881c53f12314406284850d209143fe1cf858ea1fb0df42d884469363288454182dd13613dde0fc8f7684f704ac13d50fb81ae02a287cc361068909ee13d90c0a1ef17cc15150f18082044c32950e9a01606ea871c5cd0931024e06780b30122024a842c1e9023e194a827d0df01f5412e06a8fae84ff008413f90b89fcf035c1cf904a9bd300741974b3b825a43a407d432d807a035c1cd807f003a0cb2068c0d10165025e0fd8b3a812b025c04a852e9ac7099c0154bc5834e413a355c0d107b90a6613082990d560ae2029c05306452bee22b8fe687130dd41c44891884a11342fc859f080521562d585b10c1d13e61b08340848340e407190e284730904293823884f3153413c43f98ede18ea1fbc3a101163d8c85c43298652067c22483f709460df40c090f507f213e422d8b0f06fa060487a885910aa421452682cf07da0fbc0158891161616fc57d87670c8e18842a1891895f72f1457d489186fa2bec87a85b50b6216ac83285b907ca060487c8891178b3d1c56348919122215442c861703421da430782fb055a423c4f384ed149a09847fd8b069123171458282ab03720a1227cc44909460df487a85b50b6216ac832819f03020fe42dc800f002e421422d8afb149a2b1c58785e3059e158448c8543111e2c2c87c85930b8a2c141558285092a13e2447c5bf0b250fe6251837d07f1128e22e845b152d0fe6219807100d216ac84283f908b62c3a1fcc43306d201c403484310892116c57d8ac70bc611742b08a9721e213e42988b050b8a164c1678a4c87ef067c224888f161a224422c8aaf06fa060487a8b330b560f942d885b520ca05e48428b6315ba29b42b083f7083a10cc878836306e2146c2a5854f09762d6c5a784a316a90fde2f18a090c32098416f8f010ed20fe45e28d6307ee1cfa1fcc15107f237a2436c2050e5d0ca6224845308aa113c1948aa088e7028c1d5432986fa43d42da85b10b5641942dc83e516020604436886b033e06848428b2d1596295c2b090f7065201fc7b8847303fa07dc14244738bc616c41f2819721f22ca42118f470ed21db437b864b082a11cc19b83c5163e2c942b384ba8653178c30c83e510da067c0d0807d21f62c942a583d707520ca47ac8b1721f211dc59485c11e8e1da439f826113dd43ee2b085e3032e3d5c1e2876b0eda1d8c325847308462ca487c84c509da1cdc58f50f98b6216ac30550f79602107421990f106c60dc428d854b0a9e12ec5928b17163e128e19b84c7094543d60bc8446a1e73be47a350f188660db41b483a8a1df060418150d5861e4352876c1a5038543ae01a8353051143a600c8011025a0db403f50b586c601fa303c08721691806300860701d534a606b8d28a1cf0414872c67b0679438e78d8100a16304c485850e1893e073a86fc01f0145014e0298428a1bb0dac19750db81a6028a86cc31306be) (q (ReplayFast.packedGroup 6 0x2d8c13082cf040a14ec22d91a883670f940d982d505160b947bd85210ba6099416290830362174c2a8854d0a9214c42ef828b05b6170c492876b0e2e1a5c18e863d092202745a689970402092c10e431d930e2aaa0d9c3e508121cbc7bd82610c32177c14582db0b8614c42a6855120060b2c8cc82030d7e3ce438b86df0d2e1dbc091888911162ab45a6919f08b23c142a284770ea61344190831d036616941c7838d07d203241ba83790c7e1b8c1e94f7ba0220f92492c5df23291cbe20483e505160b6c53481230ed61c5c49282d90e5d24962e1854d0aa2299451784cf0ea51cbe14582db081229a409187690dde1b3c3b5871707ca170c2e98f1f0c6628bc224913714ca450c52d4409a30e0f9614582e707ca0a2c16d840914da2d6c09187671e0e143e8cc893688130a2c16d85df07ca0ba4204908d124a266a204c5c30ece191c22d916287cb0a2c17383e522b6177c145840914da0984174899f040a158c49290490e5e1da40a786cf22622cca204c3e505160b6c2e1915b231a1bcc31182cf145d0f9614582e707ca457c2a585df0a1e29b44cf8b4f04c208142b1892520921cbc3b485d5029e1024599450f8516177c16d85c30a1e09848b2450f92ce116c49287670c8e401c47e43e58bbe0a2c2e1915f07c90af610282610bbe170c1f3873f0d7a0af415c8157029e3dea1f2c2db0a1e0f948d5450f8c3245344928967133e0984167850ea29b121c23b87690ece1cfc323826114da116c8a651ab890e11dc30c82db03163c644bc84491e021da43b386471fba4534599826107ce1cfa8afc2e90515261e2438aad22be14cc4c351a985723da43134ff398d63fca8d3c76918d61cfa1f8c5350c2e170c30f91970eba1d6c38b86ef07e1468e2aa8f28989f17546274fc58ace3f12898c5c32261468616991a085170a2c16991a2a34b14d430f51a3851646861329076a1070994841519f813a24ca8cbc4771fe63f728cac9250246266a8c0c217199945262aa856115b54506024804703292496171902285170a2c4928a0a989f10842e191408517313c14589cd8a9a404238ccb3515620f9c21087188517273414582610bbe249430d85c316a22cd423b84cf07ce45227a2c5d31e3d2736492919516b9249662782d9124a313c8c08a0104f2174478f9195140a23b44e6844922fe1dac36f8f4513b5460662782d9124a46545028c4f22e745fc26785330bb2170c8b9825f0ba6261a492c28b05be09842ec91950c3617c48cb893302461da42189181124946762aa919b859643da8ccc2cb2205465e145820305be09842ec91950b860b2c28790f707ce15545985003926624c4735d17302451d0e10190f68e73070435e86ad052d0a2e4de8a6f0516313c52d918714d20f9c8bf90030ed10a2e537919514d2186409187690dde26f42ef8c4f0be210c452d8421223e46043a1829b0516097c26284cf1cd629942e982d90a9a126420480f50e71465662791878a924042627cc4f232a461a801c6f70dde447c14790028837157420d51958b86465450489f3141645843aa8ef91e8e276a8cac5f10862186c2e185df04c20b7c5b18b3507ce1084635873f0eb640d449c518b8a8e138434e5189836208828c3ca6d14de296c8c391678eaa3be47a38a3e989f462c8b38c4f2311464e22d8fdea2cb0b3c8b29160a3232cd422d82cf0e75313e13090130bbe116c627518f859e43da8c5c9bd14de462c8c6c7551df21c328c5ca6d230f3e6447e4fb5847207c47da51678be2459a7efc5551fbd459e2189166a303170c8c34c4f8be210c42e18925189e24e449283e72301459e8b389f2a31317c4599843122cd313e2108c4e87e3170c26783f0a027080c16690351ed20ae2798c2d71e621484809518787ce1084627873ea30b07c40e8518385261cfa8c0c6170e7a1cfc3b3875b207d45fe2ec8f56a297170c1f3914aa2fb120427f8c72a2870f9c8a1513b8dde1b3c2e1840d227617d28bdc29b0611450632b86ed0e8e4502889c09d064214fc38b86df0d2e1d4c1c78545098a0efc889517784ae3d52204c42107ce170c36786ef22ee10228bcc1451ad941261708563040a41228bbd13b0e853dee2e183e70842195c7bd41438496050a373c6e70d6545d61018728a2e7133c23b85d90c32170c3b587690e2e1bbc1f8873ea2e314b411f516f8a9218c28b6c5611e0145ae12b8238a2d3151c78e516188b6458281fd03f0c3d459e2108ed4864f0c9c18c51658eaa3be457390748a330b3410185430a3103be0f280eea2c7187c8b0853514d1458616786229f8b177421083e70dee1bbc20a8fc50e85457e55584cf155940d61669034a2bb07b412e4f61955e2b741e18b5a8de7115c7b046998de61a62175c32b05d5456e2518459155d456633180aca2af00ec01c82868c7b15244998931024618f489b51558be210842188ea4894f0704253450f8c32143a2d1c61b1e0e168a106cf63041a111a4bcc56312f1143e28785a50e7e3ce43b490748a1f145c28749798ac225e28a9cec51d720ff46b0515186d210ea8a7ce351ade056466645a38b461cf21f6c4e10b1908361f683ef041a14ba8a6ca6d1fba29924a1c93b0992250a8a5c5dd229340f43a1433386d20cca385c7270e151d3e22584250b8644dc26787190e2e167c3a785f4865700f401d849c85d7) (ReplayFast.packedGroup 6 0x2c4458e4995899a131c5b7492f89e21642496d17f124b0f241ef4921889a171c21285d91fad24061b18340892f151c27890cb1f4e125c2c48f6d0c191cf65338a4114ba1cf453f8f470eda192c52888a98782340a131ca1704c51d4e2f18f568e7b28c47868a7d14ce1d4c3aa873c8ea729fc52e8ef91e8e29023a2c5d90c691cf6528844d0b8e401c480473983da06b411881ca8b4b19d4346905a8107020c05641199c4a38cc1fe8d4c81c3046407085a48e4719bc07c47158e8a203a288c5110ae51bce88887151fb91b76211846b1dea17d234cc47f22f918fe2e39160864b0d5c192459d82b244ba29bc1e92165145e05d859c87db151c1f645158bc645b2270c5c70de512662e4875288f700cc85541b3854e06ca205c4c5099212ec5be438b80ea141a172c4c916d90a76130873912fd098e1b683dc836707dc07640f781ee113c0d941378e7e1b7207bc5c307a6177c1c580f707ce04dc8b082cf0eba1d6c3aa875f0dbe1bbc573864b12fe265412b8569036610943ac84c504c62aa456c8f5b125d098e2a58f7a826f03dc1f38925071503de1c5856f0b860f4c2ef82610c362484172919722c21d6c3aa86cf0dde1cfc7fd8ae704c6102c20384030bf217d428b847b06360d5c14e84c509b21c8c07b8547201503de45482cf01ee0aec09b863e85cb248428a838b0b860f4c2ef82610c36249439e8ac30a6e0b9428b847916e62df42ea854709c2126478e895103620c6c1658f050d32100a492c3d3230e2d22490c38b0b860f4c2ef82610c36108439e8b49232e45841678b390eb640ec7fd82dd167a462c4ca473da30e0e2a29bc38b07a6170c2ef861b0842098428a8ac305ca2dcc2a38c4e8a2b170c2ef85f104c2186c1f885370862145229bc73d0a6e0fc41c583d30bbe17c413081b3086231ac2a585c30c361cfc32b914b0e121bb4262840306360df432283ad12262df42648c4f16e5244e24085672246163239ec38b0a96404229bc3f10716152c2e183d30bbe17c4130861b0862404429b43f1884a01421c5c3d30bbe17c413081b3086210941c583e707e21cf42308eee8e7b0e2c1f383d3036610942ef826107e217c421882d916862aa41e4873d07b63afa39ec2cb125d0fc65a184250be210c42e18f0d169245841f882cf1dde1d6c3aa8b390dde2b9c2a785d50eb244ec49784c504063c7415d83a30d2b0534665438b8b86177c130861b0d2a1cfc1c586dd8eb6458234ac1b3084a17c42188c6a87170e2c0d984250b860f4c2ef82610c361cfc32b914b0d2a1bb4262840306361b745c1891316e6400c2a785d50e791b760d984250b86177c30d82610e7e1c241c5914b07a63c3449086dd0ba2153439e46dd95662db41e4846a871706cc21285f10862170c1e985df04c2186c5a1838b0a6f2d2428acff322c10e2e30d85c3084a244c59c85d50a9a249416c89970dba1c2422f8aa90a6e1cf428a838b187d1cf621285c30e7a24b2801cb8315862dcc29b85d512a2126c101809d059646227dcc5d31f711066022804108313e762a6832a9ef719142c64f4586420e22735c07307b9265e16c905287130f041c449879ed225fa492c54d0ba210942e186cf0dde24924bfc2611f3924b632b87490dda249689f87589243170c26782e51579244e23b903d0dc5244610282b8921b1c5430f486d88462c02397cea71d46119c70c45a3878a15da1e9cf6f07a6168c3b38f070e5e21b48cc892c91af15542b943ed8ace0fb2445c7490e8e191c77c903e8c8b0efc23541b7806619140db4889859e468a397d19912411c6623b853d0e31168e16785a28e33186c2b182050e511b8e2e0907e87170f2423a815f07150f4e1e98f45055e0b7c8c386e320221c6488289191216151448d471987a60b7c2ef826104060b2c8248eb321ee0ba42aa89888dc721b40288425230e0f4c7a282af05be09842e9862f08921b8c38c872e90db014421285c30bbe17c4130861b07ce10c48d38f6e8e5f244c73589108e33080c8ce8ad28dc70b7c7a987670eda3c1c325846b078a0f048cc890c8cd733140b28d64891f170429e848e8cb30ba411d463d87862b2a1e9c2d907a60b242d189210c67440c79c876f1edd168e2ef85a28b4b19ac07c45a38b7e08722a2c3c911ad102685c80a287a70b6416485c30812177c7b783d30ecd12461e2846a88fb152434e43e984060fa2204c5df04390f4e16f82611e0e168c88183e712590af62b183d2843b098416f91010c42087415e43e98aaa43da1f2c15319510f4e2b0897e871f080c8cd438d8ece3c1c8cc43798ace12fa172c47706421962145c56310d9098e23e82630cad01460d9828b05ca0bb417782f10be210c44f9842122aa38cc748811b018a079415086b100a10b960d98a0b05ca06cc1578a0106f2461c5024379a2e60b9218ec5c322850b960d98a091416176414582db063a0b944ab85631e021d9c3238f9911d90c760d98a090be226f421889f308420b3c76242eb8a8e175417542bda2023f2a10ec7550a262b9c31b41b3843a273414582e703660a2c16d8a6f23222d8a10ec1b3057a08742a4855116a22d7455884590e310af60d9821d057a2d440d982d50ba63c7c3198f5d08921c645ae42bd83660a2c16d82e914de26845a8861b08ee0af459a421d8b860a2c0d982db05ce0ba453789a116a2)))) (q (q (ReplayFast.packedGroup 6 0x6f42de85ad02e211343ad875514fa3f3c36786ef1df229c43ac85f90c6a15844208a430e070f4c41c446d8c7a05b42ec85d3153a2c945848ff10eaa3be431a846d1fee294c1e989ea8c7b174c0b685d9037a16f48bf85330aaa133c0ff8a5d0ed61d9c14d87270c8e15cc2ba824507e218f42c98fdd05920ca418546e395060f4c51046b787a6274a31ec63d154118ee16588f48b9f295c248c3d313dd11b62aa8563131108be7fb895483ff17648bf90330dc505b6236816d092207fc11781bd08aa3f743aa8ef90bc60b3c2de821d1e8e24ea236c1ff037a05b4117849108aa3f743aa8ef91ede11b2248ca770b9e08bc0ff816d08aa06f47ee87551df2270c2f286350ac22912236c5cf13f50ff635d863a82db173c0b6894e8773118476f41718a7641aa0b6c22f03fe173c59581bd0a7641ac394875f0cfe192c3ad86cf0922173c3818ac1045e07fc595844d0b7a0df40b683b91fd20b4418d8ac10a9611341d6809b02e20ff423743b9828a2d1c1dac41f205105b60ff85cf0d6e1c0c56085ab05a20df478c872906361d7c33f864b0eb61b3c3ae84910a9608bc595844d037a14ec30b84770b7a05b41d6809b0dae05bc1fe843115ee378c6f68cf105a60ee41da9175151105b659583bf073e05b45a38431083e0f9c2038159193105b60b683fd08d91ade09a875515ce173c0ff813f15120b3435b47298b9e16f4595822f03fe11343ad86cf08062d1a381c5cf165606f411781ff089a14ec270875d0dbe3d1457b469f842e39ea1ddc4571f320eec3ae422f8b9e2d840ff85cf0b7a24d450385e5045e3fdc535853f859a0872117c5cf045e26747a88a068987256c16f896c87770b44889422f8ece191c0de81ff1fba3e6c22d82c903fe173c2d682cf134629520ffc5cf0ba62e142e785d30e0626d40ff82e3144907fe2e785d30e0626d42b181ff0c322ca424881bd08ee169c57a8b5f168a253420f85e307ce145429f876b0ed21ca434f86f7082a0cd419b83bb16f208bc2b384c288070f9c20147038ba6173c57a88890e063d4a444c7671e0e174c2e78ff7150e25348cc8a248807107c20147038ba6173c7fb8a73150d07fe2e785d30e062a1c16985d30b9e1c0c54385ad03fe04fc16247038ba6173c101894c89231c0c2e78491164615544528889222a173c52a81bd0ba62ca429d886510d216f47808fcb0ece0b243238fdd089204fc1364889914a1c0c2e784911646174c59485bd111227b2452c7030b9e12444f682e305be22944c54a4f85be281a248c5cf0ba6293c2d6849114fa2a1a4efc41f168912462e785d3149e2d7c38189df0b9e174c2278a730aaa173c2e9863b0eda192c5a28af5083e1242539c2df1449293e0de89e90e06277c2aa85cf0eaa3be431a85e50bc627ea4f4c45b1fb9277e0de85cf0ba62dfc29d870316b241ac3aa8ef9134b2bbc2b086350bca287a49dc5cf13bd22967fb8a5491430f1483587571df5222e20f8e908e07173c2e98b850b9e2cac5c081bd0a762d84835875f0c962bdc3818b468d6f080c38d8a26837b173c2ea81bd0d6e2842381c3c51df51ade2e781bd0baa29dc53a8261162a22842de8b710bca0b7c8b245098bca08720dec1bd0baa27a42d68b1907a629f452744cd8ad21a120dec8a114fe176402881bd0a6a41ac3aa8ef91ead06f60de88a100a211342ea85bd0e06401c46d88a114fe0144381906b0a1214c426685d5037a1adc2b385d9084a11342de86351f9e11ac3b483bf0dde1d642628a72907307a4212844d08d60d6c53347038b7a29fc2ec88a100a210943ad86ef0bf21d640f4844d0d9e29c43af864b0eaa3be426685d5093e248431a846b02361584063835b09b21c0c41c805e8d6f26947fb88a4837b228453f80510ac6176435b8f010ece191c83585350a621434821844d0b7a401c3b6864b0ed21b3c3b5869f084a222c2fc8759099a16f4450844d14e207a426285d50b4e24ec7cb84bd077e06f423a822d045e046c062803f04a60d5c0ad840c8d6f29fc2b18051084a228422685d9099a127c2de82e3124218d47e787690ece11ac37786470eb217e483581e906b6046c29a84d905421c0c35b4ab38a961182554c3ad08c129fe2ea8a5114ef16b453e463f8b0614ba2d0c563040a0b8416785a10c7d29c601880350819268e1739076899b133417384cd05a616b483b44cd899a22842ea89a316d229c42ec856305c2187c78049a3899a22842ea85bd14ee29e4028844d1346175453f4a778baa294426688a105c229da53fc2e3137d29de30f8f4c94cf11bc235811b018e42a24d3c2d30581268e7a7854311fd187e3b386470c7d133602885d5099a268c4d485d5114216f42268f650ece191c80388da899b269c2de88a1089a109426685db0baa299c2ad86351f9e11ac3b48767077e1bbc32387590c3e13142988ff7114a15a4539c2570b19299e7fb8a50934f175450680f71fee1cf2266c5db0a6a13347db48a594e603dc50748a18baa174c5b985d30baa299c4d385630b9e2dbc2ec8b1700a2109445088a50b7a16b422790710c6a1da43b686ef0c961d642fc846b03d2046c063835b05121acc15080f714ee29f617382d320ed299e2ea85cf0ba62dbc58b8a1301ee3fdc53b4a5d8bb241048bf4a51942a03dc53c4a418aae15644c04a3196262c8c2648b1a932f) (q (ReplayFast.packedGroup 6 0x3bba343c9a5170117ee0a48fe4845b157c11645df859a080c17085d58ac614f22cacf510ece191c80389468af316545ac8579230e2d7a2cac93516c215541e88a6b04060b2c2ca43eb8bce0faa14ec5e90539174e3aa86248b3f120423f85048b2b43dc503457996c20f445358a4f07a229ac49a8a0704c2404c585453d915e14f42cd8f088a7b3c042ca88ae8a230b7c84644d38a6a188225ec5e520e908b616e897f038238ec11642c185a6099417382c084d707dc0dd420f84d6083c163448f81ca42021f5c55d1e750f461328a7c877314ec818431f87e22d8420f8b468623039401d80390509081e072828104f60a1a0dec1eb0df506d633d810082e3288407b8a828007077c12786a50d0e194c00181b482db3da47cd40e5863e05c44f881bd02e2174c18f8b2d0a760ee42de816d091e081c7cd875d0e2e1234888875515ce1d6c377861708ee177c2fb85f507a20d5407281bd02e2174c18f8b2d040e3e6c3aa8ae712fe29dc52c420785a2248a072c98f1fee2964130873f06220c8c58786cd0d9612ec34483eb040e039438d448f82e20c7c587848f07822b3225dc5dd0e99123e0de85bd02e2174c18f8b2d161e3d9c3ae86df08a214ec2478f271599123e0b885d3063e2cb41dc8b0f08a212f41c1848f08c23a4c77885871dd5123e0b683b9037a16f40b885d3063e2cb45878f670eba1c5c25d848e897b06f40b885d3063e2cb429d83b902da16f45938b0f1ece11441e4875d0e2e1b7c393848f0af2144425dc217124511d61be854b0b1e0eb4046c08d1f6110560d48212878f149c2a5808d1f6243fa18fc1bd0772105429d816d00a241ac3ae8717222216f41f8875b0dde17ec22686cf0bea167c20381170bbe123418f81e114e21d7c325817105421acc4f187ff05120f1c0cd8474882b05c42e98a290ba605c40b685ad01ee29f4545440b85a60b9c18243b982da06f426781710772102c20a8abd164e1b6c5a143b9882a06f4205816d099205c41dc8ab716420fc429e8b3c883303dc4f143bb84020eea1dcc3b90816105420c8171161e11442ea85a70ace131425d8055097a06f42e984611dbe122c7928e4a877317542d38567098a12ec02a8415083206f420585d308ae0ee2268c52d075110560de840b0a7605b42648171082a2c845ab906b0ebe192c22683f10dba11ac06381bd081614ec0b684c902e21054590906b0eb61bdc367844d0dba22cc45a84d309a216b40cc86430ce229f459e873d0bba3d0c89880f718251b760de816d099205c420a8b21081614ec2d586e71e32112436e8b568dcf05b40de817109921054590813f0e7a03dc50e441582da06f426781710b4e131420a84bb0ace2c9c53b86e3944603dc54246dd87e23f84835441582da06f42678171082a288c0b681bd099e05c459380f714ee2a1220ac4c50dc60efc2ea8055037a102c29d817102da16ac20a84490dba01441f890888dbb2c3c58184231dfe3f7220ac3d90a960df478c8faf0761102e0b681710ba62cb4028844f02da05c42e98b2d07e201442d381bd0816133c5c184c916fa0cd42d3856702e2174c596816d037a16f45a485dd07ce105437386f70dea106438487470a961b72373c4210bba1bc2205c4c9099e2e0c5be8567081510660b88aa302da106451c80f713a9106617381710ba616b4418882f027e106416343b987060c841dc46db884214f619084e11f8e2bea1c4c2e31fbd08be52683d313cd05c60b8816d0a7a17640de85ad045e158431a87670c8e3f7436d8a7d07111b6e0b6853d037a08bc2b0853b059e223a1c4c455149908be0b6822f07a605c41c487551df23d444bb8ff714750e260b6822f07a605c429e81bd1f360b242d689a3147508be0b8853d037a08bc7ee8455158d08be3aa8ef902da176431a856302e208bc0b8838887a3134c14fc1e1222105c60b6853d037a14ec0b883830bb216f414f86db22fe18d42b0805107e241ac22689210eb63f3c23586ef018e17e42fa811b09a2134c15086e707a11b6e0de816d0a7a1d9c323853b20d6014214fc16d07a614f42ec81bd0a7605c41c185bd0b5a01441f8906b089a24840ff875b0eaa40347e7846b0d9e1bdc3778ef9018e29c43ac85f90c6a1344269829f051e15848a386e514fa202a2e7c4cf14b914f629e816d0ba616b42e7453d8db616b453e85d3148e05b42e9853c8db71b6c0b685d9037a174c2d685a70ac2014431a87690dde1d642648a7d0e520f4c381472994c63f1439e470394363f144fe46e38a9616a42d38567097a1a1439c858c8db705b40de85d30b5a0fc40ff8a7d0dc510662308ef282e305c40b685d30b5a10642e7ca7d0b9d11b61e989e4883306f40b885ad14fa0e243b38647221e3f721c4c16d0bb218d42b08a3b07a6275a0b8c3890ade05b42ec81bd0b7a16b402883f108da05c422689210eba1d6c3aa8fcf0e2e1b3c37b86ef1df211ac53887590bf218d406384d109a6046c2b08a7d0db60f9c20c906d0dc91b6e2ec86350ac228f441a870288db05b4028844f0ba616b453e816d00a20fc40de85bd08da18f6523853d87a62782236c5d90ac218d43b4876d0d9e1bbc3258a710eb217e478184d109a620b451b83d314cd0e260b681bd0ba618f4236805107e21ca455d853d0642112c57883890db63c0a394c16d08da01441f8863d0bb2) (ReplayFast.packedGroup 6 0xafe262860c8487011c0258242826704cc61a83d5057e0a34240848506d60afc16d813305ca31cc291852b08fe1204457823b04ae20d427f447b852a2f5a1eac3d50ffa200409985b70b5211ec41f825b050a12342d785a90c1a183c09686da891b0f5441c883f026616dc2d4828508f6096412d82fd144e12342c3898906e22144505448d8a4614742c48b3b10cd11ee1ea8133106a1c021eac2bf05b61204242847b03a60f544af447b82660afc16d85af0a4614ac28e85a9047622bc306858b0e010afe15f89a908f6123416c82bf135211ec24682c9026616bc2d4860d0902287423f8a15145214ec2e28a0b0bb61c7432389f1089a189a2edc4c513c61cdc4ff448d8b5e16a4099860d0c1e0dc4400847f0b6e1474240862d061604c42ed848d0a05176e291851d0b1e036c833447b93520afc09985230b6e14742d4847b0e02162c2c7874d091b07dc140447b89020afc50e847f142a289c264869918a60bc415f8a271352148c28e89210b1e22bc3a681d503ee176c164847f142a17042408a1d099204cc6168c35182a30946048c6d018a046c16c8a290a763e6c3ae8717091a0d5423d45db8592120415f8a1d0bb611fc50a85c1099210742fa87490c8e3e6c16c8a2893530afc4d48839826616bc2db847f090a16a44d7860d03f620e24d7c5a908fe04cc2db84850e02096441cc1bb05011c062408a1d08fe285441c8a26857f1c0415f89a985de314a41ac5af08fe12042d488350c1922d6240848503da073a196c32d17ed0afe15f82e905ca22d24a3c5350a762db245ac5230a5608ec4578c5085cb04cc2d7851d0b52131434e860d05c90afe15f88b5137211fc4d4853b0b8a1c0416488e113421154169897104c2080c8d448b585b21c02457c481090a07c40e747018e0230dc457819117b122be0998c2f0b6e12042d4829118363bdc1404701857e16a428e8701059e0b2c31689508e031c044d789708e0316a42db851d1f66242431689468cb3148c2958658865b1c045f942bf857e0b9c45742bf865a1204242822303a60afc61248af8a563f52196c32d04c2120423f88b50592244435f8f390ec61d844078b69115e26b628e9010916b04cc45a88cba1de0c2a45ac5a9026616dc41f8280915f3e6c5be436b83a63092196c481090a088c0e98c250b5e16a409984c50c1a088c24088cb01ee22ba15fc73d038225c2099c36b18e60dac291851d135a07e419682bf02660dac29185b708fe147424085a90556455c172858904b60db47ba88b5115526b62c582ab05c90cb61b58c7314760cb417682f906d6256c4d683d5984a0f5462949ad88fe12044d689b3098e26a215fc36b0b5e16a430582bf1489232e5bd8a27038226da196c5230a560be4176823a857f121423f836b0a3a148c2c58259037616dc4ad852b05e60afc2d485890b5e182c60a8c73119622bc625821b1746281c154832d0a0929161728c72908729145ff42e5908611fc24082b505ca2dda527ca4f06ba0d6c6304a4f98c631a23a5c47f09061d2a522cbf30942301a4ebc9d718e528ee24084852129289624084830681287e50f8b0f08b62d8a50fc455089e2cb2503ca5116e127b662a848b182122be23f8481115e2c624ebcc250942317a4d7c52b0b6e11fc24285a9135d274e40088b703821f324d7d045058914166398c57091630521eac22518590dae155848108fe13fc0fe874d0a0a25dc8c3837106ca0d242b7836b090a073c291852b0b6e14742c7826b05fe0bcc42882bf07aa269e4a38951059e24224a3c2cb05a22a2a1eacbe517f2310461e8c0d183630ec08e80c70086075c02f8f830dd20edc1ea8bb30dae251a4d2d0c3014524ee49d899d82b2051c5de498f83fa1d324c4c1fb0b3d232e23f8481119625024bbc5230a3a0be42c7495b8a4614747bc495580ee0f5c052436b88fe12040fe836a928f2e5c61c838718790dae1b5850490bb21745e8494583e2073249dce01177d24d6240848504b2095c0e649218a4614742c5490d9816122c60e48cb929e13244a248b5916e132446548af96421324595487b90f62fc2454c90d0919154e2a9855715d9229660a8c2d042e2e8a444c1f106fd210e2408843099e131c5bd484388fe120485e8b70908315c4616483f88fe121488643af875e0cc241cc4c90d3120d630783710ec920c62d7847f090216a427f81f10c1e20b61b8850290170db41f047458e8a15e23a6c36f0b3d1d1e29085270b151d160288b0e8e531ca46e1815519511ca60a5816119391bee37d8d4d02c2322a37dc15d0df51c0e02885788df7059c65446f59c6a3bbc2348eea8de338740b08cc08dcf00dc01d8e4b23023a4a36ec46708ca3ba236dc4fb09fa01fa36cc5610e891b36032806908651b2e27391388d4b00ec8634689908620fc015468795060b44481464d901e1cf22cac04d21690b5613289a6856b0ad454086871702251c59f85e315de16542b082c905aa10d45bf45958c9a2ae415a8a81027e2e043438f150586287c5bf89af1fea1652343c579089e2c8a326c9470af22e045778b3f0ac23d6c2f1864d0db10ad65c0861b0af22cfc2f18b23086240741f3868916fe3fd42268c6b0d0e3bbc3b4876708821cfc3238df1056a410a344cb23167e15e4344845f15721a1c3b6864b11522bba344c5791646113c59f901d0862))) (q (ReplayFast.packedGroup 6 0x333c77083871dd9215e7818f0f0db121361e9877a90730b6435c47a18a6a189223dc86f08f600e401d82ab01da0b6446787a108b6150c42686e71182224c45088808dcf095c1c28ab30dcd11ee7fb847a8d2b37c434a8d6c8fd30cdc79b4765902203dc3f6474b8fee03dc40c46e98bb603dc36ac80d06fe20622edc7e506fe1fda2e8c53b0a861e3223dc7fd10de232407b881e86ff17447ce40cf819e4572196c02f007e2d4a0e2c0bd21d5017607290c080b3016402e90fb016a028c29183f6830f0dc4306843080bb1ba402c80b5030e437c2db847f090a16a402e81c5221a0bf414041878dd201640c3805d05fe071669a8baf017a30a20c3c059016a437a02ec037090a120c41c40599746016406080b7175e0cc40bf8bf480b3176c3b2842d174602dc198805f063611fc240868f065a016445a82ff17aa2ea46018c0717e6210c5ff829508222fec59b887b030e09dc49d4059865a2e8c05b833100b20dfc17f8ba880b30cb42ed868f0eca10b4198805900ba016c02f847b05fe300c5f9884317fe0c3c208833d21ce1b5400581c488f70cb419882ff17a90cb62ed876506620cb445a85af0d1e16a4308842d107e219c23f8481142228644fd874b135d0cb645a832d08f62f7c1488c2488f722d417b847a8bb7176c5d147659746030c6328ba3018202dc374876502fe2eba3b2c6e9174602dc21682ff0eca1a3c45a88570fd22ee45da84a11759215e2db83108ecb1a3c1b685b7116a0bfc3b283110fd3011c098836d1f0a248482a476580be11fc2408ba717722eb45d882910fd628343f4848b1f0a07cc5d546e9866230222edc0c318c90cc602e805f017e02e419885db18562e1c347837f17422e4c2168b99061e12843748b8b03122e34071876510ae0cf433d887090af10b45cc8411173a0db483747658bb602fc3748b8b00ba30ac05c8b8706620dfc5c9868f174210b45cc84a10eca017c1878047016a16dc2d48b8910ae10445ce836d1eee20fc1424857a1ca1c923b2c05f08fe120401d889709162e42374c5db017e02e40c78b868bb7176c05c8bbb03121ba23a5c05f063627b4250890c8dd3022429485b51a52111a347c36f0ec90f3e1878338875f1a3c0804331818a30b2074c3510511017e62b910718ae11fc24190dd00bd02ae78d909a80bf017c0ea80e908fe12140dd8a3b1091017e0748c57075e02ac23f848300be0cc4611812b14d62e72198c05f18ae0ebc23f848317960cc41d18a511739017e02f8c5708fe120c1e7833118ae0ebc3a580ab08d20e8c5288b9a879f02ac02f846901d2315c1d7874b08fe120c5cf8c23025629740a38b9a80bf315c23f848313120ebc62b874b149e03a4457805f01560f3c3748ba3028e215c5e38dd917cd215e3a58857025641345f7485797922ef41db818917491ba644f8c56879f0ebc62b847f090629446118ba280bf24d4055811d0536315c3a5847f0906215c198807b074630ac4f8805f0dd20f3c5cd814702b229724f8c031006600bc4f88b88926b28ec51248af915e315a074cc57075e11fc24180e9126a308c5d0493598ae0ebc07485af0b521844055874b08fe120c19883a3173a2e6c5ca85f308d215e2074c9350156315c0ac8147179e03a45f649358156315c49a8159028e2f040748be2926b24d405585af0b52184462b8a5114ce2f2c42b807b14d741340a38bea94cf17cc2bc4a5d979241345f449358156315c1d7874b126a2e7c528c159015524d60558c57075e1d2c42b807b209a051c84f43af98ae24d41d749f1972209dc5ca43af98ae11fc241851d14a214a41d745db818e03144f885db1851294662b85b510ae14a422380771f5d2916633815d179528960228043183d189e3138c5a940f046c61949f1818e2eda264cb0709922c124d7cc6917ba317223dcc1908f630c24c4c383066102ae0558989181126a60fe8f2c931305fc5dd47498e9215e2490c0471ee91d9623f84810b0e1d92313cc6708222f6a265c2cd0c4d02ae62b85290b6a248405589890995227e23f84831845132e5f0803f0b5e11fc24185a9171e00bc49d8155016e054c8838c0517f2300c3a588af04ea3cbc6008bff066243745fb8611076e0e0c603811f0be6227a055c92118ae11fc24189a91ec6441c3a588af099602ac86e89af13e2312c0a98ba293e316bc2d4827505fa183c43382b5108331cc4208c648157315c055803d0b5e16d42db85a902f60264034885689972e3405b802f18ae3d8c3a58be9007e02ac5f383b70996215c62b803d0b5e16d42db85a900d205ec04c44cb97ce1d2c5f4910717d60d6423f848109060cc486e909307062fb45e9811308222b3c2658ad0935f148c28e85889353315c49085290b6a26264c483a3088d262623f8483066122a62e2853b115124d61b3885682cf2efc6028167171d24860bc8c08915f0d7c512489f88fe12045748ae30997131c26586e481d303a442b888980f603ea3d2c2950f4920e60239008906b04b4418c36d08711d2623f8481113d13e628e84f88e030e7c87d44f98b5218aa216c481090613e2214c42907e210b21bfc1ed046a0dfa34ec47f090a09aa2edc0891f6112360ed829103850b96291851d126a0b94444858a85cb0b9428e869d22ee0f560f8874c85cb16bc2d48a3b05c90dae2d785a910621832172c8af0c19) (q (ReplayFast.packedGroup 6 0xb641d880ed05360bac2ec81430fda176c3bd85c10a66133c125907282870054008800f05c60f4c408877f02861b52175c24d0762109c00885630f2e1fc41c78814849b0bac1268015005a01ac01d806f04ba38fa175c00f002a22ec1758010849b003c00a88bb00220934175c24b0f3509360078011006e0bac65c879b0402086c126801085d701ac00a802d00de097216bc03b007a0cac24d8531222d00568c380150592003c01c803b01ca03b479087f7055620641e988c4802b461c0088015040209362b1800f07621fdc87b8818802b003c8c3879a8023003c01687c7230e0044016800f0f8e1f042aa8775049a0b5c00a424d805a1dd43e085550022039401c803b1e4200563d187430f510046072800f005a1f1c01c803b05923c843d187a907a6109c3e1400f80220bac00783b10642005428c824b049a1f3a00ac32107620044175802d002a1ea2190c3b100220bac007802d06421ecc3d487a305be464a190c3b1001e14d419082190f9d0c8600882eb001e15541718f290efe0f4c1c6879685d716f42e385c50b9e216a126c011001e14d42aa8037007a3d44171876b1fbe1c9c224911b0aed00461d88010843b171c8c94011801e00b410e87af0f661ea427087551df2004210ec00f043a201c7d087cf0b8e0e2210ec00f0a6a0866167806185c211ea008c5110f45003e10e824d070600b400783b1002210843ba40158a7e1e8a008c24d0706003c1d885410ac600443c6880d04020b3422b4011849a0e0c00783b104320b442e285191f361d5477c8f510f9d003e0308011001e0054175424d849a0c843c444998ace1b2a10ec24d10c5086601683b1043a0b2410c85d10eea1c8423dc2050ba9087601c803b01da1dec155821c86430934190445785c214f2210c7bb0f521e8c2e2853e87770b3429e432181ca00b43d988250b9e216c2e283b10a32201a126c24d0642108430e83850a9600f47c885c7005a1e8c3f287d507761dea210c02d0f461fc42b185d908423c0417083b10f9d10863f88037007a1d9c3b686470c9613843ea854b06fa1c0c1f8872b0c8a0eb2190c7ed049b093419082b507a60ec44084321805a09343e08f510ece191c27089e906410e3601c803b1b690936016824d071a1f0c1e987a9076300e401d80e505a63c821c6c06f005a004c0e585c70c3a00f47c88dc90f761ef429d83850a42152c3d7877508ae14fc7a787a905b63f52126cf510ece191c270838d0c3a0e147cc824c871b3d443b38647043a150c8358702849b152c3c2421d81ca00e401d879707a60864790877e84330b4c3bf40ef9eae1aec8d2402d843203bc22d821901de171c23d802d234a1d5477c838d043203bc2e3847b005a46943aa8ef91e8100b601683b10ef500b601d802d055600e407682c91fee03bc10c85c708f61794126821d0efd093607782190b8e11ec29f824c8763086430e802d0fda1cac373438d8ea61f7a190c89b105217342e7424d84321874077802d01ca1b847fb82ab071a16cc4088f99070a1d74306854b0e2e131424c880284333fdc0168219084e206210cc21907621fda10cc6b9049a11ec16f802d05920c848818f390ede1544210837f113608647a688968aa30b2423d91030d7a09842f280ef0c3211dc2e4873f07ce0ec443f447d81ca3f421d8c42700590c86126847b01de00b43cd86e90f2611f410c84c50f1e156c34f871109320ec2126c71301de00b4126879b0dd2172c31685510f0a0c843c2856f00d600f4038878b07c60f2476e424d88f6093428846b9805a00e401d86b88e2711ec2aa82c905b21d0c3cd46e98f360dfc3c6469f88f60b7c2f2907a8a7f179429f45cf807600f42a7849c88bf15542ba4427807200ec41c4421807a228c7c888ba871b00b401e869f1f223fdc408431185a21d0a10cc4e708f903be23d87dd043203ba126c38d08f508663b38f070fba11ec43591990f1103be2f286350ac220ca016c47b08be220410c85cf08f6117c0168ff70f9e40d43aa8ef90db21f62016c02d04320b442e7402d88f6186410c845f0bb200b423b83d30b7e3e6c3ad824d06221cfc1f380ee86230a6c12f8310849b117c016821908f63e6c3ad86ef07a6447c077cff7101100b6374875b0dde1d7439382190b9e150c23d845f0b7e176401d803d01ca3fdc389905f0936151c26285f70bea00b44038421101100b608f802d07a61f743b887ed084e15542ba824d01dd1c4e42d87e501ee2032374c21908be16fc2e7854305a2188234fcff71019173e7fb877f08f6213422fc7970432150c3f882d108f6179410c88650b8e164c2b0884487631ba43c242198e960dfc10c8037007a173c413855106fa117c1d845cf88f61a7c16c87130b8200e401d80ed0b9e461c7fb87648e273c3441245cf8536173a374c55108be00dc01e837d07611a7e786882a843311ec01c803b0e96224c374832104321e5c3f88ff705b2205407682df059600dc01d803d1c823aa465e82f30d3d086644982190ef603dc7fb877e8433224c23d871306420dfc01b803d00de01c48c382d90a0e08643f6471391260c841bf847b006e00f4037807101ee3fdc8c382d91022141c10cc555099e1c4c66382191d6d1ba63a5889306fe22747fb86e8912711ec43288818fba0f4c435cff7100d1d2e43588c51fee1d2a437c037007a) (ReplayFast.packedGroup 6 0x73a36dc5e50bc2178c4fb46d588d237ba365c2dd05c227522eac5d512111b0e0a681471a911ae614882408d5735346a1814719151a7e6f7869b828a35aa349ce191d4a11a475145cb8e0a11ba0f8c04b03e201fa281c2ab0b9618b428e82af230e19fc34d82830d264014309826b03ee140c01288888d3716cc133826b14f51a4e33f90a5025a00940dd807d086519fe15587b501da0174800464f82be3272324ce37199e051c6fa464580ee01f412e407180e228cc534407180e228bc1e28a2a8c5f376c6f785711be91886310862f066e27cc16f8b348c5f276c16f8ade8c43280c16f8b568487148428d82428bab235417188e285170a2c2ea461d806a00cc0178caa8bf717ec5378a0b05ba26822fdc5fb12ce0b8c4de45fb85c20b7c4ab45db80fa01e421945d591ee0b74470428b85c20b7c46940158baa005416d89410bb60ba447788db0bca0f4c130828b209224f416485cb0c5e1124498891b0bf6249a2edc93f1282005447782e911b608142b1918e870b067c0d0800e802b23bc4a091a111fe246c00a893f0b8e0b3c28440158bb6172c4778941234223fc16f861d05920e1478f80148c3b468447f894111de0b7c16c8eb28bb723bc4a0893d07a617561e888fe8ba311c43ab86248abf0b9c79844a78abe129a2d2c44b125907f60fb81fd050906c60d882848ae7156c21a424f94120b7c5364001842a02ec0ef8229049e00045a544298502099c0e543af82260d3c2088428853f155c1e28572815b113c381400783d20a7a002c1d90b4a19840568005000e0eba083c28f020d173e18181f30501138e2f684e30b9a18322e1c3610d55152684385490bda139c7c382f914f516f608f90a88b3712bc77b457388d61c2c2b945998342067c03f4595849644920b7c0a70152007c80c406f85a601bc16c82c902de205c3cc88cd0ab61d0c3fa416f8b2a1df43cf816f0ab643dc3bc42b78a6a40ac3a9416f805e00c428686250eaa1d7c77c867f0f3e3d3415b816e8b2b16542898203103a178421a45958a8600bc01986250d3608822acc0d504b913a617184e880df2214037844f10bd01be43b885f107622cc01a8031083e01bc87986ec8aa3044414784cb219a3c8a2a3c1d103a601f40148340801f003c36d453d801e165209ec00f02790836007820c8a67003c6b14097801e025a25cc00f097102660078098825f003c0974519801e3dd2136c00f04d9141e0078f0a8057003c015407f801e01fa274c1c109d1085e66082171c85130e26182e305c2270a275c5c50ea113a61f58f4b0a29134e0e88fef03e2184a1fec3fd09a51386007836d1ed5132e088810088eb149c23a4315862a2f12117c051045d06de02181b6881b171420641bd81ca06f20e2c03f03890f3e2a184ca853b0b7414e423586960f3a067c235019d125e0eb90ec88f702e485044578aaa2902041c0b70105109e0728fea884303947f1428181ca0a02143c0e5050d0a0e0728282825704ac0968612836f06940db440d8c2e465a202c5c311210ec60729082871f00d4361438d889a3f621c4c00f06e207ec7c2438582a6057c0b28deb1c3e44246b24015802a33121bfc11d023617e218ac00f0ad23bdc2f68f2501ca125a142c0e5050900de2a584991b9212047c3908b006e1ce418a8584867313ac79a42ad801e0ab2195ccbb199e17cc66540098cc61b4c057800906710c8e01780c30ca10bae1a98035018e046c32742d7825a435a15fcecd1a420edc768405d825a017215dc2a3219a041a116c45d08a62d8a0d5cd6102b233020b6c3550645055601990208207044c081407187920f0c51f406f881a1664202406d8a8e13c4871406b851e426a01eced119860e1c765403b835606ea01bc54b0ace0f5c2748588802b409c895830680270bf417f8e96801f003c3fe8013002a0b3c1754013802a004c1758f9b0eaa2b9c4bf822c805b05b415c40158762003c40f401387620394016806b006e004c01d803d00de00543d4880d20be173c24d854703961f3c401877f04ba2044125806d102a138c39e809d038232ba036c3b1005a00543d4803d101a1dfc01d905f0a8e2044125855901ca126c26285cf05d616fc7d09046802b08b4175803b007a0dfc036905f0f1a0b343f2897f0d7e3ce4393876100e2227400a889b0ab2092c15f4071a15e0baa036c22d05d60394036878d0b9e1dec3c280710f2e0b3c4bf8f691df901c63bd8261007600f4072849b098a0ec41758617005a0e34271864880db0dfc116820505d60b3403686e104be01c42ac824b057e1ccc78386470d260aec3128155043d0afe37085b30556039415f857480e30bac166822d00e20b744bf90131e721d84310832b10b501b617582cd045a0e14399806d00e20b744bf8f390ec218842df832b113901c63f285470fd901b6072800f00da01ac03780710ab2092c16b88aa870b0bac783864712fe18842df87f086ff0bac01d803d0a62417c2e8432b807600f4072849b098a417c2a382eb0b3616fc48882b50d7e138c3b187ed101e22b2190ccd31a9e08ac6ab4015802a0e12175c015001e233a126c52d075908b6007802d0f95050e7408cb9043638fa01cc20504590056007842711920dfc453806b00de01c48c38f0d0a0e0f8c460882f099e21ba008c1c107d5003e12680150022158c00780390076))))) (q (q (q (ReplayFast.packedGroup 6 0x339a388cced044e372a107c78b1aa6089c66b40f394122d54388899e805703cc107802b058d2496030898486a30d441ab834b1a5516361b8836d0b190af649b8b63057a29b43a18a08924304b48a8488586e20db42c8454186d222121fccf3907f111462a084510782174248dc3910b1d243622d8f9909d6005247fc53b002923be38d8a22919f13c46f4800e918323046ae43c3919e0f0c1e28a9291b70a3c6ae48d38a6a3cfc3d048cf87920f0a466cf11044a08a4684470b869a1c2a464cd65198a05346f548c5861e0d2c19e48c182b232ea40cce25046a38aa35cc6b9028a35ec6f08cf51032374245dc4410d55002639280090ced209e4138d5a9167092c48448af8b7e411a1fec55507f922767f7889c820f043c08345958a72165218ac04b0629004e17b8012911b0434831437b81a62232082c10d02090c9e1bd8326915b16c402e40038066000a070c03101c10f0e56f83c3156115c62b88ed2845f15e411787449157062c18448a79d06365c1478e788a8f12c42a348a39c26340405d800491430a3c1468d9286a3349c1a88d24886f0dc42fe8436913f45c410644c38986227c54482dd144d227e26189b6913b2f140e9826784ce0a0244dd04b02d50e861d08408897312e460347318e6215da44bccd918fa053467946cb88a611544ba86cb146d1ca63948e35199a051c6f9488d911a418243fc2ab061521de43b887f1a9921de0ae8876910302f40648d1090c72204431489380460cba437c0c101863a3a0d5c1ab1c391ea64378e6e8f1f1e3c3d4480b942e202a448c15f02b6322a444c35706a23b6a442c36d075522066db8e7105223a8a183c18b060d21fe0b18d6090ef05a470e486f852236ca37dc6fb229d209e0ac8cb8800b384c68088271b1600147054865a0960c22413ce191b160a44705471390ca1c4c6b7814b1a85207e0d681ca8f5f05140ad8de68d371ebc74a45b58d4618bc34d8145104d02662d485b70b6a02623c7c0c50f1d200e389881f10052196389814502ba37ca389c7131b851aae35588651f1d21ae0a6814f19812196355814502b232723d7ce5509423a322b8c5711db11e663d7879890c73a3c7388ea31b6e34bc05d81110009217e14a82911d41216e6d68d95051a367a426c2ab0501211601a80331c8920ee71a88039d8e05246f947bb90061eec70d48399972333c2b88cc89067039413a860c905f3bac74985711de120ae281846090531494223472d8df61cb2413cd5b0ae235c234fc69f1c6120964118e128e5b1cb471a469b8c5e1a6c35144ef89de01fa411cd5b028a376a351c6a31c25207e0ae8163029634f240ecfdb072d201e0888818849b08fc073824c8f131e240ca48039006201c65f81471bc9200e0a48163100506be77b81af050914a614790a88423147429483a8807700ec141402b842200aa01dc03b01d9206614880048f2701043c9481780d2019421b481584ce0a12408c045008236123bcc7790086194a396c72d1a82051c644480d80fa4172404c93b171e26745c481451719201e0b0814b1929200e0af8c9a8f77329c0a98dc08b3b07a4256c11b095911ce23980a482d7200c3dd859d190205ac6a548039006057c0ad81631911200e6af815d02c2320a2cec1690b3a329a3ddcca10b3a351a08bc7bb022d1ff61b183448aa715542a947f794120f144f047f59b323a5c14a8e568fb71f841e287da8fe3265465b8b668fdb00c401a802f190d1e4e0228792822f045c69b81111a891f9602280411b5d1f7e0ea81d10ef11f761b184388fb31f6474f8dab052239a23ecc7d91b360a346c847d9851e0a5472c41b79c4233f46c38dbf1c5e37f47138e07010e038c245830f036d134629084d08087010402147af818a1eba3ccc7990f5d1eee08a87ba8f3303243cc47d58faa3a1c1a58e8a8fab0d5c1a88e84808701140218d8e8f8701043e147cf809607b403f47cb87920f1441147c78a42082487447c3807e337a3c6c1e90f19045e08b8115021a35fa3e0c04b00fd1ef63de8eed06a23b8a3dec35b069a3b9a0fcc1f303f203b23d4c7a919ee02dc64f474b8e961ef406180bd18e91ef665280b719f91d2e05f80c7017231ea35cc74b0d711eee08d810f1a711ece76b84671da51ebe70790371a191ea605f80b918ed1e8e1b884388f3f119c747479b8db63c023ccc0bb19f91e5e00f81088f2700fc671478f8176030463a410581be0412074c04501d11e361ae90968f1708941148cd08f13049c084455181c61542005c00b09191e162e68f1c8eff04c486b477b8042436a2e7c2a70b9d199e28e8529075908d61db86070cce08d23bcc7790ef6079c0ec8e5a8ef71de472781dd1ced1de60ed81e903ca394a3bace5d03b239e23b8d12b0146153c85c476f8a7a0dc47e4476583da072a035c10d051e01ac3b0d0cd05411d5e15a83c9078a2a3a002c22700091d4668883b71d191d2e66d83b71ad1085e0f081e51c7d050e0a18fad042d1ae66ae8cdb1a8634ec6aa81110d711ce624c873c8e570aac18247219c6a05ac65447139c6a05446a643bb84060eea25ecae71df2098416f84bc8bbf150c2ef47119ffa3d42385c3b70c0e199c19d4703809a0d944d446e9873643ea24ac4951e491b9e09884328a070b6428146e1883e24943a945d59a7e36f40ac8c9685170a2c2ea41af835e) (q (ReplayFast.packedGroup 6 0x95c156451f859e14d431444e98026110427442ad8612221415644e9a18a285c7d786fa894733042518ec688bb17543618ca3028a321222bc8770faa3b1a21fc90d09d62c12204cbc51c850ff63d087551df20ff459a8a6f14161cec58743fd9e7a42342f189f2874b18bc35181471071004e21882ab0302004a073ccc51d060304073436b8176201a161c51f0a4a162215fc0e5050608b62d9860c830f2d745988b5b15b629a4584861f1e8d03ce2d585b10c19004e01e801281cf3a0c6d68d231d42201c736402b81ce3d52009c431005605e40bd86e70bb61dfc1b1837101e60afc2818303034205fc0bd85b3134617ec0c3856f098e3ac40098d171d5a3aa47558da103d2044405e8035076e1d020c3c25d060503ce1b883630a060b0c26382bf0bda3acc74e8da91d7a0a3c31089bc805700ac01ec36d0dcd00ae21882fd02fe00ac07385db034200f48bb823906d610242b5877b039d00f6015803d08620bf40bf80e70a0611841be877f155100ae218817910e2068401e843d087e03cc22482fd02f60e9411683fd06e60bf4164802b0bf6061c2b88e8287fb16bc2f6856d103a02a21d2c59109ce13a41c2422d845a0e92015c60d0dce1b342d68f9f00550e9615f837386e21b9a15fc0e50c1908b62d985ed09d21b9c7cf802b0bf62322079c03d08920bf4164906105ae039413e86e70862285c00f83710b2220cc24d850305a6175c2f68461014617ec21f83ad0a62061c22b80f3166a282c5878b630e7629ba079cf010ece191c31280f2830f2cc45ad8a69140a1cec584403d807a0bf40bf82390096039c0bc889f045a14940c3422d8472012c0738829113d00f61d282bf05ae0bf416481791ec6017445685b3088e147c1b9852d12620b1c21885a70c56175c1d5803d0bfa1e1411685fb22923c043b586f1128217141fe845d155900f62fe8591075617f44178b5d13362ab450282e300791ee676b8dbb1d4e3a4c2a88df2857f0e9417e887102f205fc373832906c60dc4442882f15b60afc4cd44e9910e21cc3f08895106e13a43dc48718a0610c21d2c17901a63d8c1d290f5030f16c40c343a58a3e14941be912c830f43d42d581870dcd0afe15f889704520e92436cac5084a2b52120c0b704811eee71983fb1be11c660ed81e51ca91bfe02f831b0ccd1b5636a842513bd1b564368b288d032b242118ac4885f10bc34046bd94aa108c5254681952a1094553467d8daa370a302c6051be113ce27a84f300fd06a60d4910c8c0b3b140a78d6c8bff06b4118821289a318142ff85ba885f108c20f8a9e812310fc048852e87f7051c66543af8b0a0f6a183c28f099504e609c8485090604f47b141399f7204e2136d1490c6905ae281822e827305ac18384d104da04e436b87ba8273131c70d8ec3023a379468e80b9033a1a0432e847b044604e40c885fb1d5d04e66f28e1b1a3a02e408e819d0d02197423d86830dfe19f43388087188a310c6d380e3075e040443881391d7609844bf85eb081e3f0c35e822f1d6a1cfc2f883fb085d13460c4830702d625d40c58185098e3b0c70d8da71a3a3abc08e80b9033a1a04341865d0dfe0ebc75d85fb0446267488c904b223a3f0c2689129047d131e26382d1059e23f2263c937059629b2183c30702d6116478c826d098e08ba378ca6d155e267c38c8b4e898f16c48004307860e1c8437844a382c23872116c22d156103ce0798b62860f412c18340f396b62d5407984c7169d11662518aaf08b22c324c5c11313150e8606b83a09317047c6bf4983806a00cc6fd40c5818a384467f8e171b12201c70449558236043c6ce43a1874243ea37ac9b1059e27044b582e3150905ae0b586dc89b70084135416b8dea05ac26d84470b5616c440190c1127f01ec03983e087ef0fdc05146f58dba447437a87218e42057c0b18ccc8fab21dc71a815b1add1e3625a856c8dc71b8c15a44db86fa0f6a1f7c455089e2c921c5c07707150f6636d863487830f0c1e040c587b2031405c8d0e87b3384405d8cfe86f3047c3c6435193fa107c4f7423d82223622106c7d5044e0d42103c207084a107c4c942079316108c4c1416b92ea1b7426d837d0a960f641eb816b1e32083410382ad10a908362b4820c840f136c1eb816b1e323dc41f785b10b720f642a5916f100603ec13d8079040e26545e28379127a1eec50f8455015a08f249ec0a307360084874416b89b6062c18283d91bb23ebc0b544db89b621fc155893c8d6f40042d98f1289b724fc4d4916f131a03ec00f84db0d6e443c3dd44db92aa136a4d4c93f209a263687d816a847b2b2c11e898c91ff150c47f49a18a5e42e420a423d960227bc2748b1e8393072411e49958b0e0c2a4bdc6351eca15842b1897a8d6f1eec35b8994933b32fc0418d1c8d6f114c51b86b7157d17de2df901a8b8317042fb4995845a2b0a4c4cc7118da119460449858bc617944f94975827e09b242bc44b084a215a18fc31f1606108c20f8b2a92770f0c5ae46f592763b1a36ec6dd0de9250622e8aaa927f01ec735493d8b0e184a36ec6dd1c66118c71848cf89f6233a49dcec508ca3872492c57900a21d1454b8a4d124a2c32371c6e3164d24d61e980f7164d24c628f85250b1d1be64dc86f91515249e1c9858e8f172d4453283d314010f0655e83c115e51c4638882250452) (ReplayFast.packedGroup 6 0x152c8a2488f886204e2361c0d707ee43ea1f2ccf5028e31fa11ec6c312aa08f470b420987ca0822317cc0317d6051c5ce4225844a18ba0eec1dd01d121de0f081e91c9921ce01880351acd193e14a8e5c87cb193c1f28dc28c9f0524327482f9c3220bc6f048399c3220be0a38cba82d31854825883882a30544417815702d2350a0a8cde71ac2054476348399182386230ac6151c311fd67f381aa8e871d0c3fa8da10522397a3d7c7af029e370a0d5c1ab112232a40b28d4c906f3b0466481531bdd20ce0a48d42905f35bc6f9814f1d8d1fde3fb8e8e905322cc4b8481d88d245e46f8415d9ab6384c0ae8e929033370c40c8d008ccb34043328e0a84bf097c4b0480b88821bea403d1770fd11fde7468d111d1208d46ed43398672072a3f8c5211f2511c6732836b1d01039e23880e68fd3163c2c8856723090ce619c81d28fc336ec7398ea71d260dac69947d59af6051c64840058f32045c41280050d3d1d0e3fa828f051a3632365c4b1128917ee36585fa881b10344dc47419fb63dca333c28f0be6434a238c5fb0e8211c2112c2250ccd1d06382874309863be42df87408f13077c0f281d91c711dfe23481491bad1dee361819901891bf60f286fc83af37dc6ff81d71bf11d0e38387050c8e3be431187419efe11b437c8f5112dd0aee08882ba8e7733ec6c08e0d1c060dac70a42bb851e0aea37fc05116111bf60ec8d508de31bc471683551c411bc61ac83531c451b6663c8cd502b233e2361c11d13150ea61e283a914911ae63ed87ee849b0ecc12646818d0239fa277c041007e3382276c4ed09dd1a8e6bb8cef1bba37541b58dcc8c7b3a646d18e7d0c7a3462340ce9b1b4a346c1b58e6281d71bfc07546678452341a0f7c1ef0ca918f61b58e6087830f0449d417182e22c92317ce511a1518ae06a881c8c5335746f0814d197518863fb8a20885f10bc04e89168c3f179c3f445fd8bfa2a341e48ad28bfb0f1455245df945a0f4c4e44419883e1a021fcc41914ad0b8617083f9122108ce1b08232875711541d545d58bb216fc07745cd869a1b922d5d1791c651036206896e8b4f24a44c88b410bbe297a2c9c5cd09ee3eea2a0c09d139513a62f184e88a632df40088a288a3f16fc8d24317862e4322287c90f07a62392274c5d90bca27ea07ac0f51dad136e11290228413387466081471bcd072610481c889231fc46ac446d9f021be222ec5c70b7e295221fc53b111d10662488b28881b25741e989b487571b6435d901e87532bdc20c8acc872b01fc28c833884bf26044be83d312a5093e2368afe830f18f457a416b859e14d479e806102831d9c3238140826f16cc307401387a205ac0098a6f14b629b4526845b098e459c80a401380262d8c50484c7126e1d0c2b08adc8027004c59a82cf026e282c13085eb0e8a2c3c50f83e70e7610342fd8b510ad2095c86540138026093c11782e9030d093e09b8013049e08bc12f9005045d097e12b85690556184c184817f1f69093e1678013124a061e1679005030e255c4cc855b0e8623620c3c2cf00c2168454b4137845e061c59a8a6f16ba04dc5ab8a0b04c2097a09bc18714de2d8c59a801307522d4423b8a0b04c217ac09b4187830e29a452d87530ece191c2638a6d087e1e820c3c187072a0eac2aa86350ece3c1c127850f1411093e1d585550a6a0b3c1278592872b004c1ca8a6914b629b43a987670c8e0ea45328fdd087f116c526439580260e545ad8a05059e14242e283a916990e564c286190026155431a876707520e545998a09169e098423b8b0d07ce405a1cac9850aaa0e5431a43a981ca17b47e94395859e1d9c3238f9b14020c4400a425f96c62c3c50f91330eb6147a09bcb0f0c2e171c1f38136849f171c4f387431231023e05480a307420e5c1ca854b011e0ea2009c0130861088609687dc836315047a440f59c3e3acc0a5815d02c237ac6b28cc504ea2192009c503049e2cd42748013083a2d8c50b8b0f143e171c1f3825f12720b4437e875d0eb61a5c367840701ea1cb4401809b0146023c1698b631272150c1688a6f0406111c15582210b7206c212fcb0f16c6171c50f8617087a2b7c12f90071271097e1f381330eb61d5437b80e5141617ac79b8335066e2d5c2f683810b762d4412f84770cad0ab62f582610e7d093e1e8824e84db13c40dd424f8a06004c274845d098e093c50b8f630d9a0ab415589850a6210fc2a5837d1e3209b42dc80f30e5a0a1427884db014510fe50b841d08b202a439682d700ba3e442f6843e8ae32f0c5fc445d88c2112450b86cd049e13a4009841d05560ab42fd857109e23e4416b839907460afc49782ef08b915c62638037130a10fc29842ad85d20ab2298c9790bf63c0221fc7690ece1bdc323843f16662b745aa83370ae10ff66b08e1d028a379a1d5c5e30bc22cba136c5db142e0b5c59d83a8849f093c27482c0849f140c26385311016452450b8187049e0b5c096904f0cce0eac02e84490bae09b43b386470f4229b45048743126d093e00984e90a06061c15584c70e2611241fe82e90612093c7d886d7003e1e221fec50307f9093e22e898504da1d9c32387a1049d0ff615e85fb07f915c65998cb1161914c627480130a61001635c80048adb3e947094531942e140c2308713025a03ec00f80a50e5114962d980f0855b))) (q (ReplayFast.packedGroup 6 0x1ac62940e780b20014291851d01ce034c17e902707ee163a073c2d9000a14ac28e805902f20e4415e82fd05e209d422485b7058e065c29182c905ca163c11d83bf02fe039a1c8c2fd0a4616dc28e82fb050a1a742c542bd800a01640bc8f628277148c28e83970b1504ce03480670b3d016600285b700b204cc17c83a080b3001423f8481027613fc02f803500b204cc17c82ef107e22d44248bdf18121a6461a8c530082043c1ab8528826704ec16c800505920af423f848109fe04cc4208c090d32319415a90690e9212444a184670bb215ca15ec00508fe120409d82d305b212141649055085a06ec0e7865908fe120427f805f063604cc34c850513ae0af42488ae107562d9215ec57912f21e2c21f82bc827700141d283910b6e04ec1ce83a1907e424c142413b800a0e441d285b7074220fc142813b032a1b5c3bd413b890a120c09e813b075f019407d43a592ee263c4ad43a1800a0e441cec5230a3a162c1848397931e163a1c8c0050a3a148c177858b0b1e1d3403c87a300ea0dbc16982d905920f740c5801307ee18bc1fc835084e7009483040cf8b4e2d0a002c005019e0bec17e82f105b20b241398449002605ec21880f506a3245c18f86d508321584274843484e700140bd82fb01c30bf417882d901c103d66f88db91daa3a942a88e9081c30ca43dc40cf82f2001204ac66d1119024e1db85cc800b03d4070800504e209d416c82c9012a0e44072843d0b7610c4184809304e6175c2248309105e424c0ca87bb019e1b2400986ff063e245c46483508127095c84981950a960ebc0494391812a0384002872904e71b5c1d0409581ea0384002827d04e209d404a80e505de09cc21e84310b760ba40c8819300260f041c8870107460e5c34983a7042e17bc34987d50cfa1e6402784b3095212d43de88a310c61de485484690cc21ea43038d3087230f941c8867d073a12bc8c2439d905e0e9432483fb05690e461c8839d0f1a14ba1e0c0e5087a16ec06e83af8ace17ba139c0f501c2001413983af00260f0436e80d7127e413a1e0c8ad1e310ebe070872884e70bbc07a80e1000a09d404a82d305b2152c13987290dae249c2b4819100261b7406b80a300420ce41fc87e0874f00d40198845130611a4723438b808a01043f2881108d236c21bcc57d0c7d03d6070800505b203d2139c12d0443221421c40f588c205bc39440e1800a09d404a80f5088203820d8c85b051e193a070c18b0612219411080130362038436e4221888a161444840f583160014169818904fa09d404a911901ea0c240278441030a111400983af0dba1d2c2f98921025a10e41e0875700e218743d1834907a609ca07ac2d9000a0b4c0c4827d04ea0254164911903160c2412b8441030a11141d780130e9622cc490812d0872088430e87a306921e4c13980f50e5e17ec13fc28f1b7509ce39788772152044408d8d8a81c324fc826400590161b5c1e38701000a0be4825912b1f620e9c1d18013009e05a434f8873086220747198d01017a03841bc81db1c6e09fc705400590160f1c38086d70716110400281950612049425f83a707460c2436b8195024a042400f80a3217e09ca25fc797014d00161e3844110161c04174819105da00141d188250c2a079436b804f0f32004c21880e0800b1c0436b80a9014e01dc03a802300420cfc0e5800487170f1c405849d07160e9c38086d701ca163c2b384bf032a0c242f78874897f0f1c405849d07160e9c380858f0ace45dc2c886d703220bb43f490590009127622083c790161c4c7d7911d11fa004a1c5c2d908c104665e288151f8103762a5891b0a5d02562908527012a42e436b811901ba11041c583a1a12606521c5cfdb00e60b4c1748213004a03ea08cc0951fb6149c290913d0742448c06e83a308820f1c25f811904e703941848273093a13cc1c585b489e7004c33e86ff0b5512fe2938521217214b416982e905da21b21e3c5270a420f1c89e44b781ca149206ec527012a0e847ed82d3217e225a04ac09501ba0bbc22086ab2126149c29080910329110e6758cf9028e31e2119c1e903b6078471e41ad84b6149c290851909e616241b3916881bb037448688bb0129037616982e90322064c0c582ed01ba10c400983e5035a207c1098079226903760c586aa812b1ca437d827104ea14b4293852105a6039404a8443002616ec45585ff0bde1bc436e80dd096e12fc7e182328de304b43ee87a3097d0fe650f8455089e0fe208cd0bf1fb5038634f867d103a353408c86f101c238ca436c9a110d9243613a8308882b1054436c81504251f5608d87d48d4f1acc35382508833106443646658cca384a47ed0bf0db917ce7758e3102c233221fdcfab0be60fea46cc05f0636446488e82108eeb074c7e089128e331c643ba477b974630240a38bee87cb15b441783e50ef6228a464c55508691b26364828f051a32346b981471af91b263648291196638140a38dca9183036412e47d58222047c6c446c99b06323c0a38d7487cb1f541f2836b1ba2051c65a41678d92059a390c0db1e2d128e39084a291670c242c286dc8cfb19f46f8485f9cda217c6d64833884617f23d7cec71d8a118c76043fd87fa1ebc4198d4c913f110422b480b90161aaa44bc6dd045d0f6e1cf83da8dff0ad457e86fe912b0d2c1aa8c589123) (q (ReplayFast.packedGroup 6 0x7248138273030205e47fc817b00263acc6d48cc11d3a3b14261828b051e108c2a043af839204c413983bb0f460eba1ddc2a705fe22142cc43af84e620348c380e5039216641b491690076118419e836d058643d2139c1c903020394155830304b20eac3068613057e1ed416b8f9104e606ea1d5c2ab060609641c284f1003606ec14086cd026d0e9e16782cb0f390e965e284288393024c1d282ab0316072418543a58e56024a1d0c5bf1f6d059e0b382b4873b1fd41fe439788f2081438a405180a215ea1bcc05106f1037602880dc80d70144035409380a2024a1c9c0510c55023e028808e86e70144268409180a202421b5c051099903c602880f086a301443b8434180a219fa19ec05111590176028805c86730144342427b80a209ea198c05108410c7e02890c08603014430042e580a21612170c05120c90b160288602857b01441c9428780a214ba133c0510b75094e29a88d6847715544694235861e0cf2119c5550ab62dd2117c2cf05a22412108c2d3084d07d654382cb129907268958208830b0b6c3cd416793d624d4529413b859e117209bc5ad026d04ce22083fc824b1d9419c411d8ac60b8206ac2b108d9031621285a480bf01ec02f40a78ad6072204cc89b1005017e03e876e80a7150c1dd40518132035402884f906510146053805f063611fc240848500a2019c025804d0266014c4218c07113206ec43d405380a20e44028806500d20264053843b024a08bc0c2846510b1014602880a70861014604c80a7090211fc02889890189014602880990971014604c80a700be0c6c23f8481090613fc09d838304220f5c347898f07aa0d044c4811d02ce15e40288b07158e317c187838f066e0cc40298c028277026427c898908b20352092c0a7026601340258049013212046378c2118b6189c17240d598e2026605385b708fe121404c80670032035483081bb000a0a1a04cc09901aa0bfc092826681ab0494220831e813326b409d8125013203541198181060609dc0fa42338276049404c80d5014e14ac2db8441058a10c428e85230b16029c42082b510ce09dc11d851d0a46162c29586d705ea08fc62586f518a504ee09280d5014e11fc240813b09fd059e11a8c1703ca306209dc0a7027643ba06ac1250132029c21880d5061609dc0b381f58e0208ea0b3c51d0a46162c23f884110a22d345ad893305a20af206ac0a708fe120427f813b0615026604c80d5014e148c28e81670b1a415a0b3c125014e11fc24084ff02ce16dc0fa40d5824a03520b3c5b7050d035622080d4824b029c00240998a3a148c0b3851d0882029c291847f090213fc2c7842d0e02026409241678b160c02092c233014e120423f84ff024a148c28e858f0e9a07dc0ea83d50ade017c01a8167144a30b445282528603029c02f831b10ba1a64053847f0902265c18041f583ea0a0a18fcc09189605245f74301814e11fc2408a30813316bc0bf817b013108be117805e857b017c606848b188d099e2db883f050100e63e488b100721fe211dc05f063611fc11d423583b60764613423386622fd40608b8e845f0fd41ff8bca83eb017c18d851d090a07d48744167912a017a08ec11d140e300a092d0992139029e09285b702ce0aac78985af0b52029c306838500324182053c167014e16bc2db847f090216a4119860c82cf029c092803d014e04942d785a902ce0dcc30641678a46049428e80a705fa163c24084831202121430490951082275c8344125814e0494096822f06da10ca092c167024a1c04117c22f0b5e16a47e8422f814e08bc0968371086508ce14081f7105908be05386090a4616dc23f851d090207f4142882d107e163a0ebc411046906de7bf846d1f15059e0b388d91ec5047608f811d17ed06165228c02824b110440440d58ae22f0c5f0814f177d029e2d790008127024c0358191000a029c1828fb1024a1e5a053c06b2126024c03581850322001440180a7073e152c0728301024a21d425b81090bde0a1c01283ed04d6244a053c093000a01ac0c88301024a12fa049c06b030a0014104406b863e0b04002831f014e01ac1cb80d50dae0d440ca851b01ca18b42be85670ad215fc224856f002622748958fb104b20bcc1c183a300460084218822f068e43a4349867d1f520e9c3ea8233029206dc7148cff017a024a062c57900a21322053c0c5072e01ac053839f0a960c7c00280e50552163c1fe85670bde4302062c39700d6029c18f801308620e7c2a58449000a03947ae830105b6064c174826703ae0dac15e80c486d7052435184690efe377c6788dcf06d635e20ebc6810c7a11a439d40a78026001418f806b204a065417490250ade0c2c87d80a7015216440108081217e19f47d48fc102920ff413b81d70cc90e5e18f80051006223c1c8c019075d099e5e282670ee9035606a862b01510d46020803f09de1f0c0a48cdc863f01ac045849d209a01cc05142e5894221e2163c3f10d790af615e831f122e1b54274863905a21aec81642bd8af201443a28b0d152e17da117c22f122e1b54168835080d70014104844100b3128c002c05902f601640358129000a039e069904e800b001402c806b04fa039c23f848109fe017c18d82fd04771414452801480d7001423f848101ce13fc02c82f10b6e0bec142883f1e4a2f345ef8c3517a2) (ReplayFast.packedGroup 6 0x13c01481a3014e069c71f834700663a342088e91008a1662027c04b001616640068223001205ec6cb81791bb605fc68881810082002c1a4804f1d221044746836106ca0d7c7478e951d12220401a90a10cc242148788e7903c607bc71f87c7047d013e0bf800b02f2376c688836d06d20d8c7478e891d1a0c3c870870a808b021c1b683691d1e3a24303830f0cbd00360068e910262012c0bf8d1102f2376c00581d1093e06842cc853d06da0da47468e8f1d120c3c385400d82f2376c0bd8d9701c60604741800b001a19dc1838e79039600840d082fb1d02028c027400d801205ec6cb84111d1a151c74a817f001600341b08e8f11020112006c04b0b3100260bc8ddb02fe3444043817b1b2e038c0c08e8300123a4408186770cc6003474788810c0e42dc8508e8d1caa088c2a381791bb605ec6cb80e300123a4408186770cc605fc688800d1d1e22040c08e83010e42dc72a90a104463a54022d0a7178a38fa006c1811d0605fc688800d00960112006c00d00161662006c17b1b2e05e46ed80e300123a4408186770da605fc68880870082002c1a4836f06ce0d847448e8d006a0c3c11a800d093e1a6c0d181ce801305ec6cb817903023a0c0bf8d11001604c403c800901b60152004c17902fe01e40058009009a1662004c17f1d1e22040bd8d9702f2344474687f7034a0d3400482d71ab501e61b6836906c61fda02ac7c100fe395411c822b0f49013e0a98cb8808b395411c822b0f6d002e0058ddb02f201148bd8174808b002c0c58dda8017002c709817b1b2e038c0ba829b03aa060418180450be20012022cd9702220a6c74188a7219e0c1a005c00b009e060c1cf80fc801704d42b6800b02ea0a6c0ea817b02fa365c74188a70222038c3b08306801732e4027804502ea07546888fa31c2605ec6cb811101c6002c1968677060e3a0c0a9818c8017002c74783531f863a22005c00b1d120e6402a8e931f7e0ca2005c00b02b9013e027813500ea02a42b6404f80f23444027817b1b2e038c03e9027197101f603a807d020e0f747474107816e00bc0ba817b1b2e044402281d5020e190c338819c820f0d4c1504079808a05d414d81d500f240942e18cb91d1e00bc43781071c2605ec0be8d971d06229c020811101c60c1c33c86770d6a43ac14482a31d120d642f891511d21041e8128fa2808b01d408d8045015232e2022c1071bb600bc0ba8e8d031e384c0bd8d9701c6070c33b8111023601d403e804507ba21ba022c04503aa01d403e80e905123a541a7834b069a3a447448e8f066613d41f141c382f6365c0cec30703023a0a0c7c1071f4a03f438081839d1e004c234818e820f060c746810702f2384a083cd97031607dc0ba8d9702220a6c0ea8e83114e1d84083418382f605d414d8183156a384a08dc11b038606720fbc411031d070e0e181791bb5070e08d8e93026a3cac194418d85e23a0208dce8d008a05d40ea811b197200bc0c68e1302f6365c08881c31d1e21bc1a682890c8605e433b865d1bb6181c0718d11060e05f474141c382ea0634709817b1b2e044408d8cb9005e3a341cc8e8902f2376c07181c3016e05fc68841c3869601140ea82890cee42b40c7c5db1d21063608d8cb900f2051c6ed904d104d046e1c18e8d008a05d414d81d5073e0e8c7478e8906a600d41758e130236031c0c681c30c8638fc3a8868b03ee07ac5fe8e550d36088c0c9818f114e071a175ce8d02ea05ec6cb8111034a070c0bf8880834b05fc3a8418d9d1a0c3c01a8353008a05d40ea807900ea01f408d80c705d6190c363868b064a3a540f88e55034a070c3a88bfd044606320e1c04506a600d40ea86430da20e3c03c807d21aa4484219888a831b05d40ea848d0386365c146818d1d0505d61538e78801701e403e80db03e239540bd8d97078e038c6ed817502ee34440058e82878f05ec6cb807900fa036c0f88e55052204440ea876102010f061b781f086af07a407440e78252039a150d0d91d11067607e8e1282bb0d5c74a40fd832e057407e8161a126365a07ec19702ba3a4c0a58ddb02c63a0413a8e7904fa085c0b08cb90dae344405c818b01fa39e408d88a705421ac4341911d0f3e06721ddc6d71a210ebe06f90510e450e9677b81a70caa44e21c9c0e3052a0402055c295015642da0d9c371036601fa159cd0905223392139c1ed0749097e1c9912a845f0abc00a4225800a00020e4d101097a174a08ed0330eb1002e1478111181e08ac35786710d16002c265400184e607240009187023a0bfc11283a7102e0eea112c1c90002047417f9187030205e47fc86cd10361e0c16883ba823b07240009187009609cc0c081791ff205fc0cb8239002608bc08e8225074e0b443c14225844a3aca08ec7f9103623441d38261023908be3d687b10f92097c1d384508003004c00081c9075e409c139918708c20ca465f842f1d8500060e4822f05fe409c0bf817903020acc0a981651bb637ac67a8d43000209dc6e242b382f2327417f817f0302053c63f8cc51972322c0008277195908be1d781c9204e09cc0c081791ff205ec8c383c1045e32ec0a98de0845f07d41178df102a6332a117c4c7084608bc16782d111f508be1178c9d198a3244159828f138908be0a98deb1af60a3c4fe41f5845e07d21e0c3af077707240c0830304ae)))) (q (q (ReplayFast.packedGroup 6 0x3d9426c41118222259a083c96708aa03542df87070c8e041a08dc4551fad04464b180d50b7e1134083d00711a903564b2896d01aa25b44b8896708aa043c4b58111020e258a088d02f11a9043e0a08752820f178c3ad87550dee3be44d58f65066a1ce206ac50312dd02c605888f8807f2a8c01f897301aa2a7c7fb85de81ab00fc4b98ff7145a140c55080d50aaa242c18889c8807f041c08d8a9f01aa04445508535021e1314111803f043228b201fc0e50bda0aac308803f06622f1418b84c0823703540888aa10b7e242c4e482e305a2468a088c10f01aa140c54f84cf139a2a62087c0d513923d443b587270b2a242a083ca9b01aa15544858201049627240e082e31e663d4206aca9d230e035454d8aa115463d943b38647221e40bc48540d5953a035454f8aa307a2177a06acaa301aa28b46e48315007d03562a48aa11216126486c8f911532171429f89c8816323a41e9891e814b115415b40978bda183203fc25b001d016e13082b8801b003402d4069801a06ca033c00d03590196006888e80c700342764051801a1662026c00d0729012e0068138809300341c24047801a1382022c00d0711003e006800e8073003409e401d801a025a00dc00d1eb10066006812e802f01fc006c05102f206040318013016200e400b801b00ce003478682d9139a404405280450376090c3e5825d02861e52006c047001a01440c083d1016200e40268019002e006c00e804911861fbc40982df021e1a22024c06500a206041e8804b008e01a40b0804905fe08e400488cd0f9a17543e2404980d201940288197002614d402480d5059e0f142e8406980ca01440cb8013055601a429a8049059e41e42e88755078a1f6c77c8511109d0126028818107a2004c058804b00921f44083880480d3014415581810222004a032c32900a3004c058803900ca012c024806900a2062c22086dd08720aac08d81110e5e219422a88a10d7217ca08dc7b31c3d04460588039009601242f88503023a22fc4258107878a1f62082c3b71d79035601c8019002e006c00e884b0d12213c2ea8846816300e4031806907c101ae1ce845680a3018c00b80a301a900e6009803900a206040bc806907221b9c03580b10c0901ae01c82ab07560afa028c039000a0bec01c801b00ce01a41c886e7026e184c1368284807300e4028845500250146026804900d612640288105026a004c09f81110ece041a088c0390c8e40bc3c186471e0e0b3c83c900f0c45041e1ec8f650ac220f2082c051109e220c09f8821009a012c024818b00d6041424c87cd116e20044e982dd066e399a028c039009a01248a082db00d6126402888b70fd6221c38684550ece191c817879080a301240288001059201ac8a082db0072018c03483dd0026115417382ef125e164447f84c5020e17842ad83b9086a0052083c2db007220044278153020e2082028c06500c6019c034839100a226940d5405180921b341be806b22820194031801700360b9c17482ed0426184c051833900a2233c1d940d587221aaa01cc3d1009a05f40c185f10a0612643b9881b0f9222c4102879d074e1fe408d8f8901aa00e4468919902ba0a6412482470d7e044415287630d66129c07484a48307461c0b0c16111a105f6174810482eb155439841618ff2206c1e988c682bf0f7c31a415d90360a744584159844e002208dc11b0f91054e17487cc823b1fcc28187f8823722c40e087f8821f3b4c1db8ece820f08142ae86170bd207041cb856506ea25fc1668786820b012c023916a81fb45fc2ec811c816302c4434842310a502c61f8841f10f902a677f8624814f155c2d1407d8a9e1e1203cc0250379016e072853304cd0156167898720f1013e1d1837a808b37bc76088370292409c718403f85a60994426403386c610ca006c00d00ca01a403380631349003663f80331a02003468a803f04ea056466d403f8066340463f815f1a3d00ce63f800d1a2a012c0198cdb04ee09d46828d1f04360bfc17a8009047223343bb4033801a345417d81651a3d00361c88cdb00923394006804b056604140888d0903b61d82006c04919ca013469684110d9a34c2005c4ab20b100260058d11001206246ed40098012384c7d183bb0017002c6ed80091c26110407e400b8012384c00580330446013c02a8d9701c603940a4800d00b63a0471f8e79000a07842f890d1052239540e581d1004a17b4852860e806704d400488250012384c23d86610cea01546cb80e3021e011405c803f00b639e40a48e8104fa38fc10b80330ca60d24009800520de03940048e131d2242b474684691d1e424487c405b8012384c0a482751d010156849804e808b39540048e13008a013c0a48e8104ea39e41488160809f04d40048824808b39540048e1308f6198434684971c7e003609a80091c26208c0a4827d1d0100260bd8d9702f205fc0c08ddb1a223a0c071800d1caa08ac14a80090cc219d434683072136125c73c8d5b04ee38fa004c17b1b2e05fc0bc8ddb03023a0c004800d1caa011474881311a2208ac11c80870016428404180b1016a220465c853d1d1e3a341b683e110620cdc8588dc90f7d011614a8d110456044c20883931d1a19e433b86910cc6428402d8881038e3a3c24f90f8801b00240bd8d9702f2376c071817f1a220104005804b001a) (q (ReplayFast.packedGroup 6 0x3d7446040359bd6053c6b24033807603ec012910d025d00c634382cf05962522001c4cf0aaa14ec2ec8fdd11521bcc45783a10eba1d6c3aa8355042a077c39386ef1df2094c2e08f010192047c00182e30b7900be1b881f08017002c00c80b91c390066005817f1a3e02f405b80bb1d82330474080191d8e1b0c28d86310651006612f857f07b5002e0188e9d002600bc762800b083e00cc7d480351a3e05046d480191ac2037c17f800902f206040818de71d6619dc043822922b100c600c802f0016454c0098ec5083e00cc7608359028236a46b080df021a00c4020829b027a052a005c1411b5200646b080df021a03e40178ec5028236a402684111d7a00cc7608359003235840868031008219bc144804f1d3a0ebc0ed81e503d2390c7328e811d92069c25886cb001604742808231050d013e0a08da9008200646b08031021a00bc76280331d820d643378289009a104475e80131f520bfc00481e703b20212026c02f1d8a05046d480191ac2037c02681390cd101360a08da9003222346b04033803201ac0bc8032806b004c017803502fe3ea201ac189006500be02b80191ac2379c01781451c3900be6f38035009a00bc76081411b5200646b0810d008204c40a8886b01a6043c0278eb902fe06041a98d1f1d6601a404380ab111a3b24732866f02aa102201ac035044601340178ec1003235840a08da900ae379c027817f1a3e0254850405782f200d2026c02f083a05046d480191ac201341b4836306e23ae475e83ff07e6100476380570e4a426c209805d032e05046d48c4d1892004c0c0846f1d66460c384405d803204ca02bcec91d8205046d480191ac204340188677009e03a41ab81e71d3a3a0417f8132809f030c05e813f198101363738035806a379c00c889e806b387400c81451ac100be01780339bce00646b0814302a100be1b6801900d604c406d801702ee07e41538302803300cc0a981411b52038c019802f1d82006401e8033005e3b0406d8129028236a476290ad1d7a0d8487c872107ba152c026401980323b14019802f007a3b0200cc033020a05046d480e3006600bc7608087006a015c05b80bb19823a0400c8eb90736409a00cc02f1d8200cc094801d1d9219e435a8673028236a40278e6500ba3af41b080191d3a0a4429b405d8942041a027c033005e3b0406d8129028236a402087cf03da0d8475e830f020e190424f81a3039a08dc11882bd21f500d604381411b52044c33b86630ce6038c019802f1d82036c09480412142088c0278e81003a3b248538e4303e6005c1b383611d723af401a830f020e0774320849f1cca068c0e6404f828236a40898663006600bc76080db0252010428b8e6507823b241ae81e721460cb475c86e9198100be01981411b5205746f3804f016a036406680d30012347c660802f00ba3b140898359015e0edc75e8fc31d7201d433986770cb6198c196809f048e428203ac15d1bce013c05a803301b200240668d1f01a63304017805d1d8a0d640578077076e3af419f8029028236a403a80e3020602fc85085170446072c73240bf8066013c0698cc102ba379c05a80d90012033468f802f00ba3b141ac80af076e3af47e18eb9070e01dc19f830d0cc21b140b6841f002502be0a08da901c640e4330867521e242b40f381d91d7a021676483431cc90176019804f00ee0582027c1411b5205746f380e30066013c0b084310bb604d41b885f106820aac76483a51d3a434c0c08742809f00cc0828ec506b205046d4804100ba044c0278cc10b0219c432e83230dd6030c0ae8de7010a038c0198c4d015e181c08181011d7a103c7e180bf0026060c75c404f80ba00cc0be8ec506b205046d4811302ba379c0718041189a013c75c80350dae347c04380bd03ae071432186511d7a19dc32e86eb02060404057840f017e004c0c1cec903020f142118eb309be13741498489083502fe0198129028236a41b285070e0607c40fd84711d3901760be8ec502ba379c0198129028236a40ea805d1982013c75c80bf1d92141c75e81d7020b05fc68f40bf83d202fc74e405d83aa00cc0a08da91d8a044c0ae8de701c604a40c0817f1d66347c02e8e9d0cce0a3c76482410a0e041202ec05d006505f61df87af00250586094843282bb4424019405d85fe00240ef805c82a744246f3414b8c8604e63388102817f078c02ec2771c8500ce02e80331d8a38742208ec708ca004a02ec0331c3a379c104814b1d8e1c047d48012806738740a08da9008204b409c80fb218a01747638027003e082421b8033217634a42188ec90f7a3ae42f88301017200d42ce8e9c817302fc05c8cc082871c04435414182f6050209ece9d03c204f47214141a126227c1fe40b9817204fe36b8d1e827b3a740ed81e91cca12547644139829641346f3413586c61b9a097c26905010476249826a822315bc82a410f8746043a083d0ad0cf6041a087c87108c1041e20888c481ab03944b280d512ce108c2ee810712de461c16c896b12e23d5c0ff876912d21b3c377854d04f2112418e8962820f041c4b3845501aa16fc4b284230be211bc0cb81110eb61bbc25d810f12d2133c049896a821f1eac4b3845501aa041c4b2842308d616fc23781110eb61bbc25d835b0332066c3d385dd0bf207a432886eb0eaa3be42438971021e) (ReplayFast.packedGroup 6 0xe44da410380722baa080c039137103f601c8b4881f300e45be40f780722d02079c039144103c601c8b6a81db00e457840e980722be206dc0391705036601c895081af00e454140d180722dd2066c0391179032601c8460818b00e454840c380722aea060c03911bd02fe01c8914817b00e448340bb8072252205cc039164902de01c8aca811b02343f840b591da00e447b88f511d6239c03e88e8815f40b480a88e8815b00e419440ab807214c44dc409f90661d5a04ecacd083e2b6204cc26f026d025635382a4811f049c078404587ce1724022405f811e017a043c07f007501c622a8624807f186477c8fed0cad005e1b780db002d00e62af8095010e140c00991870bb23c3401f80ad07e200e4038815f0aaa025e2b08a428073025404383d30a06461c786803f07e202b4009803913a2215c4ee4039812a021c0728555018a03f48bf81ff20e21f4c3eb84d709aa1da401c819b033215348548f7c807f004c0b3803f08a6025c1e9892d0846279204bc01308a60b1c49640878026461c04b894b012e021c04a82d9045e1d3c4914097812e021c04a83d105b20abc00582cb14f21d3c52c409787a2140c371408787a2021c7868a38810f3c3416c8095007e03dc04388e4812b3c342818579012e157c8c38a55146a025415a8a890dc2298204bc5030af2026404b8503129d026604b8503121e140c04c91870569026622980970a06247c370892a812f0b2c16c800a812b29542258a348123175c7ab408f8e22371c1158ce8807327d40478a130026285422a85e30fc61f9c01c8a110b7e108c03a8fcf08d6046c377837f018e17d42fc835b03d242a201cc08f1426004c50a84550bc602145078039137e0b3c072802d0556256400a82e9086a015c2ad8049012e283201cc08f142600e41688014811f02148c38a0e810b021450a40878596002a042c9f5010a28440098753010e1d9c2818647142640bc00a408593ea004c043808f0baa0212047c087084624b2043c45508a602165098f0d139d01fe15482a7002d003e007859080fb11342e3838d0bc63d1c0358767076a191c0ad904280eb1d6c3b48fcc80d71bb43678ef90eb63f32033c019001101860f282ba80bf1c446e9401d803200740494057803a0c22026c0c90182332201cc2d3001500d616f82610bca0722016c02d055600ec00e8181061500b6155801d005a184c4428035025610ca01ac04d003a00b42c885f101ca0aac309860d0bda00e401b82851f22098c1118bc50fbe22142c8854b068a015c2ed803480af22142c882230866176c08581270376010c01080d10f1e1fb402b820d0ca21ad415281590db1015e72e82a50d660a244448e74809b00741558039061200b42c886e9009a0e640c5872c809b00742c882ab04c6184a01cc2ab003a00b42c8803d0c2500b627382d3059200b400e82ab00920c2416d82d30592013427386db0ac6015c01c86c112fd015e2b1871f0ed21e6a026c4e70026158c155801d009a1c7c3b48049030a0c22026c4e709e2131416982c9003a013428184e7098a286c4fe873713c1013622a88ff00120184312873d0eaa17842528ef909b500b627884c50a0600b45148a1d142a27fc009845509d61d743b1873713c500b627884c5009a1c74407803916d22df410282dd04c200b2026cf070c8e25fc5458f9b14f100e626284e70c9900de2d6822c806706dc37c401d803a096c12c8503006611842a5803720de0b5c0968b3b06ee413c1d94037803a006412c82ab0a0600cc230803706fa102c072804d01e618342d9828500720b941cc807d035100e62d982850ffa11842a580e50b12015c78e81b9064e0e8c01c86aa80af06ec0148021224e3ec41d9404d86fa095c2c384f109f60de423a8893082900ce00c82ab00660bbc00e8613026e160c278807f0afa20ac2208091067206540d48121050900ce00e80331055011630d82ac808307ac1d2403b86060064182403581ae24f2019c2ab04b200d41be83410082184c27881a906f1007600e825900660aac01d8041825a0b5c02b403b803a006404c4035807613c415f401d803a006437d82ef0032096c1558865225601342be80f31e3100760198259055604b403f801d01e60b0c86284468067006415586130b0e1b740094019833e019c17e82ff00be0abc00c8255006500660cf806700be3c3489582ff05fa01148c3850301ca006401a80410c8a07ec7a4806b11c6270c4dd809d065501ae03582cb0a1e23b4145822f11e61514478406b938e0b2c47b406781ca0bf417f82f7211e3fdc7ea82650b9e0a0446080672219017e17e8019006a011a022c1f90089011e02382cf0c75011e47182d1138900d6072805f01b200d409482fd05fe0bdc19480fb21260b84023812f009e11840f9859b0f9e3eec019405f806a04a417e82ff05ee0abc07d803304d2173a02bcf910065011e76b827f1d4d007600e80470c25013e0d8885e808b0abc01d403580ae0bf417f82f7003200d402281b102e6053c6e8828d1bc1011602b80d9033e1f3c0f682fd00320bfc0b28273050603b42138045035e08dc2d98f2500be0abc2728351065607d201ac2fd00320bdc02782fd00320bdc01a404585fa0bfc15f80450d6d015e0bd805680bb236c69d405785ee359469d82ff11b5013e825866a809b3f6c047404185fa))) (q (q (ReplayFast.packedGroup 6 0x54c0aa86950846109412782c680bf01c403e405d81ca0264133405b816e107c08e405583ca0252029c113215a0d3c208842a807b004c103805f029e0172001c01305ce0ba400182db002a0024082803d0aaa048c3b3864700aa0f4c05a824b00a6050a02ac0d50496030c05e403d82aa00f200ac2ab05ce0ba400182db001201540c0801480ab0b2402a855500b6092c06a83e900a6041a02dc0b50bca42343b38f0700b605ac4bf80c080b723ec05280bc80ab0b2401ec829007a031422a87a10eaa2b9c02d805511c1016e125820300b6257a062c0d904960402061c4550a3d00d618f904d21f900c601a8030817f0894018409f8ade027a046c08d0061015e02b8030801f003c018402d805a00c2000c001006100fe01f8030803b007401840bb86f200c205cc56f07b5024e049803081631fc401840af8e8200c2022c045006102b60928030815315bc2fe402b805600c2053c36b0061026e4988030812f15bc09c4091910a00c2024c049006102164978030807300e4018406d80da00c203ed177006101d6273803080e3152c018406b89fa00c2034c4fb006101961eb803080c71644018405d841e0c82022c01d100d00fe00e887e807300743a3403187a200fc01c803114a62c9c319891c807f27ac01cc039002611342e3804500ba0f9c20f838d0bc605740358fcf00ea04542018efb0dee0d4c79b8417061e037c01f807d02b6410c3aa8ef90c723d9414981b5067500fe03a8617007e1cfc3aa814a80bb017401c83d1059e297a02ec039008a171c1e88a5f0a1227e2022cb43008a0f445424045929600e42e38013089a0f3c3ad86cf076a1d54573875d0d2e080c16682b107ce150c30b8a230dc609840228ffb0e362db4834814d23120c4a00ac015061500e607983d101ee035c06d82df0072043c07680c30a2a1dac36f8f5b017500e600980db01ee0e0c01c82b501ae056409e80b90bd60b7c31c876d0c961da437b86ad0ed61d8c09580cd083e01147a189ab1fca11ac07880ff066a031c1a6838101a2187c3728f8d037e0a5a00ac03b00070bbc00c805d04120074174801505de00741a0800280bb006417780e0802b07cc2ac40038032019400580030032018c38084410862004c33e8149027e38ca001c003059e002a001c05d00160b44484805d001601a4018845b08ba46943ad86ef0d9e09142aa9047098a002c16880e5016a1df44828781043a000c16d80150076126c14d831b080a004a034c05d14b2017400582d10161018e220820880bb123c1d8812f05e60b52020c03b000e0c2201ac7f10ace0372017c309002204da003c01d000a001c01a802e806f0f241e280c4806b00d429a82450592004c22a807104761d542628ef9012211f201ac24505920b4c01a80b5024214e42f1814102e900d67a087671e0e00d428685390c6e02f201ac0131e821dac39380a708be131423e85ed020602fc430811e805f001c169802f0592004c22a8035015e27e43aa8ef91e8e277201ac5e5006a240c04b8434805f0b2407982d3017618cc06b40078026010401e80370bda0be427182c905a6401423e841d098a018c017845500e21c1c14f80a90eba1d5423783cd07961c5c5738a49033211f4262824508aa234c2898371003203942198f95025a05a402e80850ffe1fec00390a880bb1c6c02d814500b9018e80285ed08fa131420e8133053e03a2020c0db05f200dc2718b6d128e09141648f9b0eba1d543af869715ce192c1699005150a252c20e8455040611bc10f814711dd00de01b80db077a0be400c824505920b4c5428b43129611541018543205a1d743aa86970ec62b9c5798a23043e0fac38d805b01360a3441c4037806e00f629a853901b100de1228037014e00f457285531ebe2bb201ec245006e029c17c82ef0aa615dc2ba83c3098a164c83e861308663bdc4f18127009d00de39a87330dee00bc07c80fd0bce042c4d5833701d100be32382c902661e82008c43102c200cc0d0803700760b2409880e500c600bc00c817f04720844009841d032e00f437380ad019e0dc430685d700221c1408d403782c204c41788069057d00be0b08131005e00dc02081eb0a7900de01b828482c30aac218413f827e004a0afc455059e00d2022c4770089057622685c700d6101a0a5c5970a15046e0cb80ad08dd018e2f680630c19015602a80b4820b041448f8105023623741e889050b42253a09ac2ef00110416002800b05a2054c08282c1049605e4070800881d720ec0ab81631b8503868258441094500ce50b80190065033e0078220806700cc21882ab119502ae155803a806705fc07282c9083a04a40cb801905ae004c17882d301c2112483084310192413c373803d026a03ac44283710766093489c85d70b96004677c870f002200cc055814b1e0102ae07e80ab01d100463878ef912f600447f087a080230ef40678af3144600444d940e1a21209d40bd80e082b3035c13080f2807300e40b841558072269a023c039008d054e01c81f482a300e40c3414b807208ca067c039019d050e01c840c828300e4310413f80721b52019c039006504f601c83ee827300e47b04031807200c2099c039143d04ae01c88b8824300e44fe411f8072291a08ec03915ad046e01c894c821f00e45ad410d8072298a085c0391659041e01c895c820b) (ReplayFast.packedGroup 5 0x43432584231be2055c2374015859e0b4448284550baa0552003c01300060014003800b0882082405c84310cfa05247198e31001e027a003c003000a012c0038003000a00540458457124242fc41a8472802b000c02c4007800e03ac0054007800a000e00185b100260aac00380112001000e00180150036039402282750066183c2f686132126004c82c8129008a09d4309801700ba17c400c8eeb1dc636dc6f78ee9089e038c02940198032011413a805d003e060407a401f88c606043dc401b81ca011400a800304ea00cc30785ed0c2604a400c909300260b242f890590012005c00f8ee90302006a00fc449005602a401482b70785005e088801680373b8c6db8ed31d46104403040158006011413a80070025000e00f800300ba1aaa003c0150081000e00882ab003e000c00c81a1000e184c0fe80510692067c00b817b050a0394307859b00ba1a9400d80430fda019c07a804f0e3218a402685bc803f001c022801f0022034c17d82850146008430981fd006d007e011805d0dae000c0ca81270212007c50b80a28047008c380805d0e25008e02e80450046184c17c85b48047001c1b98022800f01141378007000600ba02fc5b3011d017600182ab008a001c0bc830880b7011c7a08154808b000c0554037837613dc0284031834202fc0c08065010d00a601b8096804f0efc00e87990f26028c04081350dfa015488586a9069a344a011c0030081003e01584410026016c007843d08920114164805d0bae17b40138023078a00c471940278be20efc40e80c708d201bc849827504fa39247528ee5071607841a684ac804700ac220801300b610f4022805d0bda008c35582ab00ee0644020402380e20df41df909304ea09f4309806d00d201ac03b83ad065e008c013802901f6073c039805f0166007411e88a280ef08f4309837d077e023405380bb09a62ff44514045802600ac220805b001e08241fe83a3212600fc1df867d1f52052410483c51f7a206402280890196082c059405b877e024c002800b078a19f420c81491c65003e21e844100560efc072805b00ee01ec1b2860b0bda0d1c011802701f61aac7d885b5001d016e07283450bda183c02e827b07f9011651e811d13b2057c56c402b8342067c0bd80130022006422483bf02f210f40c0802b05920bec002805d001e175c1e280f50063016c3d087551df23d5c04e402b830205fc0bc81a1033e004c0088019077e00c404a8071001e00ac022803d801600f4302409582f200441e286b708321812018c3d101ca004c00c8449077e0b842eb803b055617bc01883c500160ea40a8813b01dd00ee0c0803a80fb)) (q (ReplayFast.packedGroup 4 0x1c4a004c0c90892002c0028003003a1c04031807500de0aac000801100ae0ba408c809b005a039436b85f10746416400485b30b7204dc02f8319001a045c05080270d3d00260018005002600743808063010a0aac01680010016004436b85f1050a09ac0108025014601cc0848117001210f416240118006003e17d80078022001a002c005001700547ff8001001e004400980170d6e01f40054017801e00440d08003003a000436b902721b601c40108181015e02b435b8001007900562938003002a1b0c0464015802a00043554015802a000c0248038802b000c00e8019000a00c4058400f87fa00060008003001e024c21e80e5007e09c413385ed00260aac02b82e90326424c13e802d003a17c400b801b025a005200dc003003a08f400487010f1e04d4001878900aa0944350865d0886020c8508c9280131a4c004879900a9005e0e8807903a5003e00d827502c2000c00b80e70002068403f8065001e20da00dc0030022001c002803a802f0324000c01b0002039400b816e80370064000816f1e3216c419e827b10a90066001809280031ca400080e5002f04a401a400180021ca200ac0910865000600180bf000209d40018033000f01243094003800e065c001800502f206040058ff90026004400a815302aa011c02d83d30eda) (ReplayFast.packedGroup 1 0xe0004001818b0009001e0bc8000800b024c15580568003001400182ab000e000435580050016000c00780090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23815 : (runProg 6 (evenMask 217) (s23815,get4 s23815 0) p23815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h86 h90 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s23815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4368 u91 91) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1027 53),(R (R Z5488 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2156,Z6326,Z2156,Z2156⟩,⟨Z3088,Z7412,Z3088,Z3088⟩⟩,⟨⟨Z175,(R (R Z4618 u107 107) u127 127),Z175,Z175⟩,⟨(R u90 Z1336 90),Z5581,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6733,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7651 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z514 u15 15),(R Z5110 u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1653 96),(R (R Z5759 u106 106) u107 107),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2714,(R (R Z6945 u64 64) u128 128),Z2714,Z2714⟩,Z3729⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z5267 u103 103) u127 127),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5870 u127 127),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2897,Z7192,Z2897,Z2897⟩,(R Z4135 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4420 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R Z5504 u91 91),Z1101,Z1101⟩,⟨Z2245,Z6434,Z2245,Z2245⟩,⟨(R Z3180 u64 64),Z7462,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z258,Z4685,Z258,Z258⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5670 u106 106),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2623,Z6783,Z2623,Z2623⟩,⟨Z3545,(R (R Z7704 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5155 u86 86) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,(R (R Z5782 u106 106) u127 127),Z1729,Z1729⟩,⟨(R u117 Z2741 117),Z7005,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5297 u112 112) u127 127),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1966,Z6022,Z1966,Z1966⟩,⟨(R u57 Z2922 57),Z7248,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4186 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4539 u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1180,(R Z5537 u103 103),Z1180,Z1180⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6550,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3319,Z7523,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z346 4),(R Z4718 u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1496 u125 125),(R Z5706 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2663,(R (R Z6847 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3596,(R (R Z7758 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5182 u86 86) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1814 u103 103),(R Z5812 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2761 53),Z7064,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3840⟩,⟨⟨Z935,(R Z5427 u91 91),Z935,Z935⟩,⟨Z2032,Z6126,Z2032,Z2032⟩,⟨(R u57 Z2948 57),Z7303,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4570 u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u57 Z1248 57),(R Z5556 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6654,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3385,Z7591,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5072 u86 86) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1568,(R Z5738 u103 103),Z1568,Z1568⟩,⟨Z2693,Z6907,Z2693,Z2693⟩,⟨Z3684,(R (R Z7817 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨(R u14 Z667 14),(R Z5224 u103 103),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u68 Z1851 68),(R (R Z5851 u112 112) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3879⟩,⟨⟨(R u4 Z984 4),(R (R Z5462 u91 91) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6234,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3010 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4386 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R (R Z5492 u91 91) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2160,(R (R Z6346 u64 64) u128 128),Z2160,Z2160⟩,⟨Z3098,Z7418,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z202 65),(R Z4657 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u90 Z1340 90),(R Z5585 u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2574,Z6744,Z2574,Z2574⟩,⟨Z3495,(R (R Z7666 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z5114 u86 86) u127 127),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5770 u106 106) u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u53 Z2721 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3760⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5273 u106 106),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R Z2906 u128 128),Z7197,(R Z2906 u128 128),(R Z2906 u128 128)⟩,(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R (R Z5508 u91 91) u127 127),Z1137,Z1137⟩,⟨Z2264,Z6470,Z2264,Z2264⟩,⟨(R Z3184 u64 64),Z7469,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4691 u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z5679 u107 107) u127 127),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2644,(R (R Z6792 u64 64) u128 128),Z2644,Z2644⟩,⟨Z3550,Z7733,Z3550,Z3550⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5161 u86 86) u107 107),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1750,(R Z5786 u106 106),Z1750,Z1750⟩,⟨(R u117 Z2747 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3800⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1971,Z6042,Z1971,Z1971⟩,⟨(R u121 Z2932 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4546 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1185,(R (R Z5541 u103 103) u127 127),Z1185,Z1185⟩,⟨Z2348,(R (R Z6565 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3335,(R (R Z7560 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z353 4),(R Z4726 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1500,(R (R Z5714 u103 103) u106 106),Z1500,Z1500⟩,⟨Z2668,(R (R Z6873 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3635,(R (R Z7768 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R u14 Z655 14),(R Z5188 u86 86),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1818,(R (R Z5816 u107 107) u127 127),Z1818,Z1818⟩,⟨(R u117 Z2781 117),Z7073,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3859⟩,⟨⟨Z956,(R (R Z5444 u91 91) u106 106),Z956,Z956⟩,⟨Z2044,Z6146,Z2044,Z2044⟩,⟨(R u57 Z2954 57),Z7321,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4580 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5568 u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2472,Z6682,Z2472,Z2472⟩,⟨Z3412,Z7599,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5744 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2698,Z6920,Z2698,Z2698⟩,⟨Z3696,(R (R Z7836 u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨(R u14 Z671 14),Z5229,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u68 Z1859 68),(R Z5856 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3883⟩,⟨⟨(R u4 Z990 4),(R (R Z5467 u91 91) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2093 57),Z6270,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3014 57),Z7365,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4406,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R Z5496 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨Z3102,Z7429,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z213 65),(R Z4668 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1349,(R Z5661 u103 103),Z1349,Z1349⟩,⟨Z2585,(R (R Z6763 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3505,(R (R Z7681 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5142 u86 86) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1668 1),(R Z5774 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2728 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3775⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z5281 u107 107),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨(R Z2910 u128 128),Z7221,(R Z2910 u128 128),(R Z2910 u128 128)⟩,(R Z4172 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4512 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1156,Z5527,Z1156,Z1156⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),Z6498,(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7478 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z307 u15 15),Z4704,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1447,(R (R Z5692 u112 112) u127 127),Z1447,Z1447⟩,⟨Z2649,Z6808,Z2649,Z2649⟩,⟨Z3583,Z7739,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5172 u86 86) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1763 u106 106),(R (R Z5798 u107 107) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2753,(R (R Z7030 u64 64) u128 128),Z2753,Z2753⟩,Z3826⟩,⟨⟨Z864,Z5308,Z864,Z864⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨(R u121 Z2937 121),Z7273,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4208⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4555 u106 106) u107 107),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1207 u32 32),(R Z5546 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2362,Z6594,Z2362,Z2362⟩,⟨Z3352,Z7568,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z367 68),(R Z4732 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u14 Z1520 14),(R (R Z5720 u103 103) u107 107),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2680,Z6888,Z2680,Z2680⟩,⟨Z3642,Z7783,Z3642,Z3642⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z5192 u86 86) u127 127),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u4 Z1828 4),(R (R Z5842 u112 112) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z7096,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3866⟩,⟨⟨(R Z968 u91 91),(R Z5450 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2053,(R (R Z6166 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u121 Z2977 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4595 u107 107) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u90 Z1320 90),Z5572,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6698 u64 64) u128 128),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3422,(R (R Z7622 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5098 u86 86) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1635 96),(R Z5748 u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2703,Z6927,Z2703,Z2703⟩,⟨Z3712,(R (R Z7851 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨(R u14 Z678 14),(R Z5234 u127 127),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u68 Z1864 68),(R Z5861 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2878,(R (R Z7172 u64 64) u128 128),Z2878,Z2878⟩,(R Z3915 u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2138,Z6294,Z2138,Z2138⟩,⟨Z3052,(R (R Z7391 u64 64) u128 128),Z3052,Z3052⟩,(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4414,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1090,(R Z5500 u91 91),Z1090,Z1090⟩,⟨Z2213,Z6406,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7443 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z225,Z4676,Z225,Z225⟩,⟨Z1367,(R Z5666 u106 106),Z1367,Z1367⟩,⟨Z2608,Z6774,Z2608,Z2608⟩,⟨Z3533,Z7691,Z3533,Z3533⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5150 u86 86) u106 106) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1706,(R (R Z5778 u106 106) u127 127),Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z6995,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3782⟩,⟨⟨(R u14 Z771 14),(R Z5293 u112 112),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1961,Z6002,Z1961,Z1961⟩,⟨(R u57 Z2917 57),Z7238,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4531 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1176,(R Z5531 u127 127),Z1176,Z1176⟩,⟨(R (R Z2293 u107 107) u112 112),Z6538,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7490,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4713,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1469,Z5702,Z1469,Z1469⟩,⟨Z2659,(R (R Z6828 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3589,(R (R Z7747 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R (R Z5177 u86 86) u112 112) u127 127),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1787,(R (R Z5806 u107 107) u127 127),Z1787,Z1787⟩,⟨(R u53 Z2757 53),Z7042,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3830⟩,⟨⟨(R u90 Z899 90),(R Z5312 u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1987,Z6094,Z1987,Z1987⟩,⟨(R u121 Z2944 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4564 u106 106) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1226 96),(R (R Z5550 u106 106) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u14 Z2366 14),Z6634,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5066 u86 86) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2689,Z6897,Z2689,Z2689⟩,⟨Z3671,(R (R Z7796 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u14 Z663 14),(R Z5216 u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u4 Z1836 4),(R Z5847 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),Z7114,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3875⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5455 u91 91) u103 103) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2072,Z6194,Z2072,Z2072⟩,⟨(R u57 Z3000 57),Z7339,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4604 u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u90 Z1329 90),(R Z5576 u127 127),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6720,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R (R Z7642 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z5105 u86 86) u106 106),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1643 96),(R (R Z5752 u103 103) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2707,Z6935,Z2707,Z2707⟩,Z3721⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5261 u103 103) u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u53 Z1881 53),Z5866,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2885 u64 64),Z7183,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4129 u86 86) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5477 u91 91) u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2149,Z6310,Z2149,Z2149⟩,⟨(R Z3075 u64 64),Z7399,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4364 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4374,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),(R (R Z5489 u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2157,Z6330,Z2157,Z2157⟩,⟨Z3092,Z7413,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4620 u107 107) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u90 Z1337 90),Z5582,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R (R Z7659 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z515 u15 15),(R Z5111 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5760 u106 106) u107 107) u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2715,Z6946,Z2715,Z2715⟩,Z3756⟩,⟨⟨(R u79 Z743 79),(R (R Z5268 u106 106) u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,(R Z5871 u127 127),Z1924,Z1924⟩,⟨Z2898,Z7193,Z2898,Z2898⟩,(R Z4136 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4472 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5505 u91 91) u127 127),Z1129,Z1129⟩,⟨Z2248,Z6442,Z2248,Z2248⟩,⟨(R Z3181 u64 64),Z7463,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4686,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1419 u32 32),(R (R Z5671 u106 106) u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2634,Z6784,Z2634,Z2634⟩,⟨Z3546,(R (R Z7722 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1734,(R Z5783 u106 106),Z1734,Z1734⟩,⟨(R u117 Z2742 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3793⟩,⟨⟨Z811,Z5298,Z811,Z811⟩,⟨Z1968,(R (R Z6026 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u57 Z2927 57),Z7251,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4540 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,(R Z5538 u103 103),Z1181,Z1181⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6553,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3323,(R (R Z7530 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z347 4),(R Z4720 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1497 u125 125),(R Z5707 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2665,Z6852,Z2665,Z2665⟩,⟨Z3613,Z7759,Z3613,Z3613⟩⟩,⟨⟨(R u109 Z645 109),(R Z5183 u86 86),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1815 u107 107),(R (R Z5813 u107 107) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2762 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3841⟩,⟨⟨Z938,(R Z5428 u91 91),Z938,Z938⟩,⟨Z2033,Z6130,Z2033,Z2033⟩,⟨(R u57 Z2949 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4242⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4574 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1250 57),(R Z5557 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2465,Z6666,Z2465,Z2465⟩,⟨Z3386,Z7592,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5088 u86 86) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1571,(R Z5740 u103 103),Z1571,Z1571⟩,⟨Z2694,Z6910,Z2694,Z2694⟩,⟨Z3689,(R (R Z7822 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R u14 Z668 14),(R Z5225 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u68 Z1853 68),(R (R Z5852 u112 112) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),Z7140,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3880⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2082 u112 112),Z6250,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3011 57),Z7357,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4345 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4387 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2161,Z6350,Z2161,Z2161⟩,⟨(R Z3099 u128 128),(R (R Z7422 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4659 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1343,(R Z5586 u127 127),Z1343,Z1343⟩,⟨Z2576,(R (R Z6747 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3498,Z7671,Z3498,Z3498⟩⟩,⟨⟨Z546,(R (R Z5128 u86 86) u106 106),Z546,Z546⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5771 u106 106) u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u53 Z2722 53),Z6972,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3761⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5274 u106 106),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨(R Z2907 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R (R Z4162 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5521 u103 103),Z1146,Z1146⟩,⟨Z2266,Z6486,Z2266,Z2266⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7473 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z281,(R Z4692 u127 127),Z281,Z281⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5687 u112 112),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2645,Z6798,Z2645,Z2645⟩,⟨Z3574,Z7734,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5162 u86 86) u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1760 u106 106),(R (R Z5787 u106 106) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2748 117),Z7020,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3803⟩,⟨⟨(R u65 Z845 65),Z5303,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1972,Z6046,Z1972,Z1972⟩,⟨(R u121 Z2933 121),Z7259,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4548 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,(R (R Z5542 u106 106) u107 107),Z1186,Z1186⟩,⟨Z2359,(R (R Z6566 u64 64) u128 128),Z2359,Z2359⟩,⟨Z3337,(R (R Z7563 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z361 68),(R Z4728 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u14 Z1508 14),(R (R Z5715 u103 103) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2670,(R (R Z6877 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3637,Z7772,Z3637,Z3637⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z5189 u86 86) u127 127),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u4 Z1822 4),(R Z5838 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z7078,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3860⟩,⟨⟨(R Z964 u91 91),(R (R Z5445 u91 91) u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2047,Z6150,Z2047,Z2047⟩,⟨(R u121 Z2973 121),Z7323,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4582 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1279 121),(R Z5569 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6685 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3413,Z7600,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5093 u86 86) u91 91) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u79 Z1593 79),(R Z5745 u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2699,Z6921,Z2699,Z2699⟩,⟨Z3703,(R (R Z7839 u64 64) u128 128),Z3703,Z3703⟩⟩,⟨⟨(R u14 Z672 14),Z5231,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u68 Z1860 68),Z5858,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2845 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3884⟩,⟨⟨(R u68 Z999 68),(R (R Z5469 u91 91) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2105 u45 45),Z6274,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z3015 57),(R (R Z7369 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R Z5497 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2209,Z6394,Z2209,Z2209⟩,⟨(R Z3103 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4670 u112 112) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1353,(R (R Z5662 u103 103) u127 127),Z1353,Z1353⟩,⟨Z2599,Z6768,Z2599,Z2599⟩,⟨Z3528,(R (R Z7684 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5144 u86 86) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),(R Z5775 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z6985,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3776⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5282 u107 107),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R Z2911 u128 128),Z7223,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4514 u103 103) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1158,Z5528,Z1158,Z1158⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6514,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R Z3209 u125 125),(R (R Z7482 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4705 u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1450,(R Z5697 u127 127),Z1450,Z1450⟩,⟨Z2656,Z6809,Z2656,Z2656⟩,⟨Z3585,(R (R Z7740 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5174 u86 86) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1764 u106 106),(R (R Z5800 u107 107) u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2754 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩,⟨⟨Z871,(R Z5309 u127 127),Z871,Z871⟩,⟨Z1976,Z6062,Z1976,Z1976⟩,⟨(R u121 Z2938 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4556 u106 106) u107 107),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1208 u32 32),(R Z5547 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u14 Z2363 14),(R (R Z6598 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3353,Z7576,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5058 u86 86) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5721 u103 103) u107 107),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2681,Z6889,Z2681,Z2681⟩,⟨Z3647,(R (R Z7786 u64 64) u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z5211 u91 91) u103 103),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u4 Z1831 4),(R Z5843 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),Z7098,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3868⟩,⟨⟨(R Z969 u91 91),(R Z5452 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2055,Z6170,Z2055,Z2055⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7334,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4596 u107 107) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u90 Z1325 90),Z5573,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3424,(R (R Z7629 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z436,(R (R Z5099 u86 86) u91 91),Z436,Z436⟩,⟨(R u96 Z1637 96),(R (R Z5749 u103 103) u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2704,Z6928,Z2704,Z2704⟩,Z3713⟩,⟨⟨(R u79 Z732 79),(R Z5248 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1871,(R Z5862 u127 127),Z1871,Z1871⟩,⟨(R Z2880 u64 64),Z7175,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3966⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5474 u91 91) u107 107) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2145,Z6298,Z2145,Z2145⟩,⟨Z3072,(R (R Z7394 u64 64) u128 128),Z3072,Z3072⟩,(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4416,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z5501 u91 91),Z1093,Z1093⟩,⟨(R Z2215 u47 47),Z6410,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7449,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z228,Z4678,Z228,Z228⟩,⟨Z1394,(R Z5667 u106 106),Z1394,Z1394⟩,⟨Z2610,Z6775,Z2610,Z2610⟩,⟨Z3534,Z7692,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5151 u86 86) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1712,(R Z5779 u106 106),Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z6996,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩,⟨⟨(R u14 Z773 14),(R Z5294 u112 112),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u57 Z2918 57),Z7242,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4533 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1177,(R (R Z5532 u103 103) u106 106),Z1177,Z1177⟩,⟨(R (R Z2294 u106 106) u112 112),Z6542,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7494,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4714,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1472,Z5703,Z1472,Z1472⟩,⟨Z2660,(R (R Z6838 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3591,Z7750,Z3591,Z3591⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z5179 u86 86),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1788,(R Z5807 u107 107),Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩,⟨⟨(R Z913 u86 86),(R Z5419 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1990,(R (R Z6098 u64 64) u128 128),Z1990,Z1990⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7289 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,Z4230⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4566 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1228 96),(R (R Z5552 u107 107) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u14 Z2367 14),Z6638,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z378 68),(R Z5067 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1553,(R (R Z5734 u103 103) u112 112),Z1553,Z1553⟩,⟨Z2690,(R (R Z6900 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3672,(R (R Z7802 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨(R u14 Z664 14),(R Z5219 u91 91),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u4 Z1837 4),(R Z5848 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3876⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6218,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z3001 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4611 u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u90 Z1330 90),Z5577,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6725,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,Z7644,Z3430,Z3430⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5106 u86 86) u107 107),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1644 96),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2709,Z6936,Z2709,Z2709⟩,Z3722⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z5263 u103 103),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u117 Z1903 117),(R Z5867 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2891,(R (R Z7187 u64 64) u128 128),Z2891,Z2891⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5478 u91 91) u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2150,Z6314,Z2150,Z2150⟩,⟨(R Z3078 u64 64),Z7403,(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4365 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4380 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R (R Z5490 u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2158,Z6334,Z2158,Z2158⟩,⟨Z3093,Z7414,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z180 1),(R Z4653 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u90 Z1338 90),(R Z5583 u127 127),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z7660,Z3489,Z3489⟩⟩,⟨⟨Z517,(R Z5112 u86 86),Z517,Z517⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z5768 u106 106) u112 112),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2716,(R (R Z6958 u64 64) u128 128),Z2716,Z2716⟩,Z3758⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z5270 u106 106) u112 112),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1929,(R Z5872 u127 127),Z1929,Z1929⟩,⟨Z2901,Z7195,Z2901,Z2901⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4474 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5506 u91 91),Z1134,Z1134⟩,⟨Z2254,(R (R Z6446 u64 64) u128 128),Z2254,Z2254⟩,⟨(R Z3182 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),Z4687,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5676 u107 107),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2635,Z6787,Z2635,Z2635⟩,⟨Z3547,(R (R Z7726 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5158 u86 86) u107 107) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1735,(R Z5784 u106 106),Z1735,Z1735⟩,⟨(R u117 Z2744 117),Z7009,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3795⟩,⟨⟨(R u1 Z814 1),Z5299,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R u57 Z2929 57),Z7252,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4542 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R Z5539 u103 103),Z1182,Z1182⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6555,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z351 4),Z4722,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1498 u125 125),(R (R (R Z5708 u103 103) u106 106) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2666,(R (R Z6855 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3620,(R (R Z7762 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5186 u86 86) u127 127),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5814 u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2763 53),Z7071,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3854⟩,⟨⟨Z941,(R Z5429 u91 91),Z941,Z941⟩,⟨Z2038,Z6133,Z2038,Z2038⟩,⟨(R u57 Z2951 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4244⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4578 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5566 u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2467,(R (R Z6670 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3388,(R (R Z7596 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5090 u86 86) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1581 96),(R (R Z5742 u103 103) u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2695,(R (R Z6916 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3691,(R (R Z7826 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨(R u14 Z669 14),(R Z5226 u107 107),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1854 68),Z5854,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3881⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2083,Z6254,Z2083,Z2083⟩,⟨(R u57 Z3012 57),Z7358,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4398,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1065 117),(R Z5494 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2162,Z6362,Z2162,Z2162⟩,⟨(R Z3100 u128 128),Z7424,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4663 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1346,(R (R Z5654 u103 103) u107 107),Z1346,Z1346⟩,⟨Z2581,Z6751,Z2581,Z2581⟩,⟨Z3501,(R (R Z7672 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z548 4),(R Z5134 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1659,(R (R Z5772 u106 106) u112 112),Z1659,Z1659⟩,⟨(R u53 Z2725 53),Z6976,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩,⟨⟨(R u79 Z748 79),(R Z5275 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1949,Z5966,Z1949,Z1949⟩,⟨Z2908,Z7217,Z2908,Z2908⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨Z35,Z4507,Z35,Z35⟩,⟨Z1151,(R Z5522 u106 106),Z1151,Z1151⟩,⟨Z2267,(R (R Z6490 u64 64) u128 128),Z2267,Z2267⟩,⟨(R (R Z3206 u125 125) u128 128),Z7474,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z302 u15 15),Z4694,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1438 96),(R Z5689 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2646,(R (R Z6805 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3575,Z7735,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5163 u86 86) u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,(R (R Z5788 u106 106) u127 127),Z1761,Z1761⟩,⟨(R u117 Z2751 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩,⟨⟨(R u65 Z849 65),(R Z5306 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u121 Z2934 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4550 u103 103) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1198,(R (R Z5544 u106 106) u112 112),Z1198,Z1198⟩,⟨Z2360,(R (R Z6567 u64 64) u128 128),Z2360,Z2360⟩,⟨Z3341,(R (R Z7566 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z365 68),(R Z4729 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1509,(R (R (R Z5716 u103 103) u106 106) u127 127),Z1509,Z1509⟩,⟨Z2671,(R (R Z6880 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3639,Z7778,Z3639,Z3639⟩⟩,⟨⟨(R u14 Z657 14),(R Z5190 u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1825 4),(R Z5839 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3861⟩,⟨⟨Z966,(R (R Z5447 u91 91) u112 112),Z966,Z966⟩,⟨Z2050,Z6154,Z2050,Z2050⟩,⟨(R u121 Z2974 121),Z7326,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4584 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1280 121),(R Z5570 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2476 u47 47),(R (R Z6686 u64 64) u128 128),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3415,(R (R Z7604 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5095 u86 86) u91 91) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1633 96),(R (R Z5746 u103 103) u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2700,Z6923,Z2700,Z2700⟩,⟨Z3707,(R (R Z7842 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨(R u14 Z675 14),Z5232,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u68 Z1862 68),(R Z5859 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2857 u103 103) u127 127),(R (R Z7166 u64 64) u128 128),(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,Z3885⟩,⟨⟨(R u68 Z1002 68),(R (R Z5470 u91 91) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6286,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3027 121),Z7383,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,(R (R Z5498 u91 91) u127 127),Z1087,Z1087⟩,⟨(R Z2210 u47 47),(R (R Z6398 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3104 u128 128),Z7434,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4672 u112 112) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1358,(R (R Z5663 u106 106) u107 107),Z1358,Z1358⟩,⟨Z2602,Z6769,Z2602,Z2602⟩,⟨Z3530,(R (R Z7687 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5146 u86 86) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R Z5776 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2731 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3778⟩,⟨⟨(R u79 Z752 79),(R (R Z5284 u107 107) u127 127),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u57 Z2914 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4176 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4519 u103 103) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,Z5529,Z1161,Z1161⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R Z6530 u64 64) u128 128),(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7485 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z334,(R Z4707 u127 127),Z334,Z334⟩,⟨Z1453,Z5698,Z1453,Z1453⟩,⟨Z2657,(R (R Z6817 u64 64) u128 128),Z2657,Z2657⟩,⟨Z3586,Z7744,Z3586,Z3586⟩⟩,⟨⟨Z599,(R (R Z5175 u86 86) u112 112),Z599,Z599⟩,⟨Z1765,(R (R (R Z5801 u107 107) u112 112) u127 127),Z1765,Z1765⟩,⟨(R u53 Z2755 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3828⟩,⟨⟨(R Z885 u26 26),Z5310,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1981,Z6074,Z1981,Z1981⟩,⟨(R u121 Z2942 121),Z7279,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4562 u106 106) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u96 Z1213 96),(R Z5548 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u14 Z2364 14),Z6602,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3355,(R (R Z7577 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z372 68),(R Z5059 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1530 96),(R (R Z5722 u103 103) u107 107),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2683,Z6890,Z2683,Z2683⟩,⟨Z3649,(R (R Z7790 u64 64) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R u14 Z661 14),(R (R Z5212 u91 91) u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u4 Z1833 4),(R Z5845 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3873⟩,⟨⟨Z970,(R (R Z5453 u91 91) u127 127),Z970,Z970⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7337,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4599 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u90 Z1326 90),Z5574,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2480 u64 64),Z6716,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3425,(R (R Z7632 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R Z5100 u86 86) u91 91),Z440,Z440⟩,⟨(R u96 Z1638 96),(R Z5750 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2705,(R (R Z6931 u64 64) u128 128),Z2705,Z2705⟩,Z3716⟩,⟨⟨(R u79 Z733 79),Z5256,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u53 Z1874 53),Z5864,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2881 u64 64),Z7179,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4122 u86 86)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5475 u91 91) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2147,Z6302,Z2147,Z2147⟩,⟨(R Z3073 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4417 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,(R (R Z5502 u91 91) u127 127),Z1099,Z1099⟩,⟨Z2242,Z6418,Z2242,Z2242⟩,⟨Z3158,(R (R Z7452 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z248 14),Z4682,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1403,(R Z5668 u106 106),Z1403,Z1403⟩,⟨Z2611,(R (R Z6778 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3538,(R (R Z7696 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5153 u86 86) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1718,(R Z5780 u106 106),Z1718,Z1718⟩,⟨(R u117 Z2738 117),Z6997,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5295 u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1964,Z6010,Z1964,Z1964⟩,⟨(R u57 Z2920 57),Z7243,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4184 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4536 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1178,(R (R Z5533 u103 103) u107 107),Z1178,Z1178⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6546,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R Z3237 u47 47),Z7499,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z341 4),Z4715,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1473,(R Z5704 u127 127),Z1473,Z1473⟩,⟨Z2661,Z6840,Z2661,Z2661⟩,⟨Z3593,(R (R Z7753 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z5180 u86 86),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1789,(R (R Z5810 u107 107) u127 127),Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z7058,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3835⟩,⟨⟨Z917,(R (R Z5424 u91 91) u112 112),Z917,Z917⟩,⟨(R Z1998 u47 47),Z6106,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2946,Z7298,Z2946,Z2946⟩,Z4234⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4567 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1231 u86 86),(R Z5554 u107 107),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u14 Z2368 14),Z6646,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3382,(R (R Z7587 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z379 68),(R Z5070 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1564,(R (R Z5736 u103 103) u112 112),Z1564,Z1564⟩,⟨Z2691,Z6901,Z2691,Z2691⟩,⟨Z3674,(R (R Z7807 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨(R u14 Z665 14),(R Z5220 u91 91),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u4 Z1838 4),(R (R Z5849 u112 112) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3877⟩,⟨⟨(R u4 Z980 4),(R (R Z5460 u91 91) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6226,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3002 57),Z7347,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4612 u107 107),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u90 Z1331 90),Z5579,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6727,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,Z7646,Z3441,Z3441⟩⟩,⟨⟨Z493,(R (R Z5108 u86 86) u112 112),Z493,Z493⟩,⟨(R u96 Z1646 96),(R (R Z5757 u106 106) u107 107),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2710,Z6940,Z2710,Z2710⟩,Z3725⟩,⟨⟨(R u79 Z739 79),(R Z5265 u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5868 u127 127),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2892,Z7189,Z2892,Z2892⟩,(R Z4133 u86 86)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5479 u91 91) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2151,Z6318,Z2151,Z2151⟩,⟨Z3086,Z7405,Z3086,Z3086⟩,(R (R Z4366 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4382 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1041 53),(R (R Z5491 u91 91) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2159,Z6342,Z2159,Z2159⟩,⟨Z3094,Z7417,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z186 1),(R Z4656 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u90 Z1339 90),Z5584,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3491,Z7665,Z3491,Z3491⟩⟩,⟨⟨(R Z518 u15 15),(R Z5113 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5769 u106 106) u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2718,Z6961,Z2718,Z2718⟩,Z3759⟩,⟨⟨(R u79 Z745 79),(R Z5271 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨Z2904,Z7196,Z2904,Z2904⟩,(R Z4144 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4490,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R (R Z5507 u91 91) u127 127),Z1135,Z1135⟩,⟨Z2256,Z6450,Z2256,Z2256⟩,⟨Z3183,Z7468,Z3183,Z3183⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4690 u127 127),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5677 u107 107),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2639,Z6789,Z2639,Z2639⟩,⟨Z3548,(R (R Z7729 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5159 u86 86) u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1744,(R (R Z5785 u106 106) u127 127),Z1744,Z1744⟩,⟨(R u117 Z2745 117),Z7014,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3799⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1970,Z6034,Z1970,Z1970⟩,⟨(R u121 Z2930 121),Z7253,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4197⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4544 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1183,(R Z5540 u103 103),Z1183,Z1183⟩,⟨(R (R u109 Z2346 109) u125 125),Z6562,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3331,Z7541,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z352 4),Z4724,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1499 u125 125),(R (R (R Z5710 u103 103) u106 106) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2667,Z6861,Z2667,Z2667⟩,⟨Z3633,(R (R Z7765 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u14 Z654 14),(R Z5187 u86 86),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5815 u107 107) u127 127),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2780 117),Z7072,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3858⟩,⟨⟨Z942,(R (R Z5430 u91 91) u127 127),Z942,Z942⟩,⟨Z2039,Z6142,Z2039,Z2039⟩,⟨(R u57 Z2952 57),Z7320,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4579 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5567 u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2469,Z6674,Z2469,Z2469⟩,⟨Z3390,Z7598,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5091 u86 86) u91 91) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5743 u103 103),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2697,Z6919,Z2697,Z2697⟩,⟨Z3692,(R (R Z7832 u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R u14 Z670 14),(R Z5228 u112 112),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u68 Z1857 68),Z5855,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2086 57),Z6266,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4347 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4402,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R Z5495 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2193,Z6370,Z2193,Z2193⟩,⟨(R Z3101 u128 128),Z7428,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4666 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1347,(R Z5660 u103 103),Z1347,Z1347⟩,⟨Z2582,Z6755,Z2582,Z2582⟩,⟨Z3503,(R (R Z7677 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z551 4),(R Z5135 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),Z6977,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3763⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z5276 u106 106) u127 127),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1950,Z5970,Z1950,Z1950⟩,⟨(R Z2909 u128 128),Z7220,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4510 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,(R Z5525 u112 112),Z1155,Z1155⟩,⟨Z2268,Z6494,Z2268,Z2268⟩,⟨(R (R Z3207 u125 125) u128 128),Z7477,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z303 u15 15),Z4702,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1439 96),(R Z5691 u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2648,Z6806,Z2648,Z2648⟩,⟨Z3581,Z7737,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5164 u86 86) u107 107) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1762 u106 106),(R (R Z5797 u107 107) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7026 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3823⟩,⟨⟨(R u65 Z851 65),Z5307,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,Z6054,Z1974,Z1974⟩,⟨(R u121 Z2936 121),Z7272,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4552 u103 103) u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1203 u32 32),(R Z5545 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u14 Z2361 14),Z6581,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3351,Z7567,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z366 68),(R Z4730 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u14 Z1510 14),(R (R Z5719 u103 103) u107 107),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2677,(R (R Z6883 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3641,(R (R Z7781 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z5191 u86 86) u127 127),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u4 Z1827 4),(R Z5841 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),Z7095,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3862⟩,⟨⟨(R Z967 u91 91),(R Z5448 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2052,Z6162,Z2052,Z2052⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7327,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4586 u106 106) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u90 Z1315 90),(R (R Z5571 u112 112) u127 127),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6694,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3417,(R (R Z7617 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5096 u86 86) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1634 96),(R Z5747 u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2701,Z6926,Z2701,Z2701⟩,⟨Z3710,(R (R Z7845 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨(R u14 Z677 14),Z5233,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u68 Z1863 68),Z5860,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2859,(R (R Z7169 u64 64) u128 128),Z2859,Z2859⟩,Z3886⟩,⟨⟨(R u68 Z1004 68),(R (R Z5471 u91 91) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R Z7387 u64 64) u128 128),(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩,(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4413,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,(R Z5499 u91 91),Z1088,Z1088⟩,⟨(R Z2212 u47 47),Z6402,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7439,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4674,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1363,(R (R Z5665 u106 106) u112 112),Z1363,Z1363⟩,⟨Z2607,Z6770,Z2607,Z2607⟩,⟨Z3531,Z7688,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5148 u86 86) u106 106) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R Z5777 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),Z6992,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3780⟩,⟨⟨Z758,(R Z5292 u112 112),Z758,Z758⟩,⟨Z1959,Z5990,Z1959,Z1959⟩,⟨(R u57 Z2916 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4528 u103 103) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1162,Z5530,Z1162,Z1162⟩,⟨(R (R Z2292 u106 106) u107 107),Z6534,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨(R Z3233 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4708 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1461,(R Z5701 u127 127),Z1461,Z1461⟩,⟨Z2658,Z6825,Z2658,Z2658⟩,⟨Z3587,Z7746,Z3587,Z3587⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z5176 u86 86) u112 112),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1782,(R Z5802 u107 107),Z1782,Z1782⟩,⟨(R u53 Z2756 53),Z7038,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3829⟩,⟨⟨(R Z888 u26 26),(R Z5311 u127 127),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1984,Z6078,Z1984,Z1984⟩,⟨(R u121 Z2943 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4563 u106 106) u112 112),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u96 Z1217 96),(R Z5549 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2365,(R (R Z6626 u64 64) u128 128),Z2365,Z2365⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5063 u86 86) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1533 90),(R (R Z5723 u103 103) u107 107),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2684,Z6892,Z2684,Z2684⟩,⟨Z3651,(R (R Z7793 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z5215 u91 91) u112 112),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u4 Z1834 4),(R (R Z5846 u112 112) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z7109,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3874⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2068,Z6190,Z2068,Z2068⟩,⟨Z2999,Z7338,Z2999,Z2999⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4601 u107 107),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u90 Z1328 90),Z5575,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6719,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7641,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z447 14),(R (R (R Z5101 u86 86) u91 91) u127 127),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 Z1640 96),(R (R Z5751 u103 103) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2706,Z6934,Z2706,Z2706⟩,Z3719⟩,⟨⟨(R u79 Z734 79),(R (R Z5258 u103 103) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u53 Z1877 53),(R Z5865 u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2883 u64 64),Z7182,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4124 u86 86)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5476 u91 91) u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2148,Z6306,Z2148,Z2148⟩,⟨(R Z3074 u64 64),Z7398,(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4418 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R Z5503 u91 91),Z1100,Z1100⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨(R Z3179 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z251,Z4683,Z251,Z251⟩,⟨Z1404,(R Z5669 u106 106),Z1404,Z1404⟩,⟨Z2613,Z6781,Z2613,Z2613⟩,⟨Z3540,Z7699,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5154 u86 86) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1726,(R Z5781 u106 106),Z1726,Z1726⟩,⟨(R u117 Z2740 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5296 u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1965,Z6014,Z1965,Z1965⟩,⟨(R u57 Z2921 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4185 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4538 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,(R (R Z5535 u103 103) u112 112),Z1179,Z1179⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6549,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3317,(R (R Z7511 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z345 4),Z4716,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1495 u125 125),Z5705,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2662,Z6844,Z2662,Z2662⟩,⟨Z3594,Z7754,Z3594,Z3594⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z5181 u86 86),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5811 u107 107),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2760 53),Z7059,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3837⟩,⟨⟨Z926,(R Z5425 u91 91),Z926,Z926⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7301,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4569 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,(R Z5555 u107 107),Z1235,Z1235⟩,⟨(R u109 Z2382 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3384,Z7588,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),(R Z5071 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1566,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1566,Z1566⟩,⟨Z2692,Z6902,Z2692,Z2692⟩,⟨Z3675,(R (R Z7814 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z5221 u91 91) u127 127),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1848 68),(R Z5850 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),Z7133,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3878⟩,⟨⟨(R u4 Z982 4),(R (R Z5461 u91 91) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z6230 u64 64) u128 128),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z3003 57),Z7348,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4334 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4614 u107 107),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u90 Z1335 90),(R Z5580 u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,Z7647,Z3456,Z3456⟩⟩,⟨⟨Z503,(R Z5109 u86 86),Z503,Z503⟩,⟨(R u96 Z1649 96),(R (R Z5758 u106 106) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2713,Z6941,Z2713,Z2713⟩,Z3727⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5266 u103 103),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5869,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2895,Z7191,Z2895,Z2895⟩,(R Z4134 u86 86)⟩,⟨⟨Z1023,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1023,Z1023⟩,⟨Z2154,Z6322,Z2154,Z2154⟩,⟨Z3087,Z7411,Z3087,Z3087⟩,(R (R Z4367 u91 91) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23815 ok23815)
