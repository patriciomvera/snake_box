import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s31097 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 837769596852715574) (lf 11476983971) (lf 11476983971)) (node (lf 109964384813188) (lf 8412697199984778100822) (lf 109964384813188) (lf 109964384813188)) (node (lf 909355) (lf 6936804516513626652694) (lf 909355) (lf 909355))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11476967565) (lf 13825065006) (lf 11476967565) (lf 11476967565)) (node (lf 1958095) (lf 1022407285433204758) (lf 1958095) (lf 1958095)) (node (lf 141303419314353) (lf 1153018272636338212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 927840488210939956) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 125356405981236) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388745191309338) (lf 1022438073504071728) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16443580601) (lf 8117459208518689669180) (lf 16443580601) (lf 16443580601))) (node (node (lf 102815008776339) (lf 15301927012) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 9298140900131284402234) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821465) (lf 6936804511016068513804) (lf 17248821465) (lf 17248821465)) (lf 3293449))) (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 139648580960332) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 9371981942711529554020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 1153018271965249562) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 1062952877562298508) (lf 1008923970718318638) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131956429357200) (lf 1022421579353014298) (lf 131956429357200) (lf 131956429357200)) (node (lf 2056437) (lf 8117414160427787976742) (lf 2056437) (lf 2056437))) (node (node (lf 100615985504407) (lf 1144013270459334708) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 9371981916323250487348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 1130512370738184252) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 8117459212916736180292) (lf 1007675) (lf 1007675))) (node (node (lf 14832378005) (lf 1035945571099918422) (lf 14832378005) (lf 14832378005)) (node (lf 2072765) (lf 16912449612) (lf 2072765) (lf 2072765)) (node (lf 107598678076771388835266596) (lf 1153011674090078222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326229))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 7046766631) (lf 1144034162723766362) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1022435872064864268) (lf 14564270277) (lf 14564270277)) (node (lf 8523751535) (lf 7010591498306157215776) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 117658348478550) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1135033558256893998) (lf 16174686353) (lf 16174686353)) (node (lf 14564384979) (lf 1044959918857977888) (lf 14564384979) (lf 14564384979)) (node (lf 8389566517) (lf 8117414165925346115632) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 927843786880041018) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698602655) (lf 140752723673156) (lf 14698602655) (lf 14698602655)) (lf 9445872513899808129212)) (node (node (lf 10805829787) (lf 1144039658604183652) (lf 10805829787) (lf 10805829787)) (node (lf 105015844192414) (lf 138552290541646) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108608413863) (lf 1153040261392826382) (lf 128108608413863) (lf 128108608413863)) (lf 3457315))) (node (node (node (lf 79791760605869320014184452) (lf 3228009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 12214255662) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 140752723230734) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 8117450185926272122912) (lf 1974385) (lf 1974385))) (node (node (lf 1450129) (lf 117656670355502) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 12080218164) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1022418281623388198) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023655) (lf 8117414170323392626744) (lf 2023655) (lf 2023655))) (node (node (lf 14564139161) (lf 1089612) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 117660227125306) (lf 12416622745) (lf 12416622745)) (node (lf 193520556802136) (lf 140754334580840) (lf 193520556802136) (lf 193520556802136)) (lf 17249050849)) (node (node (lf 7010483411371519295630) (lf 125354929586222) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1441185969646010400) (lf 139652607492186) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 132506789404841) (lf 1153025968144105492) (lf 132506789404841) (lf 132506789404841)) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 1144014371514466358) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 8117423158830949711894) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (node (lf 15906250917) (lf 1080977167783411758) (lf 15906250917) (lf 15906250917)) (node (lf 15101190345) (lf 1022421579084578838) (lf 15101190345) (lf 15101190345)) (node (lf 974965) (lf 1153024869706203172) (lf 974965) (lf 974965))) (node (node (lf 1243022086067363844) (lf 12080701492) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832853195) (lf 1022420481854636088) (lf 14832853195) (lf 14832853195)) (node (lf 17248755897) (lf 8560280145480326545468) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805797013) (lf 16107044871) (lf 10805797013) (lf 10805797013)) (node (lf 4094124085) (lf 9371954898024021098554) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 7969885229540465754124) (lf 827491) (lf 827491)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 14631026778) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1022398488668962828) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 8117423161029972967450) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187981) (lf 10604306478) (lf 1187981) (lf 1187981)) (node (lf 34637904994319) (lf 1035947767908483118) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107586627) (lf 140752723329050) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 1153025969352065062) (lf 2056439) (lf 2056439))) (node (node (lf 118208171532435) (lf 927841587722567734) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957911) (lf 8264979114614571089974) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553499295962) (lf 1130531062436134972) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056379) (lf 8560280149878373056580) (lf 2056379) (lf 2056379))) (node (node (lf 12684796045) (lf 1035947769988956250) (lf 12684796045) (lf 12684796045)) (node (lf 8523341883) (lf 1035945568885194828) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 6936768483318561112078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277079))) (node (node (node (lf 319495) (lf 3473761) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 1080990365010231398) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022398488803180558) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 7305757417884556427296) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 131951999639664) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (node (lf 14564384919) (lf 1022413883442593828) (lf 14564384919) (lf 14564384919)) (node (lf 2007221) (lf 8560145030894435418160) (lf 2007221) (lf 2007221))) (node (node (lf 3825475609) (lf 981886982408585274) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 9371927874227233570870) (lf 1515577) (lf 1515577)) (node (lf 17114521807) (lf 1044959921408114758) (lf 17114521807) (lf 17114521807)) (lf 14093884496544902529086)) (node (node (lf 105014166282383) (lf 1144040758250029158) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796011678) (lf 9298167932724164952142) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870068535266394278) (lf 7969669061156398088212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260709))) (node (node (node (lf 1384583) (lf 3457387) (lf 1384583) (lf 1384583)) (node (lf 3154468875) (lf 102259682132014) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939107644646129676) (lf 1022407285298987028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363561) (lf 8560181050895361425440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5570207763) (lf 123154228576302) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 1026919677798481972) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854838808) (lf 1022424878693253158) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114783959) (lf 8117450199120411656248) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707979) (lf 139646903238732) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064487963) (lf 126456320278586) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843421) (lf 6493974566855176880140) (lf 1843421) (lf 1843421)) (lf 3195139)) (node (node (lf 1297089471455625232) (lf 139648580960302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 138553498501216) (lf 13356277955) (lf 13356277955)) (node (lf 132506789388457) (lf 1153042460818767892) (lf 132506789388457) (lf 132506789388457)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599102173188) (lf 1008908581716361274) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98530627489893313900199942) (lf 9371954915616207143002) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 8117459187627968741398) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 12684927117) (lf 14630469678) (lf 12684927117) (lf 12684927117)) (node (lf 16174932113) (lf 1022438071759241238) (lf 16174932113) (lf 16174932113)) (node (lf 974947) (lf 1153042461892509732) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8412697181293080428596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569931) (lf 1022438074040942648) (lf 14698569931) (lf 14698569931)) (node (lf 1153056760913395896) (lf 8117459209618201296958) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403094669) (lf 17046683653) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 13825065036) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 7305586271203111387150) (lf 1892579) (lf 1892579)) (lf 3211535))) (node (node (node (lf 1089541) (lf 3293529) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 16107421808) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1022407284762116108) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 1153011675298037792) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593105863934074886) (lf 100066162434102) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957943850287122169894) (lf 1026943867054456878) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1153049059096592422) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 1008906381149601846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 1080963973643862070) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255887) (lf 1022435875420307518) (lf 15101255887) (lf 15101255887)) (node (lf 14020088513050675347516) (lf 8560280150977884684358) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 846764701211852940) (lf 1035951068658057312) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 1144034160575987788) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1153022669206519822) (lf 1892455) (lf 1892455)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 98961147199534) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1022408384407977998) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 7231979448788838760480) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 98965106622510) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 9371765743541136310324) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 1022424878559035428) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 8117459201921619902512) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 1035930177802911802) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 12482871354) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465285902542) (lf 1044959922616074328) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 17249067199)) (node (node (lf 105014032031895) (lf 98966650126382) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325425) (lf 131955757547606) (lf 4228325425) (lf 4228325425)) (node (lf 1908841) (lf 7231862348601457147924) (lf 1908841) (lf 1908841)) (lf 3260711))) (node (node (node (lf 1384581) (lf 3408241) (lf 1384581) (lf 1384581)) (node (lf 1532075) (lf 1008908577555300398) (lf 1532075) (lf 1532075)) (node (lf 12322920480632667160590) (lf 1022421578950361108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419363505) (lf 8560280130087163756576) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 126452897726510) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1144013269854945332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384969) (lf 140752723427366) (lf 14564384969) (lf 14564384969)) (node (lf 16577650871) (lf 7231979464182001549372) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579275) (lf 14362402902) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 8043744288718243676218) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272225) (lf 8117288045344570212364) (lf 15101272225) (lf 15101272225)) (lf 3449251)) (node (node (lf 15100813465) (lf 927840489888661556) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 138553766936676) (lf 14161600707) (lf 14161600707)) (node (lf 16175145129) (lf 7969714098252183502870) (lf 16175145129) (lf 16175145129)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1294412) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 9298185957018279116896) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1153042460952985622) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 846773498378748044) (lf 16107044910) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 123159128375440) (lf 1022405086678351898) (lf 123159128375440) (lf 123159128375440)) (node (lf 811059) (lf 7010591501604692099110) (lf 811059) (lf 811059))) (node (node (lf 10256777044238889312262) (lf 1035926879402246196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930791) (lf 9298167918430513791028) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 1022421581634715708) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8560262132181328658494) (lf 2056315) (lf 2056315))) (node (node (lf 14832328845) (lf 981902375571374166) (lf 14832328845) (lf 14832328845)) (node (lf 16980091067) (lf 15033172044) (lf 16980091067) (lf 16980091067)) (node (lf 59930430971941) (lf 6936696425724523053070) (lf 59930430971941) (lf 59930430971941)) (lf 3195157))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 1080981568917209174) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 1022420478901846028) (lf 1646791) (lf 1646791)) (node (lf 1941733) (lf 7010555469509138186272) (lf 1941733) (lf 1941733))) (node (node (lf 7600770206283894702214) (lf 113260301967438) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703081) (lf 1144037459110920238) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1022424878290599968) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8117396151526836600880) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1135007170581987382) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101190303) (lf 1022425980218163268) (lf 15101190303) (lf 15101190303)) (node (lf 141304224522429) (lf 1153049062720471132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282450497676) (lf 1035953267547095140) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911309471) (lf 117661569302606) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118798918) (lf 8117423154432903200782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553))) (node (node (node (lf 335889) (lf 3424615) (lf 335889) (lf 335889)) (node (lf 12416524453) (lf 1135006070465789998) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 1022425976594284558) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 8560145022098342395936) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 113258623778862) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8264979113515059462196) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 1044959919126413348) (lf 16577650839) (lf 16577650839)) (node (lf 7986798679) (lf 1153042462697816112) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 1135009369739460666) (lf 12416393365) (lf 12416393365)) (node (lf 12416639157) (lf 113262180548666) (lf 12416639157) (lf 12416639157)) (node (lf 1144037465017401502) (lf 140752253116508) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 17249067261)) (node (node (lf 105014031999119) (lf 113260301500462) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094107681) (lf 125358956118106) (lf 4094107681) (lf 4094107681)) (node (lf 13282160193960214593576) (lf 7010609506107596963860) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457327))) (node (node (node (lf 1646737) (lf 3506545) (lf 1646737) (lf 1646737)) (node (lf 11879669925) (lf 622638) (lf 11879669925) (lf 11879669925)) (node (lf 13893197967) (lf 1022438071625023508) (lf 13893197967) (lf 13893197967)) (node (lf 132507057856689) (lf 7010510435711887654948) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 819754097153851444) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 9371873829932193398836) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 1022421580829409328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577667257) (lf 8560145037491505184828) (lf 16577667257) (lf 16577667257))) (node (node (lf 14698111123) (lf 15033171975) (lf 14698111123) (lf 14698111123)) (node (lf 105015911276699) (lf 9298122885732774887482) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305049) (lf 6936768482219049484300) (lf 15101305049) (lf 15101305049)) (lf 3178761)) (node (node (lf 2617548835) (lf 1026919681690992692) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 139653412798566) (lf 55530505150531) (lf 55530505150531)) (node (lf 893003) (lf 7305658333195195957270) (lf 893003) (lf 893003)) (lf 3506491))))) (node (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 12215107638) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 8486484176279750525014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 7010609507207108591638) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 12684976269) (lf 963883575726948398) (lf 12684976269) (lf 12684976269)) (node (lf 1695887) (lf 1022408384944848918) (lf 1695887) (lf 1695887)) (node (lf 16175145137) (lf 8117396144929766834212) (lf 16175145137) (lf 16175145137))) (node (node (lf 10182836929063844724740) (lf 12080021509) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 126455917625396) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584816600607743361050) (lf 1044959919931719728) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443449529) (lf 1153030368875036732) (lf 16443449529) (lf 16443449529))) (node (node (lf 102815008776331) (lf 15435874309) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 9371927876426256826426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272225) (lf 7010609501709550452748) (lf 15101272225) (lf 15101272225)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 13825720398) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 9372026978707803340900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 7010609509406131847194) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1206973497100812292) (lf 126452897726469) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062952877964951692) (lf 1080981565829988398) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728595) (lf 1022424877887946778) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1153024869840420902) (lf 2007267) (lf 2007267))) (node (node (lf 118208171548823) (lf 837769595174993974) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 9372080995515052818484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 1022435875286089788) (lf 15101305051) (lf 15101305051)) (node (lf 2072827) (lf 1153030369411907652) (lf 2072827) (lf 2072827))) (node (node (lf 12684894349) (lf 1135024762902249558) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 17046683724) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 8117315068041846112270) (lf 130307766132933) (lf 130307766132933)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 1135030262003892320) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022438071088152588) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 8117396142730743578656) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 119857371734106) (lf 1140973581) (lf 1140973581)) (node (lf 131953274978448) (lf 1135039055815114798) (lf 131953274978448) (lf 131953274978448)) (node (lf 119311441748119) (lf 140752723378208) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 1153024870511509552) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 12483338298) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 8043744286519220420662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114554575) (lf 140754334285892) (lf 17114554575) (lf 17114554575)) (lf 9335178535360133824700)) (node (node (lf 88521357582479) (lf 1144039658738401380) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796044470) (lf 139651802185806) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143297191) (lf 1153042460416114702) (lf 131407143297191) (lf 131407143297191)) (lf 3178789))) (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 981884780365135918) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 140754333843470) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792662171752) (lf 8560172043696106668064) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 117653515911175) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 963869282075770932) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054346977352) (lf 1022420480646676518) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023639) (lf 1153024871048380472) (lf 2023639) (lf 2023639))) (node (node (lf 7969822190145161576596) (lf 622599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 833265998702641304) (lf 119859250413626) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 193520556802080) (lf 5903597691702104670220) (lf 193520556802080) (lf 193520556802080)) (lf 17248952545)) (node (node (lf 1318945) (lf 126454441230382) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 125359358771296) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15638257865) (lf 8117450179329202356244) (lf 15638257865) (lf 15638257865)) (lf 3408183)))) (node (node (node (node (lf 286731) (lf 3342661) (lf 286731) (lf 286731)) (node (lf 10773132748219717271556) (lf 102265185206330) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 47834058006599) (lf 9371972927815693402198) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 8560145016600784257046) (lf 1941731) (lf 1941731))) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 12685025421) (lf 1135020364117164078) (lf 12685025421) (lf 12685025421)) (node (lf 16174932169) (lf 1022424877619511318) (lf 16174932169) (lf 16174932169)) (node (lf 958563) (lf 1153025969217847332) (lf 958563) (lf 958563))) (node (node (lf 12147925139) (lf 963869285229969460) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 8855401024664405458996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 1022421581366280248) (lf 14832853147) (lf 14832853147)) (node (lf 15638143161) (lf 1153042463503122492) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805797005) (lf 16912449541) (lf 10805797005) (lf 10805797005)) (node (lf 8389107771) (lf 9298185936127558189114) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 1153042460281896972) (lf 843875) (lf 843875)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 15033679968) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 1022399588180606988) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 1153025968546758682) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 98966650126341) (lf 1171471) (lf 1171471)) (node (lf 34637770743823) (lf 1080983764853276718) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107586579) (lf 1022407286104293408) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 1153030367398641702) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 12214902838) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 9297996782744185028662) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101288663) (lf 140752723607612) (lf 15101288663) (lf 15101288663)) (node (lf 2072701) (lf 1153042464039993412) (lf 2072701) (lf 2072701))) (node (node (lf 14832279693) (lf 1035947770123173978) (lf 14832279693) (lf 14832279693)) (node (lf 4228309039) (lf 1080981565829988428) (lf 4228309039) (lf 4228309039)) (node (lf 8707908163813707907236) (lf 8117360104038119899150) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293463))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 1144040759793533030) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1022399588314824718) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7969840204539308245024) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 138549069316101) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8043600170231632674868) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 1153025970023153712) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 1008908580172857402) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 8486529194683838267446) (lf 3825655861) (lf 3825655861)) (node (lf 14430101663) (lf 140752723689542) (lf 14430101663) (lf 14430101663)) (lf 1720444884832141374)) (node (node (lf 10805829775) (lf 1144046255673950320) (lf 10805829775) (lf 10805829775)) (node (lf 4228358201) (lf 119861129461846) (lf 4228358201) (lf 4228358201)) (node (lf 8781695141208057757862) (lf 1153003977911222292) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309861))) (node (node (node (lf 1646727) (lf 3506539) (lf 1646727) (lf 1646727)) (node (lf 3959775267) (lf 927843783054671918) (lf 3959775267) (lf 3959775267)) (node (lf 12249124504285601103884) (lf 1022413882368851988) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194345) (lf 1153030366995988512) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812127763) (lf 123154362794030) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1035926877187440692) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438467608) (lf 1022425978204897318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783927) (lf 1153030368606601272) (lf 17114783927) (lf 17114783927))) (node (node (lf 1270046982567772170) (lf 981897977524863054) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 33539064422427) (lf 131953878499386) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248821469) (lf 6789122472035066576908) (lf 17248821469) (lf 17248821469)) (lf 3227907)) (node (node (lf 10805829785) (lf 819754098831573044) (lf 10805829785) (lf 10805829785)) (node (lf 13624713411) (lf 139653010145376) (lf 13624713411) (lf 13624713411)) (node (lf 15638241481) (lf 1153049057888632852) (lf 15638241481) (lf 15638241481)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 1080966175754420282) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 9371972930014716657754) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 1153030366324899862) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 15906349221) (lf 15033172014) (lf 15906349221) (lf 15906349221)) (node (lf 16175079625) (lf 1044959918186889238) (lf 16175079625) (lf 16175079625)) (node (lf 974931) (lf 8117360117232259432486) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 1026919677798285319) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 9371927873127721943092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569883) (lf 1044959920468590648) (lf 14698569883) (lf 14698569883)) (node (lf 1108019664322756792) (lf 8560181067388035842110) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12684845205) (lf 17046741118) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 963883575726948428) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 8117243010447808053262) (lf 1859779) (lf 1859779)) (lf 3244303))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 8486322021408760414342) (lf 16912728188) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 1022408384273760268) (lf 7047028805) (lf 7047028805)) (node (lf 16980517101) (lf 7010510433512864399392) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593105863866925062) (lf 102265185673274) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 1035951066443415598) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1022420480244023328) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 6936804530807277813808) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 1026920779524898870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 113261912113206) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114603735) (lf 1044959920871243838) (lf 17114603735) (lf 17114603735)) (node (lf 14020088513050675216444) (lf 1153042464174211142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990879889287708812) (lf 1080987064931844192) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705591) (lf 1135030259721961548) (lf 69823216705591) (lf 69823216705591)) (node (lf 65428391796839) (lf 7010609502809062080526) (lf 65428391796839) (lf 65428391796839)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 12080021550) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 1022413881966198798) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 7305766425083811184672) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 100064484048942) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 102266661453876) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1022425978070679588) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 1153030368069730352) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 1035930177937129530) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 963872580610654266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008926177661403294) (lf 140752723837016) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 17114783935)) (node (node (lf 10671579287) (lf 100066161770542) (lf 10671579287) (lf 10671579287)) (node (lf 4228325409) (lf 138552827412566) (lf 4228325409) (lf 4228325409)) (node (lf 62129454243941) (lf 1153011674492731412) (lf 62129454243941) (lf 62129454243941)) (lf 3309863))) (node (node (node (lf 1646725) (lf 3441009) (lf 1646725) (lf 1646725)) (node (lf 1400971) (lf 1080966172666970158) (lf 1400971) (lf 1400971)) (node (lf 1504262753983479822) (lf 1022424877485293588) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16175194289) (lf 1153042461624074272) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 138547525812270) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 113261777895476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384921) (lf 140754334040102) (lf 14564384921) (lf 14564384921)) (node (lf 17249001657) (lf 7305766440476973973564) (lf 17249001657) (lf 17249001657))) (node (node (lf 12550660251) (lf 14630469637) (lf 12550660251) (lf 12550660251)) (node (lf 94905178115550791936065562) (lf 8265105217603160948794) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2105569) (lf 1153009474932572172) (lf 2105569) (lf 2105569)) (lf 3514795)) (node (node (lf 15100813457) (lf 12080889908) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 139653278580836) (lf 14161633475) (lf 14161633475)) (node (lf 8855486620552901755048) (lf 8117288050842128351254) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 117658348077132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 9371981940512506298464) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 6936696432321592819738) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877965000868) (lf 16912449582) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131955221397648) (lf 1022408385213284378) (lf 131955221397648) (lf 131955221397648)) (node (lf 679987) (lf 7231952430489609371686) (lf 679987) (lf 679987))) (node (node (lf 10256777044238822162438) (lf 1135006071070359604) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638441930775) (lf 9371954894725486215220) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555817037) (lf 1130507972691607612) (lf 53332555817037) (lf 53332555817037)) (node (lf 1024123) (lf 1153040264614051902) (lf 1024123) (lf 1024123))) (node (node (lf 14832607387) (lf 1008923973335646294) (lf 14832607387) (lf 14832607387)) (node (lf 1548469) (lf 15301640268) (lf 1548469) (lf 1548469)) (node (lf 57731139018789) (lf 7010483402019495477262) (lf 57731139018789) (lf 57731139018789)) (lf 3227925))) (node (node (node (lf 1155205) (lf 3473755) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 1026940572411920474) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022421578413490188) (lf 14564270279) (lf 14564270279)) (node (lf 2072813) (lf 8117360113933724549152) (lf 2072813) (lf 2072813))) (node (node (lf 927820697673220230) (lf 1294341) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703057) (lf 1080989262411497518) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 1022425977802244128) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 1153022671488221232) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1135007170716205110) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 125356540198966) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603679) (lf 1022435875822960708) (lf 17114603679) (lf 17114603679)) (lf 9445872513900345131228)) (node (node (lf 990895282853150860) (lf 1035953267681312868) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866551) (lf 119860592590926) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798886) (lf 1153025967741452302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321))) (node (node (node (lf 598033) (lf 3457383) (lf 598033) (lf 598033)) (node (lf 15637749925) (lf 1144013269854748718) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 1022435872199081998) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1153025968949411872) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187981) (lf 1089582) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 140752723410980) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 1153049059767681072) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 1144016568860000314) (lf 14563877013) (lf 14563877013)) (node (lf 12416639145) (lf 8043708259921224646714) (lf 12416639145) (lf 12416639145)) (node (lf 1144034166482518174) (lf 140752723869788) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 17249067249)) (node (node (lf 10671546511) (lf 1294382) (lf 10671546511) (lf 10671546511)) (node (lf 4094042145) (lf 126458467762266) (lf 4094042145) (lf 4094042145)) (node (lf 132506789404901) (lf 1153024868632461332) (lf 132506789404901) (lf 132506789404901)) (lf 3522863))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 12685025451) (lf 117653516156974) (lf 12685025451) (lf 12685025451)) (node (lf 1695943) (lf 1044959918052671508) (lf 1695943) (lf 1695943)) (node (lf 17248952557) (lf 7969741127546529169444) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 819754097288069172) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 1022424879364341808) (lf 1794139) (lf 1794139)) (node (lf 17248985321) (lf 1153025970828460092) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627467) (lf 15033491552) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 9371909862027747311674) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961569) (lf 7010555458514021908492) (lf 123709890961569) (lf 123709890961569)) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 1080962877219536948) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55530505183301) (lf 138554572243056) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 1153012774138593302) (lf 892971) (lf 892971)) (lf 3522875))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 963870386419318838) (lf 12013887651) (lf 12013887651)) (node (lf 125357547602052) (lf 8855419057754612645974) (lf 125357547602052) (lf 125357547602052)) (node (lf 614443) (lf 8117414151631694954518) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 12685025445) (lf 1008919572671741998) (lf 12685025445) (lf 12685025445)) (node (lf 16040714383) (lf 1022413882503069718) (lf 16040714383) (lf 16040714383)) (node (lf 17248952497) (lf 7010609514903689986084) (lf 17248952497) (lf 17248952497))) (node (node (lf 1243006692703223812) (lf 12080685108) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025301) (lf 131953475846196) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 140752723509296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248887001) (lf 8117540273311982485564) (lf 17248887001) (lf 17248887001))) (node (node (lf 120409073901723) (lf 16107044869) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 8412724206189379584058) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441441) (lf 1153024868095590412) (lf 141302345441441) (lf 141302345441441)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1080977170870698062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 9372081023002843512934) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 8117414153830718210074) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 10604290094) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994343) (lf 1135024762163740718) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1022438072027676698) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7231979452087373643814) (lf 2007251) (lf 2007251))) (node (node (lf 118209782161559) (lf 837769595309211702) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091763) (lf 102266795671606) (lf 105015777091763) (lf 105015777091763)) (node (lf 16980353243) (lf 1022438074309378108) (lf 16980353243) (lf 16980353243)) (node (lf 2089211) (lf 8117540277710028996676) (lf 2089211) (lf 2089211))) (node (node (lf 14832377997) (lf 1008926172358901850) (lf 14832377997) (lf 14832377997)) (node (lf 4228341815) (lf 981902372551442508) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 1153012773601722382) (lf 128108474179749) (lf 128108474179749)) (lf 3211543))) (node (node (node (lf 122887) (lf 3408225) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 1144037461258649696) (lf 3825541157) (lf 3825541157)) (node (lf 1777865) (lf 1044959917515800588) (lf 1777865) (lf 1777865)) (node (lf 7584210991) (lf 1153022670414479392) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 125354929856612) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 1144052852273938478) (lf 1466419) (lf 1466419)) (node (lf 14564384967) (lf 140754333990944) (lf 14564384967) (lf 14564384967)) (node (lf 2072821) (lf 7969849220534656024624) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 12483354682) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698537119) (lf 1022435875957178438) (lf 14698537119) (lf 14698537119)) (lf 2089087)) (node (node (lf 105014166282391) (lf 1135033558995271782) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019321196298398) (lf 8855401038958056620110) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 135805189808295) (lf 1153049057485979662) (lf 135805189808295) (lf 135805189808295)) (lf 3195173))) (node (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 3154468899) (lf 1135007169977434158) (lf 3154468899) (lf 3154468899)) (node (lf 12249052438445024641036) (lf 1022399588717477908) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577312605488510992432) (lf 1153029267484344352) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 117656804573230) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 981883680853688372) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 1130506871703568422) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023607) (lf 8117423177522647384120) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 1105996) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 123157785346106) (lf 1531963) (lf 1531963)) (node (lf 193520556769312) (lf 6493893502061884063756) (lf 193520556769312) (lf 193520556769312)) (lf 1157564759124345056)) (node (node (lf 6509830169) (lf 131951999451182) (lf 6509830169) (lf 6509830169)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 1153029266679037972) (lf 15638257833) (lf 15638257833)) (lf 3424567)))) (node (node (node (node (lf 548875) (lf 3162439) (lf 548875) (lf 548875)) (node (lf 10773348921001831055364) (lf 12483543098) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687899719) (lf 9298239994716249522262) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056429) (lf 1153025968278323222) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 15906349233) (lf 1144027563506122798) (lf 15906349233) (lf 15906349233)) (node (lf 16175079631) (lf 1022425977131155478) (lf 16175079631) (lf 16175079631)) (node (lf 958547) (lf 1153029267752779812) (lf 958547) (lf 958547))) (node (node (lf 12147957909) (lf 981883683873701940) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 9371909858729212428340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733439179) (lf 1022424879901212728) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153056760913527000) (lf 1153049060572987452) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12684894363) (lf 16912523388) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860085) (lf 9371972912422530613306) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 1153002877996924942) (lf 811043) (lf 811043)) (lf 3293453))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 15302115428) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 1022401787203895308) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 7969885237237047148570) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 98966650789940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1135026961187029038) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 1022408385615937568) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1153040263003439142) (lf 2023635) (lf 2023635))) (node (node (lf 118209782210711) (lf 981884783251111990) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 12214435894) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114603739) (lf 140754334220348) (lf 17114603739) (lf 17114603739)) (node (lf 68727329366109) (lf 8117540278809540624454) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832607381) (lf 1135026961925505114) (lf 14832607381) (lf 14832607381)) (node (lf 8523341879) (lf 1135024762163740748) (lf 8523341879) (lf 8523341879)) (node (lf 9003056068993060733092) (lf 1153018271159943182) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326231))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 1135039058096914544) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 8117414157129253093408) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 138549069406332) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 1022420480512458788) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 8117450194722365145136) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155865) (lf 1026922978548154426) (lf 5973155865) (lf 5973155865)) (node (lf 3825655849) (lf 9371972910223507357750) (lf 3825655849) (lf 3825655849)) (node (lf 17114521759) (lf 140754334302278) (lf 17114521759) (lf 17114521759)) (lf 1720444884832075838)) (node (node (lf 12819112095) (lf 1144052852743716988) (lf 12819112095) (lf 12819112095)) (node (lf 4228358193) (lf 123159664394326) (lf 4228358193) (lf 4228358193)) (node (lf 9076843046387410583718) (lf 7010483405318030360596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162407))) (node (node (node (lf 1187973) (lf 3285391) (lf 1187973) (lf 1187973)) (node (lf 3959775243) (lf 12482723886) (lf 3959775243) (lf 3959775243)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 8117540257918819696672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 125353251864622) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 1080962874132234292) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054346862616) (lf 1022438072832983078) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16577781975) (lf 8560280143281303289912) (lf 16577781975) (lf 16577781975))) (node (node (lf 1270064574753816586) (lf 1135020364855738446) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124558541550665770) (lf 138550948364346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304993) (lf 6936696424625011425292) (lf 15101304993) (lf 15101304993)) (lf 3260675)) (node (node (lf 10805829777) (lf 837768497341087796) (lf 10805829777) (lf 10805829777)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 15638241449) (lf 6936696430122569564182) (lf 15638241449) (lf 15638241449)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 12148088997) (lf 1135009371282964538) (lf 12148088997) (lf 12148088997)) (node (lf 98531217821732469624815622) (lf 9371981937213971415130) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 1153040261929697302) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 15906152589) (lf 15301640238) (lf 15906152589) (lf 15906152589)) (node (lf 16175079569) (lf 140752723296278) (lf 16175079569) (lf 16175079569)) (node (lf 974899) (lf 1153018272770555942) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 1026919680147488820) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1499191) (lf 8412724202890844700724) (lf 1499191) (lf 1499191)) (node (lf 14698504347) (lf 140752723574840) (lf 14698504347) (lf 14698504347)) (node (lf 1153056760108089528) (lf 1153030369009254462) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14832328853) (lf 17046683655) (lf 14832328853) (lf 14832328853)) (node (lf 1548475) (lf 14362001484) (lf 1548475) (lf 1548475)) (node (lf 1859747) (lf 1153003977508569102) (lf 1859747) (lf 1859747)) (lf 3260687))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 1035927981128999046) (lf 17046945918) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047159881) (lf 1022413881831981068) (lf 7047159881) (lf 7047159881)) (node (lf 1974509) (lf 6789194540624220913696) (lf 1974509) (lf 1974509))) (node (node (lf 113810124955787) (lf 102265185689658) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719401) (lf 1080987063388209198) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 1022421579755667488) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 7010591507102250238000) (lf 2056371) (lf 2056371))) (node (node (lf 7896026205551489900678) (lf 1035927978779656246) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642841239) (lf 117659958689846) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255839) (lf 140752723623998) (lf 15101255839) (lf 15101255839)) (node (lf 14020088513050138345532) (lf 1153042465382170712) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282853200020) (lf 1135030259721961479) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705583) (lf 1144037459110920268) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029942616103) (lf 8117414147233648443406) (lf 61029942616103) (lf 61029942616103)) (lf 3277083))) (node (node (node (lf 204807) (lf 3359079) (lf 204807) (lf 204807)) (node (lf 15637749927) (lf 981883680853491758) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 1022418280012775438) (lf 14698537163) (lf 14698537163)) (node (lf 17114734831) (lf 7969849211738563002400) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187983) (lf 100064618266670) (lf 1187983) (lf 1187983)) (node (lf 12550856883) (lf 7896044232040197341236) (lf 12550856883) (lf 12550856883)) (node (lf 16577650887) (lf 1022435873675477028) (lf 16577650887) (lf 16577650887)) (node (lf 8523800663) (lf 1153040263674527792) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 1080966174210916410) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974313) (lf 1135009369000869946) (lf 101717107974313) (lf 101717107974313)) (node (lf 1144037465285902494) (lf 140754334449752) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 17114718399)) (node (node (lf 10671579279) (lf 102265185058862) (lf 10671579279) (lf 10671579279)) (node (lf 4228259873) (lf 139652339056726) (lf 4228259873) (lf 4228259873)) (node (lf 62129454227497) (lf 1153012774004375572) (lf 62129454227497) (lf 62129454227497)) (lf 3408175))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 1135009369000722478) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 1022425976996937748) (lf 13893198023) (lf 13893198023)) (node (lf 141303419347177) (lf 1153049058693939232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403111059) (lf 139646903238702) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 8043708256622689763380) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272265) (lf 1022418282294476848) (lf 15101272265) (lf 15101272265)) (node (lf 16577798361) (lf 7969849227131725791292) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698143899) (lf 14630838362) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124557991190806554) (lf 8412679170193105797178) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843361) (lf 1153011673955860492) (lf 1843361) (lf 1843361)) (lf 3547567)) (node (node (lf 1008894837821472912) (lf 963869286907691060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 1153009475603660822) (lf 909421) (lf 909421)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 119857371365452) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9298240000213807661152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 7010483408616565243930) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (node (lf 1062946280492531852) (lf 17046683694) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 131956429406352) (lf 1022413882771505178) (lf 131956429406352) (lf 131956429406352)) (node (lf 111830139851395718072385586) (lf 8560118003799113007142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 100615582834835) (lf 1135006071204577332) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 9298185932829023305780) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 1022424880169648188) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040507) (lf 1153042463637340222) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1026938371845161046) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 15435874380) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 8117288046444081840142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 1035947771666677850) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1022424876948422668) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1153018272367902752) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 1294469) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11216124826914795094032) (lf 1144039658134208558) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 1022435873407041568) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 7010609521500759752752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 1144014369836744758) (lf 2214797335) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698602703) (lf 1022438074846249028) (lf 14698602703) (lf 14698602703)) (lf 9445872513900345131196)) (node (node (lf 88521357615247) (lf 1135032459349426276) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866527) (lf 123159127523406) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 1153029266276384782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089))) (node (node (node (lf 598041) (lf 3539303) (lf 598041) (lf 598041)) (node (lf 12416589993) (lf 100060658843694) (lf 12416589993) (lf 12416589993)) (node (lf 981897982089117834) (lf 1022438071222370318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718415) (lf 7305793446681575456800) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 1105966) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 9371783757939645825076) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 140754334023716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7010609525898806263864) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 12416639129) (lf 8265069188806141919290) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 140754334482524) (lf 1843297) (lf 1843297)) (lf 17249067233)) (node (node (lf 12819095703) (lf 117658348077102) (lf 12819095703) (lf 12819095703)) (node (lf 3825606689) (lf 131956025983066) (lf 3825606689) (lf 3825606689)) (node (lf 15638257893) (lf 8117423157731438084116) (lf 15638257893) (lf 15638257893)) (lf 3309873))) (node (node (node (lf 1646745) (lf 3424627) (lf 1646745) (lf 1646745)) (node (lf 11879669901) (lf 138546787221550) (lf 11879669901) (lf 11879669901)) (node (lf 16040714439) (lf 140752723279892) (lf 16040714439) (lf 16040714439)) (node (lf 16175177905) (lf 1153012775078117412) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 119858847760436) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388745191374922) (lf 1022425978875985968) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17248985273) (lf 8117450201319434911804) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698111115) (lf 15301640197) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8265123232001670463546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821469) (lf 8117360102938608271372) (lf 17248821469) (lf 17248821469)) (lf 3227913)) (node (node (lf 11208532131) (lf 1135006072748081204) (lf 11208532131) (lf 11208532131)) (node (lf 11953832472922519257092) (lf 139654083887216) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 8117360108436166410262) (lf 909411) (lf 909411)) (lf 3350935))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 1080963976731164726) (lf 1351717) (lf 1351717)) (node (lf 125357748953220) (lf 8855446079352376918102) (lf 125357748953220) (lf 125357748953220)) (node (lf 109412288176133264657432618) (lf 1153024868766679062) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 11879620749) (lf 1035941170838618158) (lf 11879620749) (lf 11879620749)) (node (lf 13893165199) (lf 1022420479572934678) (lf 13893165199) (lf 13893165199)) (node (lf 9445818464107210014896) (lf 8117414159328276348964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182836929063844724740) (lf 12080021511) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853203) (lf 140754334122032) (lf 14832853203) (lf 14832853203)) (node (lf 17248886969) (lf 1153040264479834172) (lf 17248886969) (lf 17248886969))) (node (node (lf 8043618172539877081226) (lf 16107217008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 9298167921729048674362) (lf 1548349) (lf 1548349)) (node (lf 17248821409) (lf 1153025967607234572) (lf 17248821409) (lf 17248821409)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 14362591318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 1022395190134030348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 1153024869035114522) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155211) (lf 10603577351) (lf 1155211) (lf 1155211)) (node (lf 26941189316623) (lf 1008926169741606958) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 1044959918455324698) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 8117423167627042734118) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 100064618446902) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 1044959920737026108) (lf 16980386013) (lf 16980386013)) (node (lf 2056411) (lf 1153040265016705092) (lf 2056411) (lf 2056411))) (node (node (lf 14832607393) (lf 1026940570868416602) (lf 14832607393) (lf 14832607393)) (node (lf 4228341807) (lf 1026938369496236108) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 6789194530728616263694) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227927))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 1135032461027147876) (lf 7046766629) (lf 7046766629)) (node (lf 1908937) (lf 140754333827084) (lf 1908937) (lf 1908937)) (node (lf 8523735143) (lf 7010609512704666730528) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 126454441500774) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 819754093328646196) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 1022408385884373028) (lf 16577667287) (lf 16577667287)) (node (lf 2007269) (lf 8117423173124600873008) (lf 2007269) (lf 2007269))) (node (node (lf 5972893717) (lf 963872583899070522) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114554527) (lf 1022438074980466758) (lf 17114554527) (lf 17114554527)) (lf 1720444884832141422)) (node (node (lf 10805829783) (lf 1144040758115811430) (lf 10805829783) (lf 10805829783)) (node (lf 139650796044446) (lf 8855446074954330406990) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 5903633724897170210836) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227941))) (node (node (node (lf 1253511) (lf 3391851) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 1144014369366392878) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153036) (lf 1022405086275698708) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171696) (lf 8117459193125526880288) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812111379) (lf 119855693643822) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1008905279020564532) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549291054346977304) (lf 1022421580158320678) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17114783975) (lf 1153025970560024632) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707987) (lf 117656804573260) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305049) (lf 1152999579327774732) (lf 15101305049) (lf 15101305049)) (lf 3162371)) (node (node (lf 6509830161) (lf 138549069316142) (lf 6509830161) (lf 6509830161)) (node (lf 4765294659) (lf 131956428636256) (lf 4765294659) (lf 4765294659)) (node (lf 16175145189) (lf 1153030366190682132) (lf 16175145189) (lf 16175145189)) (lf 3473719)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 981886983952089146) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 9298167939321234718810) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 7969885235038023893014) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 15906250893) (lf 14362001454) (lf 15906250893) (lf 15906250893)) (node (lf 15101190289) (lf 1022435872735952918) (lf 15101190289) (lf 15101190289)) (node (lf 958515) (lf 1153040262869221412) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 1008905281637974068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8265123228703135580212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439131) (lf 1022425979412856888) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153056760913526968) (lf 1153029269497610302) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14832378011) (lf 16912539772) (lf 14832378011) (lf 14832378011)) (node (lf 8389107765) (lf 9372080998813587701818) (lf 8389107765) (lf 8389107765)) (node (lf 1876195) (lf 5903633721598635327502) (lf 1876195) (lf 1876195)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 15436333158) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 1153042461221421082) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 98966650806324) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 61027123585063) (lf 1144034160575987758) (lf 61027123585063) (lf 61027123585063)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1153042462026727462) (lf 2023603) (lf 2023603))) (node (node (lf 6715326495144419672198) (lf 1008906381015384118) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 963870381587398710) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101288607) (lf 1022424880303865918) (lf 15101288607) (lf 15101288607)) (node (lf 14020088513050675347548) (lf 1153040265150922822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832607373) (lf 1035951068523839584) (lf 14832607373) (lf 14832607373)) (node (lf 8523341871) (lf 1144031961552699468) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 8117396132835138928654) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 1144046257351671920) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1022407284896333838) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 1153024869437767712) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 98964972404782) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 8486322028001467220020) (lf 12550840499) (lf 12550840499)) (node (lf 14430134471) (lf 1022421580024102948) (lf 14430134471) (lf 14430134471)) (node (lf 16443547829) (lf 1153029268558086192) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 1026922978682372154) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 9372080996614564446262) (lf 3825639465) (lf 3825639465)) (node (lf 17114456223) (lf 1022438076188426328) (lf 17114456223) (lf 17114456223)) (lf 14093884496544902529086)) (node (node (lf 87421577519247) (lf 1144052852877934716) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228358177) (lf 125358687682646) (lf 4228358177) (lf 4228358177)) (node (lf 9076870067985174806694) (lf 7969714097152671875092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227943))) (node (node (node (lf 1253509) (lf 3375473) (lf 1253509) (lf 1253509)) (node (lf 1400995) (lf 963872580610506798) (lf 1400995) (lf 1400995)) (node (lf 1504262753983479878) (lf 1022420479438716948) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 17248952559) (lf 1153040262600785952) (lf 17248952559) (lf 17248952559))) (node (node (lf 10403094675) (lf 126452763508782) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 1135006070465986612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 1044959919260631078) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 1153042463234687032) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579283) (lf 1144027563976278094) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 139650460008506) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843417) (lf 7010483400919983849484) (lf 1843417) (lf 1843417)) (lf 3416479)) (node (node (lf 15100813471) (lf 98966650322996) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 131956697071716) (lf 13624729795) (lf 13624729795)) (node (lf 16175145161) (lf 7010483406417541988374) (lf 16175145161) (lf 16175145161)) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 15369314469) (lf 1144016570537721914) (lf 15369314469) (lf 15369314469)) (node (lf 118210990497987) (lf 9372081016405773746266) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958091) (lf 8560280124589605617686) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 15906349197) (lf 15435874350) (lf 15906349197) (lf 15906349197)) (node (lf 131956429406408) (lf 140754333909014) (lf 131956429406408) (lf 131956429406408)) (node (lf 811091) (lf 6936804525309719674918) (lf 811091) (lf 811091))) (node (node (lf 84023517546404981246148614) (lf 1035926879268028468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 8855446060660679245876) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224362949183415074970) (lf 140754334187576) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153055660596461752) (lf 8117540274411494113342) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12684845197) (lf 17046757502) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 14630469708) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (lf 3178773))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 1035927981061849222) (lf 1008923974879150166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 1022418279878557708) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 6936768493214165762080) (lf 16980484325) (lf 16980484325))) (node (node (lf 711647915559436422) (lf 10604306508) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703087) (lf 1135030259721961518) (lf 7583703087) (lf 7583703087)) (node (lf 981902380672499858) (lf 1130507970812559392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 7969822198936891752496) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114603727) (lf 140754334236734) (lf 17114603727) (lf 17114603727)) (node (lf 114852565098911132447113276) (lf 1153049062452035672) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282853200012) (lf 1135030260460388448) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216672815) (lf 1144052852273938508) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 1153024868229808142) (lf 57731273252903) (lf 57731273252903)) (lf 3178785))) (node (node (node (lf 204817) (lf 3408231) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 1008905279020367918) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 1022424877082640398) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 8117423164328507850784) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 102263507337262) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 8043618184630142189620) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 1022438072698765348) (lf 14430036119) (lf 14430036119)) (node (lf 8523800631) (lf 8560280138883256778800) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 1135009369605242938) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974297) (lf 1144016568389828666) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144037465285836958) (lf 1044959922884509788) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 9445881521099734106302)) (node (node (lf 12819095707) (lf 10603823150) (lf 12819095707) (lf 12819095707)) (node (lf 4094107697) (lf 123159932829786) (lf 4094107697) (lf 4094107697)) (node (lf 13282160193960348811304) (lf 1153018271562596372) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3440943))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 1144016568389681198) (lf 12550758539) (lf 12550758539)) (node (lf 1695947) (lf 1022435872601735188) (lf 1695947) (lf 1695947)) (node (lf 16175177961) (lf 6789149506826970382372) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 139647037456430) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 8265069185507607035956) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 1022420481317765168) (lf 15101272217) (lf 15101272217)) (node (lf 16577798329) (lf 8117423179721670639676) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627475) (lf 15033171973) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 8855401027962940342330) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821409) (lf 6789194529629104635916) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 1335331) (lf 981883685417205812) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 138553901154406) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 6936723451720333836310) (lf 893027) (lf 893027)) (lf 3473723)))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 131951999451212) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 9372081019704308629600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 8117288053041151606810) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877965000844) (lf 981902372551442478) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1080987069697294480) (lf 1022420479841370138) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2023669) (lf 7010609516003201613862) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 1144013270325116980) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 9371972909123995729972) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605901) (lf 1022425979681292348) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 1153049060707205182) (lf 1007707) (lf 1007707))) (node (node (lf 12684894357) (lf 1035945570965700694) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 16107044940) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1153009475066789902) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461))) (node (node (node (lf 1351813) (lf 3539291) (lf 1351813) (lf 1351813)) (node (lf 3825541159) (lf 1080983767940464730) (lf 3825541159) (lf 3825541159)) (node (lf 1646789) (lf 1022425976460066828) (lf 1646789) (lf 1646789)) (node (lf 7584211047) (lf 6936804522011184791584) (lf 7584211047) (lf 7584211047))) (node (node (lf 927828394254614662) (lf 1294471) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16174686377) (lf 1080990361923141678) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713690646) (lf 1022438072430329888) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389566565) (lf 7969840213335401267248) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 1144014369970962486) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114554583) (lf 1044959921273897028) (lf 17114554583) (lf 17114554583)) (lf 9445872513900345000124)) (node (node (lf 105014166282395) (lf 1135032459483644004) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551833759) (lf 131955220676686) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407277777095) (lf 1153030365788028942) (lf 131407277777095) (lf 131407277777095)) (lf 3359011))) (node (node (node (lf 598057) (lf 3211625) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 927841584031383598) (lf 15637815465) (lf 15637815465)) (node (lf 51132458688581) (lf 1044959917650018318) (lf 51132458688581) (lf 51132458688581)) (node (lf 1144046262788341966) (lf 7969876233336327274528) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1319057) (lf 117653515911173) (lf 1319057) (lf 1319057)) (node (lf 6863008549520194945170) (lf 927840484519936052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1022413883576811558) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 7969840217733447778360) (lf 2089207) (lf 2089207))) (node (node (lf 14563942553) (lf 622597) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 8412643141396086767674) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800609) (lf 140753059471464) (lf 53332555800609) (lf 53332555800609)) (lf 17249050865)) (node (node (lf 12819095695) (lf 119857371365422) (lf 12819095695) (lf 12819095695)) (node (lf 1441185969646010416) (lf 138553095848026) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16175145191) (lf 8560145015501272629268) (lf 16175145191) (lf 16175145191)) (lf 3424565))) (node (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 12684976293) (lf 139646433067054) (lf 12684976293) (lf 12684976293)) (node (lf 13893165199) (lf 1022405086409916438) (lf 13893165199) (lf 13893165199)) (node (lf 17248952553) (lf 8117360116132747804708) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 837768495797583924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388745191374874) (lf 1022435874480783408) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16443580633) (lf 1153029269363392572) (lf 16443580633) (lf 16443580633))) (node (node (lf 14698373275) (lf 15301640199) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 8412697184591615311930) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 1153018271025725452) (lf 15101304993) (lf 15101304993)) (lf 3260681)) (node (node (lf 12013838499) (lf 1144013272002838580) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 139654889193596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 1153018271696814102) (lf 909387) (lf 909387)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p31097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253c4a68cc520d7037c040506997161f1439490691a5a0e2c4a7894d20b941a65c589bd137e417242fc7c50d521a843878d2d1a2e0f5c42f506581520a7a5c5c7c50d521ca435090611a5a2e2c3888d1702be0f646624b8b8bce0d848328b8b07122c72832c3610bce2b6e1c7838b15b5418635486a10e1a058438747c58f8a41848328bf08f8b1a8435487c50e1e345c34183dd1a0d2fb67c4877a90bf1a0c68347c58f8a177c8308bf110be2fb4832ccc5034e41927b8c041080d2fb668383870e4a1c6439490650a322d9c5f98bed07aa3dc4807477f8efe0414436879ca0cf13b47dec0611f7a20ba832c7271aba2f6428f8b9a90bf1a0c3e2d0610e4a1aa430a86a10cc21a1c386825d01c211140b090631ac20a2c1428c4719ba00cc12390650bb2217c44287c50422083417081f906c633cc1958f9b1a6e0ebc4765065885e10cc6a68d4300a6010404047c790fe1f1a831c9c113860202830c6b10c2a1a842f38687050a16a282fc0d50101417616080809e873d0c1ef483d82c202023a7c6d5094a13fc41e884d0ff2227c1b886010e9d416e81e85170c4612d4259827304de00ba82cc1731e970e547a550578e4a1b9c32c8756a0ab09ac105474d8e3e1d32829c0dd03e9209e4408826904b21344124f478c821b547a3505182c209740708080a09f20143fd485b90ee216a7e8c6071fa21fda7e7c72107663f3a3a6c3a90e99413620e85c6a09722543f890498e3a1d2434a836ca08f3ddc44350458e420e947e75043894a13f2820c88b108916f62c585bca07f1b4c3238746a07b186c35b8516a077103c2dc50398ba6199281bc44301013fe63948f3d07063cfc16d82dd1ff11ebe44187aea06b3ef40304f3d8e52188413a82771e791fbe42087ee906b190441a50338c821d1a434c8690c0d40c638d86d50e951dbe3b788889fc71c7c227862f1fc53fce35f87778eee221c39848358e3e212c41a8ff2a05f05cc80f4835906a1d1c3bb8689110e1cba816c89710693fce38f850109fe17fc7f9502b8e3a1d32814c64d0e99409e444888b1001409632b8f9ca0471b5c3a5484b8e36225444c87770ede221c41b90228ee71dcc42550238a0213fc2fc868d0e5d408607a8136a03f1ca416a83b906fd4076378812d068d406e41a877710de199a80cc64f0e3a1b5c1db8748a02f195c311501588ae114c01750138e3a1cbc808c7db201f1c7436986470e9140362c8865b083a1bb42e7500b84aa093c2d44f479e8e1d1a432c83510ca13f434b8606a0131ddc4328606a00f16442ca8230a00b1dcc41e4fe58e523f92801c62f0a3e400638e8ffd0e5e3ffe4438777106a22547b04ffd88a2193438e86890d1a1d1c24e84fc9ff7222c41b4ff988b61164017449d893a20da7fbc3970c760a6a7facfd711353fce34987469fe3164c2ca802e9fdf1b543a34fed911e206e43b881a9fd706040c1802e9fd3222444588709fcf3d044374fe587321d0a7f1c8990ede20dc44a8777110e147c397868d09f93f863208fdf8e3a1d227eec39505353f6e2c786391f393f0e378812d06811f6e7e388948eeb1dd43ed47718e3a1d3c44d87710fca22643b787f304ce0b2c7e1836d1fb30f5c19047d78fae3f5e44088589fab099c1584fd3872a0df2433c8670c0d16f620785bc9f871d3c7e182b09fa321dc4344fcf85960db23a3c71d0e8d3f3644a889710293f2e13382b705613f2641a8fc7912e221a7e2c8770fb13f0e3ec887711393f06076810e9f7f01441174fbd90da1dfa7ddc3e908413ee601f824f03fa086a189c32d06c50c2618486a706253ede0288251045d3ed63cc8fb3910a1ee27d8c0f301e21af27d7c2cf06f93eb609786f102613eae16683409f53130426386bc9f4f00f40ac80809f2f170421e8f969f4b16442e186229f471b241864fa180a209bc1184e699ca610bc72c4e6384a2093c14d4e5d9cba39a42158e629cbb10bc2198e5c9f3f10e423d84249f3b1ca413886229f2f01447cb4f9b80a2094c0404f998a2a188a7cbc233005a108a7cac43908f6127a7c9c67f09413e46029843d01013e3e2c887250dce1af27c6c6c906213e2e0ce81a306213e2644287c49f0b093c7c24f8782ba07d27c2c05103fa08ca406c88310193e0e3bb88870e6d3e0613882a103320e0a7bfc7230c6e1b2c39e4f7d888e02027bdcf7b0e6e221c3bb87f110f60db4301869c9ef717dc2fd869d06da21f444087f49ef301d427c4f77912e1fc21bac71d05961b5c1ba8f570e913dd67ae8560893b1dbc44c4497892e01e424e4f73889a119a7b8c89511321ddc3b788870fe61ccc3478f5a9edf1c741da864f04ce1d347ab83709edb0d2c1f04f6b859e0c427b4c7230c760e84362873c9ecf163c2d34f658f4e21fc3c94f638de21af27b0c71d0c9a11443a3869309f9200e3ba88029ebf11043864f5d9e82210a7adc7350bf60db27acc71d1eb13d4e38e8f530eee221c7a787f30ede22647acc74b0e9a1a242fa87309e9f0dbc3478f4e9eaf22647aac88b0fe53d4e38e87f1112a0dbc34a874a9ea30b241b64f4f86e217ec3984f4d8e3a20d441b87770ede221c44c872f0bea1d1a7a5c27107013d2616a83c89e8f181c44c88679116219a7a2c3e9086e1b1c2014f438ffe3d0644b88949e7f145c35d83829e7b145c25984b5005d3cee226840f08dd) (ReplayFast.packedGroup 6 0x348430a893d078623d44e383ab1d31185636f8e9d07460f042a6854f03ae018c0398019084601bc170807106c6185446988ef11c223641a5840f1dd518561c786c10e3600f401d86150e6614640d94615910e185444b893512a21fc43f2c26720891cce38d87328c2b22344438881112e1f943f8859d12461b6c11190808b3b099c7a843e38bbe1b847c1403185c2263438d80411a6e1b94018859d1a420f8c476894d15b625a430a43e383c6263431586c10e3600ec01f838f12d2375439888871112225c44587f110020f8c159829d08ee098c7a889508b3b101c37280310ff6010469b89c1080e00c4372859d0ff701bc03687d99d3a07342ba81f48eef09ec311459d931a0e3c690862b0d821c6c47a895b04ce0b241d3877680631b944c6871b008234dc203803111da0e3c2ce89c1075e1854690894c8c2b193c0208d3704ce0b241b687f70ff621dc40287d91142403c4dc85df1f0611dc10e82b30561167674e83bf118911de2ef82e38ca61a1a018c98d05c6348423b89690c561624360871b007a00ec018803f008219841c78dd51c623a346e98d750e62050c064888f111221dc44588531002167c2e884331d360acc1ef834f0bae2184431887f10821e243c080a30002018223bc4070dca11dc74e899288ef101c4c682e31a42264c1df838f0c561624360871b08ee174467944778b3a195403680731d3609ec311847721121262171c98d080e0b8c30a484f894a13fa30ac6e51d3a18ac360871b071e22cc30a884f0bbe271c4778951075e193c6f5c26712df1cc47e3904a909f0e3c38d8041109e25a46f5484f9d360acc74e804111ea256c1d3896f04f6213c77c4deb9e3e166c787482390ee208a459c38f0dca3a7431586c10c2a375447a895b11660e9c74d85d108bd37568088969875e0ea446b48b3871e18ac2c4871b008223d44ad83a7211a117c13d884f8b363bc230ac2d504e23f4a171c98d0c561b0438d83a31bd6177c17188ef071e3484849895085c701c403180171bd6177c11885d10746263431586c10e3601b401e803b00260e3c8088d2108be0efc05b859d0c2a098c13d884f0366146439b8887112e1fc41718dd71b1a375415388a485c70e3c38d82e306da22ca427c06d002a004c03981870a5a150c24c459d807a00ec00a8013037606c4285818688bf18ac2c486c10e36256c84388f504ce0b241b687f1112e213c443859d0e6e117c4b44deb931a42442cd8e9b05660e8c315803d071e1b0438d908f1bd5424e13382c90eef0db43bb87f0a1233a6c15983a30c5600f4020838f0d821c6c6f2908f8e620ba47d2c89310060f7a4b7c95b138e23d413382c906da194c2e38f831f4a1fdc23a821d10ee25bc3ec86510561404638d90110e614236843844b211719cc311508988ee004c00c852d08b9421e4ad88f504ce0b241b690858c963f4283ec6c920f93a66111834b1d31420e167839306214206163834b064141fe7e287f6a0fb00f401f82cd06b20c3a83dc23b19dd255e1ca89569a4300ec01f82711a413a7632a87569d3700ec01f86870c320a7273bc03f008239dc74e859b1d353e0e32985c88fff3ddc3ff4d558dc613bc3864d378b1e34da42cc859110220826a6c2d5067d34de36385e70b4d34861ca82a08c2b00fc01d8d20880f101c01d803f0c2a187c690c6830539345e43b885290cb3e0c432477d90fe1df40304bed80c22fb41054cf38b3e1cc4662c8511102223264bc153010126fe69084ea8f4720a438cc8830f451ace42d883a8d53057438c44078c2a26fc20386a90d42345c38886830be2341c359808102ba0d7464b8cc48eff1dfc0304ce583d233943d34c978e4a1ca41e183d51a6d1ace6aa8d070d661aa4027804d00a2014c64b8c6319e6353426e82a70976239283bcc47020a1f164158799910a1e62203c9bf0f8a185468b80db01be12542034bb58a3e2ed2623c43109d9101e2cb8d55198a101c6234d4380c2028c4a9877a880f1c9c20385291a863574230855f1731345e341870b20ee037c68b907b1a0d41e628e9078a0ef1c2c34185f11a2e341c83b808102be41ee1ee8cc4a0f3147c5cc5077809a014402786a90d6a0d0c68b8d07192e318c679831d054e235283ac0e5022941ce5ef8be90a362e827d9c155025d1e1e7d98786a0e312540404b8b87522e2a5a7c3a5169d41be191906d9136418644087e49ac31b0c43ec88110fa1a72416c87f105934a63db878f91061e3a690c82d19cb21fc3dd4b2b87520eb45954cdd90b61fda5c5c3a71589254e4428786929f04b41a1485f82be1c6606e80808c2b1f144df86b10d52185435086870e1e418412e80e10e32253c0408f9b00a6172442f89c48e331c644a7c03f0082358466e859b1a851c6607086a10d521c3c12e82b320c202047cd86150d621aa42e480530d7e18ac350870f06921c9438c872910be254c4e4838b07520f7c813873090bf358467985b71a991f164df86b10d52185435087c51716217c2f386870b4e1c3c2d4825d01c201040408f9b129e1ca4696838f0716086447f494f8c2a1ac435485c900a61ca44e28959129e0e2410c891c929f34a467285b71a41217e4df861510be253c834c25d0be21a1a4dfc6a90d4217bc4dec4450e19253e5c587c50c3e41a44a789bd137e4194040494f8e5234b4683838b07b6)) (q (ReplayFast.packedGroup 6 0x21fc3b547cf90fe1f3a3d3c87f0f4d1e6e43f879a900b21fc40747e9900a1fa23f0c8050fc12076426881c906721dc43441fb90ee07ea409c87710e91f7e44087de9017220442847fd8ffa202a403c7fd10651f763fe88128fa7210443147cd90821f723e5c8410fa51f0642087ca8ed322143b447bf910a201a3d8c8850f611d9e44187668f07220c3e6469d90f61a72303c86b0c0d07ee3e081fa8f031efc0fd40618f0601823bdc78100c11de63bd80608edb1de403040118eda00423b5c76b00211da63b48010906f226444588370a093bae38e902886db1c841b6436f8e420dba1b9c72106e51cbe38d872e8e6f1c6c39b47358e361cd2280c71f0a01141638f850489fb1c7c27e44ff8e3e13fa281c71f0a05167e2c4859e8b4316242d048d980a6236223ac05308e93a960278fb280c71c940314e9d8e4a3a72203c723080d3a6e3948f4a9d331ca482c4e8d809e3eb273cc24f1f7d39de2c7900a9bd700f47e04dd580a63eea6e9c2711fed35d602790209a6f19347f74cf38e523eba66ec2551f2d08c6028823084670144119423780a208da211c0530845109e02984268843014c210441f80a6107a212c05308491d5e3928756846b014411a43858e520e1228bc7270a2d1cfe391873e87eb164c1fa40bb809a02ea05fc04d017d173e2c885ce8263013c0984133809e04ca09bc04f026d04d60278134817b013405e40b7809a02da05cc04d0171043e01e810e825f013c09745a98b1e16a22d6c58f0b5917362c885cc8b9716442e545c98b2217222e3c5910b8d086e01f821a88030104200440580821012201c04108050df6394837c86ff1ca41bf43818e520e021c1c729070516ae2c785aa8b5f163c2d747438e461d0a3a0c7230e811cf6391873c8e771c8c39d47f3807e1fca4e0c6311a6d26be393903c93530144803499f80823d123b3c767002125be05b809701330264311410380c2040c3cc877a92a3108c2c983f10d7924be35e80ff121509de30e827704ea1af4496c4af096200ba485c61d121524a60a3803920ed242e30d8901813e3fc2477ce4f1dc60f7476148e98056008c22e48e787e6117401184b691c33c042db8ea088eb11d446cc3ef0841233e35186ab0e192196363858f0b521c3c12c8864918b1b1c2f3870c91671b8c32b85910bbe4132456c5950c3a086c14e48a5889a11ca444cdbb054e3aa2429c35d10a5169e3638f5f0b4d1c5e327864715811c561f784591112156a22bc7150d3e1c5a05ac457016a027a44ac15502a61c42444c4f309b92196386870f02c20d8a429c35b01011fce034801f04351fc60278051068d0486372835d02420d02398c58b0c961b6c39847d986920bba3a4d04111111cc611185ba8c2b1c6c4b7445f8d7e18ac1f1c71b0e6108be2c883e280c71b7c74e40319d12376c1748ee2802f26340208d37080e005c69080310d56164411780631d3a22b44b48d3480c7018c03890070b220e8c1e183c10a9a153c0e681d70a8e14ec22f88ed126626e41118cf088bf23640318071200e164438d86bf19e2117c46988d711de238447388b311d1117e38d8865044625444d789a9118a267a117d07d119e1f62018cd21002e1aac2c8898d008234dc203803110a622b474e8615039a0f02018c98d0d82348400b86ab0b22010469b8407071e00c447688ef0c56375447a8e9d077e2292018c98d071e348400b86ab0b22010469b803f080e00c474e822f138e256c1d38ccf1a5e27042cd845e845f0ebc69a4031802e187401f803b1a4226341c7829d05661b0438d80411a6e00f41d18c7d19b60ba41ef8801111622243f987310b3a18ac4a64019807600fc1504017931a010469b840700620064690874500c6005c0388969119e41f411783c307c63aa43a488ed11ae23bc31586bf071640423a4c7490716254411189228e93193c38d87f10dae088c3a489b9112a18ac7f948cf92d21c6c48888cf11fa18ac35f864f071637aa430c391007a00fc3fdc6c91ed51fc649986bf0fe10066430806300e2005c3fd822f07c6010469b88ad0dbe3a741d183c10a9a14ec2a781d70a8e073438d88d9003223b446988d711de239c47088e90d7e22ce16586db094a14747bd401991b2018c0398019084601c400b822f0e36219445989b912a226a44d7899f0d7e231616584a50a3a1b747bd48b391b2088c46288b291b300f401d8387036123161cd8ea29167242c480840f1d55219638d8933126a24b44948923125e18ac35f864b08a20e2c133851d10c922b60318071002e08bc01f8041127a23d44e089c70786256c1d585890c961b6c1118ea51cf20e2c133859b208a33742dd486191661b7c74e803d007e21841de88ac916700f401f891f10c31b2484147fb8dca41f43ecc91f1d3a0efc4564031931a010469b8063002e01c4018822f07c61f643fd88538e8a01bc170807106c60f0c360838f12d21fc41a58ee68ff701bc170807106c61b041c787fb11da234c477862b075a40423fdc38f0d820ebc3f8834b072a3b8a3f8c933126a18ac80847d980c601c400b8031045e0f8c0208d3700de01b420387f10ff61b7c3ec47fb80de0b84038836300c6005c117893d11ea27044e383ab058e0d2c2c4864b0db6088c73b83210ba21fa42dd880510b91fc60318071002e00c411783e300de0b841b1898d080e) (ReplayFast.packedGroup 6 0xb6c13a8382a32b1c6408945a38b46100a8c9c0c90066011c072877ea32319dc33586228f9b0c0408747ad8fba1eb215ec77b0f9a0af2814c447088a01fc03e9028a31f03842504897912e3cda8c6c445214e13e28c5c2c3231301fc03d84f8a30f0364161918580fe1282880c07b2201003e089800f0449460e3c8918192a6028a8bfc38902d545f6161825d04be115a8bdc43d084945e63308496a2ef068c14e517580fe01dc24f51738cc2157424b517183560a828b7c1a7053d45b6217877ca2d7038424f916980fe0b0a813cf6d204e459e31386c1071e0f8a8b2c2cd2259458e30786210535458631d86cd8d9a1d0a1a2c245006e011c09f9034867b0d14357833ca2bf03ec35e515d81ca04128adc1ff043545662bc84f88f1b017402d805f04161f043cf878d22af041c8aac009014516a636385a8a2a70ccc19486bca2a31e24051514f81ce041204bc097017539a63d28e538f320412728ce691caa10c4728842d1ca60fa42148400a29b03948a5c1050f2e1c6442a51498f061f0a8a3c7c10f3d39a68a384291cb239a421991491ca1443e083910f022945261f48400a28f1c1472d514581d605b408a91438f4e1eca8a0c953014944fe04380a302da1ebc3c2513d811a033c05c50499e823ddc824513b8d721aac1a151398d221a6489bcfdf226b3d5c1b6513384e23fdc1ca82cf05b60a7c150913184ae086a885d015221544be163834b05dd44b6372833ea25703747c35129827a448407587930f4e045281bc041206d16962d28f70a24f12945ef51258d2a0db2891c0eb0225448604480ae9ba300d401c80371ba1447e32782670c29447619681348bb31dec3e985d8a23707e4105511998f60bac66c50138d7e404a7aec32b215921f68158f5d0ac517de2fb887ca22f09c41c051158d4e0e0a889c7db0e694446083910f8f321e92886c2b301420a7a885c65b0c4544261239034a20f0dfc1c086af0c321d5a882c78b0f39440e164838906dd440603a82c2a1ff0fc425b50fda06a20bc27450fb8d8a1c3287cc63b072e1cf286bc6e521ad43de36a874aa1eb18bc39a50f381ea04c22ffc6930bfe13f2191c34b058e0c8a878c35921b943be138839506f943b644f889121d740ac3a585f521d31a2439750e78dd60eec3ab50e587821d5a871c63b0e79423e26f908ea1af1b2486b441d8cb61bb420e85c6a1c30e342ce50df8c9e40aa86ec2cd1f45436e366873ca1b31b1438850d786b21c4286ac5fb0e6d434e16683590615434610c8310a19f0e4c67950bb872642ea866c2cf04ee33ca7b6c38f1ed9432e80a86229f671b3c7d950c98e5e1f6c3a550c784ee0e0a844c6c721114316046802ea1871b842e74faf8c5e3eba860c14f025d42fe10c85a8a17b3fd439850bb859e0dfa85cc6c10e6542de09b8d7501ee0dfa85ac69d110d42ce3be8792a163188414f50af894a2f42856c253046942ae34f86a70eae18641be50a98bfa1d1a853c07509414296167830c9fef0e547fb42938526188a2d7c2190c7216ba851c17f1ff1428631d83a10e85427e138837ca13b0b3c35e509ba00a227c3a5509991321dbc39750978c561afc39740bf812e02fa84ac27119e5424e0ae8080a1131b848444f4d9e9a13f42fc85ff0e5e1f6c3a350919e8213f42ff8746a11f1744386508d8ba210242e350898bba41de2e385cd0c1239dc83b8fbea10f1f6c1f1507783fa16a283ac3e9083d416e2908f6b1e8f3d1c448505987c64156823836ea09b1b9c2f1870d0cb21b9c21d84490b8d412e293873aa08709547df504182b20d8a81ec2031f7d40ee7fd84fca0531c34811c6c906c540861fe87fd00c117ae31b86cb0e75169e2f585a69f3f18dc7cf500b81ea054c097500784c217ca7fbc27107053fce1c983829fa709741b14fc78ef61f2c1124fc1897a209c41c4fbb84821df27d9c21906153ebe7e487369f5b1c643b64f9f8d963d9a7cbc5270e7d3e0e04a80b8909b146c227884c9f03146c79f4f7b8a4a1cea7b5c5211ebf18bc3974f5b9f921cca7a8c62f0a3e3d147e4872e9e9f035405e4f4b904620ea7a3c7730ac13d16252851f1e7f113c27e4f3b8d8a1c3a787c25f0be53bc622884fc9d5b18bc290901292df18ac39b48ad9042209c25e48979d5a16dc797488b90ce215a38ac4530e292216393905a91071c747a34771876a1dc2440c7291f0121fe38d8f5a90f701344b748778b1e22b23a7c7210e9d21d638d8f4e8b4f163c2d3486d8db240ea435c0531f3d21a63948f3e86eb0ecc1ba48638c923cea2cec7210b39215602390748d530974354484f8e3a213a428c03720a9213638f90428627054c18948418e3a408a1b8c72106e116e62c585b8841b00dc106420f806e083a105c03704150ff601c83fc87ff00e41ff40a38066028a052c0330149045e0238116822b011c08a411b808e046a08cc0470231044e0238112820f00d408340ad808a02b2057c045015d02ce02280b28163011405842278092089a114c049045108960248224821300d40844211806e0842115c0490455041601a81048827012c209441580961052208c04b08211d2e38e874a8b77162c2dd48179116205a34ec8970d391e0644b87809023225c42a401190da0042404c86d10111f4643687d08f9321b43e4478b90da1e2a3cac86d0f29203e43688108ed7))) (q (q (ReplayFast.packedGroup 6 0x39743c4879b0c3a1ae43518c6724d20664150829f22620b841868709197a051c0844e5d8b1e164c2028cb90c3a1ae42c886a324d6319c934819905420a7c89882e121e20c347c287070e123ef424b8cad198232f472e8cbb08da051c08483e70b6e1e5c4068412a4d3319c2c78593080a32e465986b90d4632640d880e7014e49b4655831105d649bc658870724d23302937ccb305d618742c88595028a0914083879d0f3e1f243f7925b06a632b418a8e63046549b6659828724aa32bc6568049047a49b46d883d7196149b66338c9901ce163c2c9840519721ae435182e1061a1c1c3848cc1197a10cc0a39237018e31342418496a4d718740ca81ab19320a8414f8c2f04ae021c93080a2a4d3166c5805267827649960728112a4c71aac35c81c903860d1a930c0c10585497e2cd8ccca4bb0f64671524587b231b283dd24520f6336292dc2eb223549660a5814318ed495e1ed8c6aa4ab187400c86b70d72163c2c885950d46014473182331f723fc4186833101fd494e91d85910b2a349c67b8d09193e31bc68e824b019a09646d8814301ce10cc17081070f3a40d4024804719c6321c1988232a4a31e74082524f8192493604380a2a263163c2ca9130a4970bac5805249a49231bc1728c68a4930b9c1748ccca48f15f48c95245848e09046635243807200dc6684bed83f22fb2920d23d0ef148fe3be87790f12455e3cc9156a47b1e64084523b806a00e4639523981a60b0a91bc0350205488e1808db09f7b014c30e85910b2615f421c842323260a8414f803f04b203847de9223010148d6024804518a148ce04680ba9a0748cc681823d19dd48ce125824119bd486621d9218a4631a0c8034c7598ea12ec632522f81ce24a23d1c1150f461392916c0c320691e1e064808701461e1c0f44db18b1e16546d8522b88fe1082914c59b1971489e09e8114a44b012c0238c8ca447054c910c6ab0d6e16442c984dd08f6108290fc58f0b2a096c10d521d890644f227fc4a509fd100e2c78593080521de036807701b6038443b521b8b1e16448038f0f1a29485e90b8cac8fa71f4c3bd52198b22164c2628422a42f16dc65d52159eaa0db2909c31d18fd36f635586b90b2216546de521199b231ec1748d12a41f10fc8c9520d8b1e16445f98bfd0ba62fe2905c8991eaa0dba1a0c1c30681481e68983dd1a054816665859b1a1947f665f8d1107ba34028c9c0db09413ef60b0808104ba096414e4dc581b612626dec231068526f635586a3088e26f26d8c2590435368612091929b3f1b0c2cd82ee9a2b330c68a83dd1a09365612882309b1b09841b14cdd8b1e164403e807b0be5318e223868301c2127a365c3a10d961d0a0bec17d02f200ba37fc6cf0dfd0cde02383371b29244e7de84e4920f18e47b344db82aa132c0994337866e1b246f58d8d0092369426d83311b620cdc0248da5120e0ba46d086c71f71136e0258dbf09ae136a404c6c91bd5170e1f484028b83202441744db866e01246d2804b1b7e33746e284db00fa01fc09980290b8208ca26dc4db009636fc0248da519ba37142e192070265170e19b804b1b7e00ac01484230b83012c6df80491b4a170c34f86c9133e1b1c8fe8dbd1b42166c4bf44db809636fc0248da519ba371419b8155026603b4364899f0e061b1c6c68dbd1b623ee46d082e90b36244a19bc0491b4a012c6df8c6318c2136c0aa84cb08760cdc099802b233a17142114337809e0cec19b83310e1e17044a844db89b6367c0248da5009636fc90291ff009236940258dbf18c63184905802b005203dc11984d300fe108a905c151009236940258dbf18c63184099812f09a607141018dbb046609441298dad07a236c2902c049240a3692901c6570585136e0258dbf18c6318490584d32406012c6df804923fe3692269c4d309b61af2905c0491b4a482c0258dbf066e080c8ff8232a41709441298dad07ba36c2904c799020d480e0248da5009636fc9028cdd2406481e0a98456a40b0cec1988710a40704cc66e802908ae48061298232a3ff17042e2870c9bd7053c6f551fd84363ee412d85c8a3f70b6c13a837ca3f3173c82185c6a3ef1bcc37e86bca11719f484551f58bae1f4c3cf4505894a14128f9c6d71fbd47c61c181d7079147be014821aa1f31b1487c51ed8f2a1ed28f5c6e506813d3636a84a51e9947a62829005113e34da7d7cf450a3e3eba8f3d0870e8d478625291e09e9b14747a6486d8b1621b28f2c1510261478e7e48502a3c314748efc72f1f923bc28eec0291f7d476e0a98134a3b3223c4098662a3af1dbc1f151d58a263fe28e9c639053d4746226846ea39f413c4508fdea39b0eb47ef51cb85aa0df28e4c4431ee1471e2078d37113a4716411846ea38740144488734a383150c24b47ff8ffe0f7a8dfc7250dd646f616686bca377174415986649107113c44151b983fa3efa8dbc6af061546d610c8639053546ce0af91b181be07d28d7cf411fbd46b6169810b061946ae151829f042609cc01751a98dca0d647d551a78d820e341f150cd9fce1d1a85fc1731fed3a960ad84f88dff18e485f46f58e52433219ac6ff02aa04c475284c3066a1bd28d2c5f1002e020237fc0f701f21bd637f86f50d79468e1568224a3430ba4105519f8266467607c80f70d79466e0aa84cb026146660728106a32f) (ReplayFast.packedGroup 6 0x48ca83ac441080516be36785ae8c1b10dc83a4475887211d2203c60d080d39e60fe8e789bab10dc6ea4fcf8766473c7e753178dce47e298ac389056e1ffa989c38f056e3e948b353118776472a84cd09923e54bce16992f2a61f421c8f950dba1b62f9c3148b988fff0e9c3ff91608e830e843a0530da09e224c399530b83da07ac04053099eee0db286dcb990c5e18b45f48be307421d7c7bf439d873a436a983d2a90b8d4c162fa85fb226d4c0e37785cea603179c37f483d84ba20f22e0c14107ce12ec1ff85c109d1139e8cb8fbe89c7138c02e84e6822f12ec0758116a5ff076c7a752fd80fe01f47df8029026502660fc820c812f034c05d809701313e0e37085c68b4b035424181d51f05110e22185a4a5f7039c0a38104a5f309340a6877ca5ef0a9c92252f58c12186414d4f7d81aa02ea2dfc25f1ef9026e04e809b0c4511f62df847d08414bce168802ea5e3120c977c0d509314bb6317844f0a3e118a835c15120d54276394909ca5d73fdc7ce92e982f605dc7f8487b81a621ea973c44d08c53fa67f48666a5cb0adc33252e38d4a1ab438852e18872108295bd12101d64ada96fc58b0c7e402296ec8a12055267e7f8899f07d21af416d802ea5b749b493f8516a5b3189c8d352d784e6027a1bac26706e939a60728e68a5ab04ec8ae52d382a60cb409742958f42201c2764281852a0a02968c59b179d4b3e3c99244a32b0d4c8ca87eaa2bf03f48af52cd810a030c05252cb83f20892964c44501014b1e21d8080a58b254c92752c38df21c0c7d852c183b6487295fc43924b94ace26b92b2a57b40d43de81e8a57745b4151c79322410a6614c861105450a061408622a5731eb420a52b79eca044a242c15f09094ad62748e5310554ace21c847b083d4ac62218400a55f06ac14f52ad920e086a955c08501454aa61f4843708014a9e22284f8a54b110427c52a3810e0292949c1432525339609e8ce50229499613080809cd304ec7349264a5430cc41298362a53f07040fa529d810a030c057529b8bce4a663188686a52f467409840638eb6018a94ac43b083d4a4e0729254865f03b40ec8130864b0cbc19286bc87fb254c3df846107fa0034052516d809645b2948c015003a0202009c01300360202181c30305ee1af2943c1d3250d455e4a99156a51f1184052528d888a4a2e06f84989f27111c2be8f92a5130bdc10d4305821e0be418286bca29f196c2e440938286453a048c0910126188a943c4c921e54a162228155099213e2941c2ad01593ede19c8fb68eff00d43bf441387ce16dc20950f382aa43ca242c03b01ae020223cc479090a188a940c4450b0212828b0c389074e16727a1c6d7075a0d2c7a18fdea0f30e748b05073a0f241cc5eb8521172d41e683c9072a4ff074c879527d8976045293dc0e705d2041a93cc55f137f26fc0f4527782aa13240985275805a086a939c0370282011c21a9108a4e304f40758ce5022549be07387c5828e04143e284e4a4db134407c8130a4d310942138079004e02ea92ec487083d3de603c8f78841f08ec0fc820ea4af04ec8a6525583d23ed40824f7d81c23df2929c231004a02ea924c039086240d2923c43f0801491604480aca48312ec6494cf787aa0f3c67b52399cc608c291bd12919ee0f74684512987b20f6c67a4e5d812a3fc26d0c4bb199703148944c9b8c3a49a261dc3591b61047672e863b0d460e8439e87590ebe1d8430e80190e86163c2c98525080a326c08e82a1226230ec0ca810b1995333602780512275332e12b861b0c3a332c1088ff0999748e404f4c3b83c61ae42c886a303620c3487887070e120d847c2812b0422332c7f8817b02e230ea665c17702de30ee1e28c3b0f3f1e7c50b83a514111e7e1d4879e987749646388d33187634bc6738c89086636823cfc3ad140108460358065094104ae02780f51fe205c4097411d8b1e164c2028c9b0c3a006435b86b90d46066405480a703560a1c1889237023a1e7c7f880ff042209740a9812a8f3f01ac9234211a482050c2c78593080a013c7f880e3020e1e743e4879f20f608441ec925d22363332108c21119951e7e2c7859124d5047635c858f0b26101430e80190d6e16442ca80511cc608cc7f8831501c603fc198811d01024904223879ea4834914637479f8286041c3ce879f0f921fbc9208ccd07b2332a920c211048a0d4a108cd13240a091c1085237850e31b4383923698db49246658d0905d631b291bc2870c3a006435186b906221aac35b924700d601f403f84451fe21c4c07f812b86c6049c0958554993718742c78595053e0a6c0cc80a70356495464d821b00fe491a64dc6b90d460b8418683490e0e1c249298d0324b2490492b8c9b19f6328c67480cd01ce012491b52418852491a64dd2592476495c9368c9b193a01240669240a4db039c1ed8cdf19fe012491781e7246d397631d86a307421d0c30e8e5d034a0a7c72e80dd0c760e8435187430e7a1d7c936861d034a0a8410a82c2a4db18740d29269854244c414f526198ce051c65e4e5d874218ec351873d0ebe1d8430e80190e86163c2c885950b26101465c80391cba254c934819503560a8414f825722620c040858cb1046232b4024823f24da1c14660843324c21de409f8c7f009e48e4485526d8d56163c2c886a30e2649ae2238f0ea4d3)) (q (ReplayFast.packedGroup 6 0x99c1b654338c524d6a82ac38b20aa1ccaa18c26f1f7d50be34b8f80a85b18a433341638c82198a091c12302c5432e32b90caa377147486447a382821e8a8dac6ff237646d29d3c5d1274d4e5e3179396a857162431694298e42193c1338832893b1274a1154278c760e72a12c4350ef9508e3268fdea83b193ca0e509b85960ecc84d54218c1e185c343541f84f20a24311541d8c9a2a2aa0dc3010375506607793508b97194c2e543758c9e0dd2a0bc40908dd474e13891d2a82b053c0995413a60a421aa08c2672819502600e9408a81f18d4343540d86da411c39b53f98ca64fe297cc64125f1502e313872ea813019c087540784ba3e9a20cc41907e92f1e320864d178d41de7b392a920ed501612c92f520d142362268663211a11ba86acf550ede43541b6540382a604ca9fcc63127f150062238498a133190484c53ff84ce4fda9fec6411fdd4ece37793b2a7f70b241795137876a193c13391368d9b0e7c36653f98bb61a1a9fbc651089a40229cac45127294fd637587570cba154a9f9c619053d4fc631a829ca7df18d414f530d871a4c329f6c2c9216a469a9f5c62510654fa60da81bb011e061a929c25124a54f9e16a93e582fe3fda97bc0c725ed4dd616b9374a7c70ea47a953e18a4a41e2374c6e90d794f7e01f803d06214cfe0a7933e95730ebc55c53bb91223d7a983c6530bb64c1c7b34ad9a7be2b641c78b86a6534eec7fb509ba60a4ca25c4c399205d213e84d884e9573193c7ef46038c9e4f8224ec49d1de117f630185fc94e32ae45c483af14e14f863268a84a61b4c342ce53df87160e2458c53dd82de03fa9edce731dde0f7476c4ab987520e9c55c53d9818a49c28b4c07922d14f5e2ce8ab69e7b05fc79e53d5877e1bac3ab53d38dd60efc74e53d1887e3dc2888c0e5027644429e7cfad02294f361df8fc2a79705cc4fb4357859a04341ab830c8b8f19642e35357856e4d5a9e4c4411ee121264098848a78f0ef485d53c5877a3a6280dc2b70c8a406a9e1c065005d4f0616693b0a77f0564087494f8de2253a9dec7e111254eee0b983c8a17705cc85d53b9819a092c95e53b79eee1a629dac6e30d920b3c13b8ff2a767196c2e353b187363eca9d7d2f30d791a66301869906d94eb61d389e8a7571b9436483590e254ea65a483ab155d3fce1678ff2a69706149a553a787ee4ab29d2d337219d4e8e44793a190264e7e15b86450ccd4e7699b9094a7371a9c3578712a7333fa41f15397889a20ca9cac65110654e4e1a582f0a723014402985cea71f08943e8c7d10f514e362278466a71705fc9995389872a4c8a9c3c1fd06854e160fe82308b5718e42d55383807200cc2354d299a5207a2888d11102254e0607381069f6b3ed40f45359856e19148b093590fed4dfe40d8462a6fb116c22c92f3005e084c18550d38d92434a9bdc6f30609216e42d886ca6f3162c3248832a6ef12b435e537585b200ba2e6c6ef0b994dce281860506e11f5e32186628b770ac43eb85baa56303bc08749e793fa4c544f34401888210021f6c3ed25614d3e9a78186a6e300fc01d8298a56316bc95886fea6df28541d389e6a1a300ac0c346cf8d9e43429b6c3db079a395a9b5c3db1d714da60c882a0a6cf084c150536583224d8e1808298a6c303d4969535f949a0adc4f3535d85aa43ba84ac39121294d6e3218666a6b3204c3334eb59d823ae41ec8e3a9c833b7475a83db1c810fae1f58404a6af191433253558dc217229a9c3eb080116b695485aca6a3056c0874811902221ba1f9c3f3096d4d3e01384b6a69b05cc9a5c2d507720e129a4c3ad23e540ee7f784a5207622629a3d00910dd1f9e19082b11f8a1f9a8dbc69f236d4d160a98130a6874d0c1d483a516814d0e5b79341875a2c9299fc0ed02614cf636b8f411eee3f7c3009044a677117c4438f771e821afc315905906e21a543008fdea67318ac35f859ea3ab19148ea5317805a0fc498b533787920f0c99ac17326670b3c7fb53318c6a4cbe138829aa623439c30c9310a65b0e2c133845f208e4112995c75d0dbe1d5a994c38b07c6221c7bb83a90dae41143009086a613221c3009308a64f10f420f5039856e40e2992c64b0ba64752991c5232145409631a845520494c8616a8382a63f18b43128b9ea63b160c22b5087a10e3f7a838c49320e14c6e8d3904721c14c662e98730a61f0b547fb4fbd8c163ef28d2c5ef2349442e2c8910aa18f1ca4863471587e61c5284cc62721314be6313930e9ca7050c7295279829649e295ac1472569465609f9194860b056418252558286495213bc72904ed254602989508ee3193c3b84fcf8dae3f3a3ffc3890ffd170621685c0a5cb10d497c51d58c4e4b92672c0eb19c90ff606483fca38f19348e351398a0e47522fec5fd22714c5e32c9316a3e719048f941178282045a835c04f20d549ee0a2927a882710cc209527d828249f292dc23b24b51e1e09e8786a4a7034c92950698c6a41a297fc143020946860a091988b1b09148d041fb8b1a07ea3c0c58d0f014a3624192fe8b47111c2d1447d887a11f2944c25925110cbe0a7832ea50b15bc94252338b064a3288dc23b223521de30588768d9718dc3654c9b8c16326a3e6c1590f9945961ac916490db1924436511d82a6447242ac13b10a90cde02283368b8710dc2e151cf819e) (q (ReplayFast.packedGroup 6 0x100a91cc2b306922ffc3f7860b06b2270c91c93258d0a005a4e1c6ab0d72163c49089c30fe20e3c1d18fa59f4a117a91cc7ef0d0a44ea914d2e9070544ee4de80e110a5412e2c885951b2a44ea068c39b01a10cbe9148caa81a34eac1ac86a30d561ae42c88595061a0c2c0ad80d104ae0a1c91c82c1046203b4040833f09e20cbca72933e81a31ae4351830d246e03448d68cdd833a06244854c17a9d20d0a608c51b182d049e09381d912152ed6608851d17693046608852117610d062ca859306811fbe2c785910fde50c466e4cf58c161a8c8254cdd8fde0d6467a8bfd0d561a8c9358cdd0e1a1d842c88bff16122fe48b3888f10264c9454e4cdd8e1233746af526b8b1e2fca894c2c9071a0bba67ad12919e9486e30586a3034606943a14cf58fde163c2c89431241a357a66ecc3b19b6166c83a8d408fdf1aac35c86a329ce337467a87ef0e22536c224833f068649ac90d94e9838a07d2935c6ab0d461c442248583243544a608e87648fdf04743f74cf58b1e1644418c07900ee17ca3f7cbff062a2ff4a73926b10621fbc31f858f29ce49ac5fe8bf30c4e174430e860b0d7e33d44059339040e0a6c1c391d9295933d630e86b90c161a8c446845f070e0f5c894829b053e32c490f819d061920c62c88bf88fdf1d945ff863f19ea16442c7870519fe174430e860b0c4e1994439887110163f5c3b784470be6096c14d8387295a1a242dc842d029a15742c785d122ce13b441887ef06a6091499c8bf2a4d716442c7926b29cd0d060be89ae81a3057c06886ab0d7207d40e48340a9cf1aac351811d0e1e1c4c2c08764a9cb074448554e383520a72a5bc6b90d560cfc1bb94b7078d48e630e860b0b22165491c5237a46e32cc65883d7195d53861c9830aa9bf184c30d86b90c164baa91cd2392275537666b859b1a79397607a8e5ca9b71aac2c785910d46095438894d9889217caa6bc445093d535627790faa7bf184430c86868deb1b249ef86f4a0bf111482f54d38c4e4002a68ced91e3a0f5473954cd82e65332a67c6390bba16a2a66c3b905aa09c41c254cb87161cd2a64c2ff06c53d8e9ba8f62a98f218c42c886ca98b17bc2f88080a8871474a2194c39ff61dbc7c0868d29715306035806709f11b9e32c86e727213e0e2ef8f82a77b4ef417954bf8876136c265802b083d4b1e36b83ad210116b636385dd0b5943061ed83d51df5215e07690c08fcb014c96347758ca20b2c1d286dd044616f442b885d1eaa1dd43f487e51fb33f647ea46b38d6616f2a5ec15324fd52ee41684ec8763192c1d846158c9e185288ac63b072e09c488a8742a973147c7af54b7867e07441a154b58872108aa06c2c90d8250322dec6d90b794ebe36487270c36116c9d754b383420c427abcf5725114fae2c493eaa76f0e9c765446b8e420f8c4478887276e5222232c46b0bf211929c6c62f0a3e4e32a49c0a9053144d6a4988868c2b1854a59868f226952ce7ef86890c2952c61d991f2a95f415c11854ad8c4e0f8aa55c62d0d7e147c39b54a98c660e72a53d005113e20fc827948e87630ec43f2822320fe0ac213ac2db04ea0e128d7c689235d16f632485bca94b114428054a38fbe44ba989c3ab26255286047802ea02718ac80953778e4e4ddaa09c69b0d261a341c5930987524c14a09930907c5527e44383e2a93b1b2401f803d061d3fce0b98ff28b5b1b9c32c85c70b5a17223b5d047286901563cd876b00aa041aa4dc04910f551c6315852128e152660b98a34a3f3194c8fc53ff8e424ffaa4bc68701c21262a4ac3bd1431524e7a09018a12340b48484a6b8c9a193c53554918c82193c54c4841875a2102a47c3a92249523632783af20551f6e3ed902aa9170ed48155125a0561d2c3009124a913099c9ca47ed8f921fb299dc3a92675521e320902aa3bf12948ef5485a7463d7aa41d16901c2126aa1fc5d3287d5206312838b2746117a42dc85b107551fe20d91f8a1371b5c84d511f8716447a33cc6790c4551ae228946a951b190c3228a8ca8fb3f9c7ef547b911e204c8ea47d38d8e195436f85a68baf1f4c2eb54798d8a412aa3bc627273d51d621d8422a8670adca1954738dc61c4a828c51b1fc643b43a590050d263e022d3c6310bce4a6c46285a720a21c3aa38c6bf0e5e1d242b150658c6a4192882d10525a951be07a946d812a061a932c44724c951ae326903a9ef718cc3af86c51ef551a67bc944ca8cf147484b5465840a0b7a8e6c6d7239950c62239006a4071a343974bed84a250c243dc23b17d9003e3d387cf001d034e04280ac817b034c43d92030179518e09a812f0dc64672a30c70309861af2a2fc3d51dcd51760a380e70205222e44587309e7b21a42928f3ca8b7043c0d8532980221ed40b550efa65243ba9ddd005277551662528ef0a8af204c3fb545581ca1dfaa11c38b2845511e2278832a8473d543b790450bf60f8aa02c2bf28094a2636a942283ff07fc94448698a4a0e640bf83830d4e511c434499f80a6267aa29c44f0a36119aa28c1430efd513e5528ac1081e2a2a7e8c2671fa21f92a26c4450931512e31d87408b8f1b9c2e345ad9cf216b2a24c0750931511e3078742a88b308437f8b20a88721142b05441a08e1f92a1fc63f0cc550f60449144a8770fdc2e88f9ea87304040da54378276443e072910ea86b) (ReplayFast.packedGroup 6 0xe6c52d48f78b22165412a8232830323dc68c818101a20f0a0c0c8f70306342449080d103020d2c48f922883031ae430e83831a1224842c886a3293a0c2c18681811f0a271a490c04f00a2481a47bc1830b1e23dc590801d00ce1fcc490810f18d92c8647b811d16422734591838924522e3a590c38f1a9529de6418c930b6e323247bc29511ee1ae414a861d16420e0c671838b14ed338e08e829515892c8635181830d720c343058b21032a1d0c5624c25a42632b2590c1830d7252741c592e914ed271e42b9206852b03442c88595046e0a541e18ce7044646944e38d190716047461249c78b2216540688237052a0f0c67382230306342c1a58b21138e0e7c61249c78b2203442ca8237052a0f0c673858f0446308499691a4852b1ae47fb85910b2a034411b8183052a338467383c906ee06fc67183d919590a560688591052a088c4e392e8a40f321c18e8ce2a34b2da41118a76a2e314d442b50b5894a1b7485a502980fa01fc1b14d5f8d7e3d42653c6b90c161a8c1cf94b30d99272665d8cad0b6e3302201cca71abd060e0c18403087e060e4e4818305fa36c20c1c58f03062fca678c433086a34ea3f7c1592991060e2c887ef01a224fca6d81831a4e16dc5fc493f8b2216549004183830633c43b18cf10fde24fc8148439223316442c984230a7a1082814c52920e65372693cd390b36334a678c9c9242e182c0c186130d0e0a14070825d01a21aac814858f119e05845a690629393485c35586a313921c346789223030618743058685053533c60c1875f0fde1ae43518cf10622349a6a5c91f07164692693c58f17fe2fcc584838f24be3472678c1830d0a182c0c182590c3a0a7c06d80a10ebe49ac6d88361007e33c45ff89971746539431590970102223c245881b240d33c60c187631392485c46749c98e1205843f78183242e034435586130c1616442ca85930d461a1c39e902904ba038411992910026005c01787e51392329e67885b71a951fbe90b80d10b2216543f78233194e33ba3f7d21704a61fbc6774ca7a4722a7249fc75f03050a5649f89c9044623da0c1c183023a36c41708301242e483469f8c7b1abe1d94384855d1aa210c40a382950211308e07092c88307483408e8183242e18743058c2322e2349c35c86a30622446458441838306485ca748739033606b43b287090aba483469f8d51194e48bc63d54e9a42e04749068c239aae265c4c98bff06822f8428f8ba2969b357c6a0859b19b5060e0c1859101a2165412e8233242e163c6af8d4119b633c42cd8c21169a088c55e432f865e33020c1d2170b1e357c6a08cdb1a0a166c61182b7157906060c081831fe152de30e860b054132a663e922f19514f0e9178c9ca453187435c9228a3e3187435c91f107854bae0eb8382a4732fe41118b40a463163c2c8844724613fae068861d0d7216542c988f514ce23dc1d28a771fd60e1290bc7070b2203442ca8261046633c43f7c9c30fde2a724e1c0d116811fbe2c8822317f1034608e80d0867f182c351873d035e1cea093c3db1a3903465ff833f014200ec09387ef0c26163c30589c301a20e1c14586870ec6036c5f9899717d618ac22f8853111e122c40d92391746481e7b98bc281a30cfc01d812701a2349c1c7838b06b24696309861b0d72182c56e892125d5270e093833f00761fbc2f780a9132e214a19fc127067e30ec1ac83490c3a182c14e82b313862e3c56287ff1645270e09383590c16187461d87ef053a0acc1a489c322771a143058017227545de5da8c1e99bf16542c9806d27850cfe1ca861d024e182c61d82a0824f0cfc09348778c3a182c14e433f8b22165443b8d9510ee412c66686ab0c26186c30e86b90c160cfc0e28cdf078e00649754cdfa09607140c6930f078d21de43b8cdf20eb182c30e829a99bf21dc83a4cc984aa08c260dc07700f607d260bc15f0e21292e06f91a490ef1fbc4ae81270b0621da4aec6ab0d461c4c33f8710824f1fbc068895d0d561a8c093870f0d0a481a4aeccc1024f1a0c33f8d1481a31fbc35585910d4617445ff895d0e261c3c26f876324d61a14664812701a2306c43b8cb1195e0f5c22f88910ee6159243bc03f088a333435586b901be057c040824f182e0cfa068c7ef0d46174435587130e1e1d8c093803f199a034422286ab0d72163c2ca821b1f7221dc03d833f0686539ca749216824f1aac2e886a30e2611143f7870f0d0a1ae42c791771f720d0ca7386ab0d720d0c19f81e3007e33342c8923719be0a44a5b8127149545de35585d10d461fbc38786850d7245dca75c39b0619337e68783dd19fa16dc66f4d0f99c216dc687517783c60c1c91b4cc999921aac2e8895d0d461fbc38786850c3a182c14d90758c3a182c8bb4cc98fde1aac35185d112ba1c3c342926b0e2641d4902832f07ba33242cd8cfaa0bb00fc12b905ca9cf16442c984cb0845536e663859b19d148e62908ba29fbb16442ca8d9492bb182c91c8c3b17fe49ac30e8fdd12ba00ec14e4fdd8c3a182c22f83870535257691c83591876221c7bb94db0c16187449088f722c23f744ae54dba9b60d6443b8852a9b7174430587ef0c2648e4343876324d62ffc03594e529b6425aa72c51906822ed2a6dc88f10361fbc91c848b18762ffc9358bc3174618ac30e860b1ee6028414e5431887e))))) (q (q (q (ReplayFast.packedGroup 6 0x328c02e8d0d011e051408080350d561adc35c86b10b1e16442ca85930d460ba41738cd11a3a00fc186821b243e1fcc7dc829119f601fc69f8ce9187a032c024924d0f121df48b687eb1a7248ac497412780ba040435c86a3038a049c18782291935049e0938cb9038a0174080861d0c160c340c6c18d053d08a6093887a838b049c0c58cb8824f049c0628900824f01746868145006a16442ca83d907ba347467d8285032e36546688c3d19d20ba40fc878d2935023e2c78591047209341248d3f19f61a0c22385f280bb35040478cfb06a632e406681430452017401a87071a7e092c0e28c8b0fd640d441787091a76049c69e855f09d9049e67d819b024d07160e2879925a92546125916c86a7023c67d8229038a254c0c58c3d0196028c0428900811f08a40e2879906a630f401d808f050e065c6688d1d05d6062c65c8143020e038c0728ff1009e322a1a9c1c512a625441a992ab18ad0d4e4a88353045207144d48cb90286455a4d4d2310d561a8c0ae81bd20a6160c2c3870c92a308a406189018b4a315a1a9c22905c236c466882eb1a3a0d4c064887b831a32e21a9c1c512a6028c004887b05c236c466892311a7e091c02e8d3b19e2051c3bf422986a607144a98ca3045230f407387991202041a1a9c1c512a6328c1148c3d0b1a0d4c67d490180ae49322c6c0cb24990d4e1a98cb905c2037c0ae8ca3045230f40e2895304ba0d8c92680c318ae013408e913b05850d4e6518229187a4b140e242299946039c02e81c50f32163465c8143020e0b846d88cd104522544121824719f648c469f42298b22164c214805b04521c2c69f87eb085e0d4c69c87a908421e54236847f2242315a114c0db007634ec6788229085a34fc0a98d3904c23e4202ec04900ba24fc674458d8b1a240407381c50f32041c17082eb1b6233422c6c15d01b600ec0e28f89028e04ec69d8c8b088a3e6c8358ce904b2163466849519946039c0e287991972050c08382e11b6233441758d1d12a20a2c67d49519972050c6518035019a1df43c9895118ae491415382a919d234bc195893e92a300ec08086b70d7216542c9804d011a00bc96080fe90f71c246a047ed81ce30922c6c1a324b634720ecc253135107163d281d9038a24fa0ecc1d9191603942c687a5088a10e43f68d3a8b1b076464587a501ca1aac35c86b10b221a8c2c68d3b244225443f6d27d1a7116360ec8c8b0f4a058442a84b90ade13e21a9cc8b0b22164c21482290e1634fc2178d3908460b9625c8854845310a435586b90d6216443518d3b085a488464642258186034a0eccd4119d2076467d823d02a6012401a87071a7e1fac1128779018203340638cb918ae161c0e181f4844b051c3848d3a83b3350412e8ce9009200d43838b231a7e1c241208d3b028e1de406080b0838b0cc418a9267191504e602482410ef10176024804719d20cc4645401580ba04e418a831d063234246458d2f002a00740e294df078107160e281c31a5e292c62b4139827233440fc823f05ca0d4c3f6820a8303057c389413984ae350406e80b18d0a0b0a02ecd410b1a017409c8149029a04fc65c8d3b1916161402780ed0302070c829405d845202c402e823f009207641438c3d00661de43b689530f06089400580a283b30124668924303f23f1a058c05d0b1a00f411f80490c36187418a831d0632322c697804f01da215c7f88d0903b2074404f8cb918ae328c143814910f6491492190b280bb08fc2c78591085235045918c8b063a32c45918c8b00ba016c2148d3f19e210bc07086850b0234e424f846d08fe315c058800f0f2521ee06280c918ae30f40ec80b7811a030405b458d86920c342c6831d191631cc66882e9028a48ec02482291a8221ec591c58f0b2210a43f58cb11a7d1fae2148cf1085e539c69c430d8d721a8c142830d226116366398145047e33440fc82e9044a1e0c3f583528207039408142e585c244c466882e905c908a611f822919a207e466e8cfb19c6163465c878316460894645834b1a1203b407a8c73194649ec3ce87c92235342618a831d0632322c6978151038a04ba2c6cce319721f0c1148cd103f2446c2c682e585ca31cc0cf8d1c99c70f640648d1d051630f2114c22919f6337606680cb07ae32e461e890183463472114c3490d721a8c14282872262347461e830d07b20f2c0618cb91a8234bc62b81570b0e072482941198f36052411488d319d20464639810705c20ba466891310819046620680330292032462b8045007a1f3c050861b0c3a0f4c1ec8d2f1a3a0a1466881f90232322c02781d101da2402658c25f0d0217ca612c143020d234e49f89211a1a10361ee8cfa8453028446981d7184904663d386ab0d721ac42c886a3047e0c74114877d023210a425c840d191b254469c4c2581c6328c07380eb18e6322c01e804f12152c8e11f831d0449234e62b8d2f1496038c2c88595046e33a45918c8b01d60c7c65188d511a62c82591c0e30142013c0e98ca31216039c01e8c72964305c47f84a4b8b221654156823719d1270e06280cd18a5060601e8cdc81a3270c06883ab01a20e8c7f589e881a303440c08b40938f182c52549218b2216541288232852b30946584183a93a247a04ac03d0b2a164c04a80ef005d06060c183950301060e14a80d10302060c1e18d0b0696) (ReplayFast.packedGroup 6 0x16c06080c7186a15d44518c450b1a06043df8c4307fe166c6188285023a07d4839817503710ffe00a83ff0ffa1e8496a418191461aac351815d03011efe1748c2f018e30d46148057034e30e488782e105d644c4618458d85d230bc2ba84b9097631040af92a6812b30ac1748c2f02ae025425c84bb18820c362b892a6812b0ba4617801507ce30ac02b805b012a309c0638c35114631140c48c2d01d604543d287a90f7e203c20a85b7186624848258349187a166c1ff409585d230bc00a83e7081230ac0608095185a03ac612846d009a00f435586b7039615d40d084990682111426e855285d3016c00a80c9018a270c65c8c2711463f746228c3319d630fc1f385b719f630ac2d28c2d01d60ba418684150f5a489a186cceb187e12e425d8c410ade1632174ccb9019233ec615805b018a309c4e18fdd1866228c6228ceb187e16dc67b801507ce013406086b90b221a8c6148d0909763104222883d061a30dc187904b18620ba418e8ace9a134ae442a4cf7802a163c2c8803f19ee26e267dccb9019203149468c2699ef166c6184cb9818a32e467b89c311460304480825d0162318267bc0c5197233dc62c80151386228c62f858f050e313c2cd803b018216442229285189633e462885b7137620f48258c55063a2d2a67cc051124220f48254c2580ae016c6124cf788f63372675c47f19b933a6175910e99c700541fb8d270b6e536a66ec5910b264b82451c447114532e60468cb8984b309408a4cd187ce104265cc0c11963120c05d4ca3a71e044a612c7a9101e10424e1c0cd13863094651921d009a00ec0468ff11962077c67c4cb199ee32c40d48c6a9963044435b86b902024f72651d2c11909323e0739254991b10bc81a4c8b9a060a1c83d4c739eca499a62bcb2310f648923bfc0e70efd17ce2c7859112ba17ca61ecc31244630da00ad4310029309606680c918692d160a5813d191d2c8e025804919d51e363c68d46964334a49224a4b9aa249046a44a3781d61e8a4d4c2611f4d070e2ca8593009a023401786b70d72070c0de80fe82df05bc59049018d561a8c38948d382765152451c58f0b221a0c787487b866224fa3c6cd4f097632420e2c62b0d7e404208cc04f01ea017200ac0150ae63502047ca191466147c5144015802a31cc01e8119038a34ec173878d029e03b426b8d39009610b443d8195034206ac6518cb9187a242c0a580330192076c927812f0f121df46a0808f1a1a488c198870720f521ee00a8c730f1a03b40a78119038a0b9c01e8d3d068221ea3c6c119038a1cee35586b709ba103621c922085cf1aac35b8233809e014c26e41c5823212e42c89219099234e49128c8b038a01340288c5719d208cc65c813d018a103469f842f0b6e090445188c70eda0b9c38c8ca301d60452206c7051a8108ce08c84c9191608cc69e801518e6186c35b818906a7145c3c641c58232132464582331a7a0d4c839801518e604642648c8b046634f41a9878d19720714469873b08191e3630586a30f1921ee305810f0d9a41ca0e2c1190992322c1a982331a7a182c351887b0389234e30581190992322c11986a3062a21ec3a1835320e634f243dc2331a7a046425c801518e6067c0c981a91972328c61e813d019203ac043811324e245143d2851b22811cee30586a30e121cea08cc119002a31cc2c6c15b254d046600a8c7302324cfc64582331a7a00f469d858d068226bc02981891a7232e425d855f146d163600a8c7302324cfc64582331a7a182c351858d19721e360cf81c48b1b00546398119267e322c1198d3b1a7a16442af8a37097621ac69c4233802a31cc0ca823286a70054639803d0b2a164c1a0817d0467068465183531971046600a8c73007a186c30e8119009e053c07681c724fe07740ed8ff1197234bc04f81a9079e347208cc01518e616442ca859319160b9c651811900fa01ec0ac815702b6108c6868dbd197234ec69c823306a612ec6748d3d063a157c5a242e7802a31cc01e86ab0d7203bc04a817103ae3fc462b8d2f00a21fc46748a4b063e235208cc2e7002a31cc30586a3023206840cf81c51a7904660b2801518e6187435c8cb9023206a468e83830b1a1e323f5c04d21891e363f5831506a634f409e801518e616444358d390f1a07a467287bb097634ec1ec8d0d244624fc385924320f645b469f47eb86a634f4938878d8abe0f6469d8d410e1234322c6c01518e600f42c880cd018a33ec62b886b009a077c2418d390b7e34bc9298d3f06ce33a42db8b688233046465c440d9a1a0c744698ce882330d4c61e8d3d027a03ac92787870f12157c3d38d3b1a82044c222831525e21c2408c8d0c86a704f4075801518e606b40d58d1d187a021c92787890f0a1e9c3e387af022605ac18a838907b2234c6868ce92446446c66842e7802a31cc27d8175194626bc07581a1035632e461e80c9227d08a6342918e838b1d0c8394095809a0252093c5910b2652d2083c953249901762ca85930076528200ac05d02021ae435194eb00ba343400a8cb9081a049c65180e700ba34340a281c5020e1e743e48101061a33442c885951b2a446c674401580ba34340a285910b2a08a400a8d9519d108a60938ca301ce01746868145038a041c3ce878b19f608a42c68c3c845333ec02e8d0d03460f5c68e41c5824e)) (q (ReplayFast.packedGroup 6 0x7449b04311806e4422169c6c905a60c42265c1410229060e3fc904f200a224c28180738bf21cd2037c01700dd01c600b80e100df16fc41e870e80db18c42f385a88083005c0278c968033132c26d802b0845005e00c801700da01c416188611209006600c890500de01b4020807100e616bc8318183056621861cd93708307006447a886112b60e9c491838b120a0b8449e8981030524f649188610032256c47a932d12792186430890492af223c39a4923924626324a6d47b22cd24ae360838d2821241603680731256241424d49438d82502a482c943003224ac4e5890500da01c4161801911ea248c4e69167110e3ddc8b08acf12b5250e495806d00e614dc25049398dd60eec6a6492b8032264c00bc9230eb6005a1d8c2670761248e036807107424dc446b82c2917b088c2de459d8a4e1d84a25401980da01c42ce82c3117a006248dc6c50ec23e5a476c625075e193c81c8fe7201d006600c898c91b70b2489b459d8b3a235c9b886352649235e31986c511ad167646d864f00320e1c1d083af11da099c7e7893920fa246c2ce88fda09e4b72476c01912ad235e3af873c917b0e849b8403d871a00fa00cc8db075e235c43088bd0032198448286c1125600f497c48bd91ae533445e48d791b6006431389430c2b0e2c01fc3b5185900f61c3806d00e20b0c9b84019930e00f401f88fd0d92420c47e80410b5e18d44b0862f1852006446b894d0c9e0ebc35f90870dae41f4491401992c218bc4b4839b008216bc00c89b904c618544764c298716250a47ec9610c5e30cc46d8c35223e18d46148387003209c41c788fc985330d446d89610c5e0f8c4438c29185530d6360890498670ea431a83af1a42235a618c6531f05005e31a8016985b099c30a4c2b9e8225a486f4c298c6a3482613c3b521c1309611192c696970e3c8434acf872a4dc24e4c2c70f89270e44e881302c526e601e803f26e20c24159898186923e9249ac75f295124ce320866487ff18cc1ff49218d7e3eba48fc21d045d234e02388d2922f3f9c9a449118dc2177c38648f98d7e3daa414c3ad21312036320862723cd1ff6227851f20751fae34990328f8b16246b047bf8c4e1cd20c1c91f059a060a069c0850186460c06943ff8ebe1d021a9c6f10d920b349bb432f8ec2535216cc051009e1aec3568346852b00cc022922c812b0b6407f403b85d2005435b86b90b1e1a8c04a803b18fe06740c581a318ca03fc643858d1896031c14a8c8519260a1c6408f8b0f890a5601d80c7114632120c0cd01018e317201dc0950076067417481ab197e06a466181910d6e186c28b860b0d461d0c2b9907280770254174803b0316065c0c08caf018e1694626418185d232cc6338095002a0fdc35c858f0d460a1c655831107fd00ee0c0809505d200541fb86b70d7203fc2c68353189a031c6578445050e228c19780c1012a00ec67c82e918ce163c4c08e69107a0a521a9c6b70d7203fc0c0809500ae186c0af81a50346486c28b8353018e160c22284f909721efc143907318f234946748cd68f7f327463580eb22950d4e0af858d1892160c22284f90972495a0c0c6b9012a06043df81a30d46163c1438f8b002a228c1a98d5118ee335469187c58b36492a1a9c0950b1e0a1c00a873b024e228c1a98c6918ea4b4463d4353802a0fdc2c783531a92347c6698d2724950d4e07283528f7f0ba402b8cbd18ce039408287970e76049c38c927d19750ffe1758b0111460cba0c0c2e9030232bc65e8c67018e03946268ceb19760d4e25d83fe8303025430d86b70d7206940c5921b0a2e03fc2c681810f7e316c25d83528f7f12e40638cff024e12ec67e418180b61efc1a980c70e7606021a9c35318b11efe35b805b0d56102426e8181018e312407283ff18b5163601d85950b261faa1ffc05b2569060667f8c6b1a0203943e28bd30a3a2f2a04ac2e90c3a182c04a80cb07fe1cec093858d19fa32bc6428cff097645bc00a81811a0116362c683ff0182228c46780b184ba02c22c6c8a307fe2402206ccef063a344a1ffc3ff012a032c06180c1081a1634629815f039607d22c6c095018603041ff840d24321efc3fe8fdd04ba228c22282c30d0a163441447fd8f7e228c825892114ee1ff4406882998be31642db8c508ffb248435c858f007e52743fe8ce31a1e24441a589328ffb1ae4a4e803d007e33bc9088d13063a23e23dfc8a3088a1ae42c785911fba1efc82587fd101a00fc01e89b9293a24d448b9211002a0fdc2cd94db240a0c74640480d809a228c22286ab0d46217c3878685090645d23fed04b002a163c2c88c4b18be314462a831d126e2d2c49a859b10be095c62747bf84ba1114161868518c216360af81f504ba182c0269263107a41741b18ca7002d103622283ff012a032c06182e9018231346578483093e1a1466143ff8ade1aac35b83ff09ba14c466e43ff812a0ba4093840d07fe15d463f440d8aea32f21ffc55d01960ba402b805b002a15d46578cbb11463f741f384bb13921054406882909c906062308b94812b0ba46178095187e06042c18353881a049a0c0c2e9185e186c35b8181034206241a98c428303025461f8127185230ac25c80e500ae452a04ac2e9185e0604613809500b6120c6158c2901ca48cc62084bb2569060604a8c29002a0f9c61582e9185e) (ReplayFast.packedGroup 6 0x30da849c50b03c12d1e36b86d30daa2d1a846c04f00a20cf2838c3b520e1420e028825501013dd67ba9486a0fb1914321863f150d41c61d98a60a0d71b5c19050638b3610cc2ec505f8732246a396c5f90d1a1cb427e45f78bee0f8a82ec6c1071a426a106c20d228e4b52829c6c906b21c3a1b8c267076a0dc2825c2c907120db26a0c4591a811d262b187490e6940e68e2883aa04701d41b15015859a0d641874ff99f7e094c12a870e9cef39dc7df4ff5875a1b5c1c582cb188b3114982888729953fc68d7886e9fd701f48534b8d96ae357c5c64fad8c5e470c4264055981e3cfc5d9400788f61542002c08702d5000e12e82590531000600380050006000402a9150822f011c08b842d1f5913ae0a0842d097613aa7f2c383232e1ae416e8d2e987b0e3461e4fc78a4a4282651c0eb02d917fe2c786c70d7916a638b874b205640142ff40ad8c7216a2007c2cd0615002611e800f0f2602b4004800b19453ebe0ad92a4958307348294a7384ae0c2a38bc89f0e96227c38b902a94d71b842ee86c70e1d1c5e44f948714d61c5c326864f0daa29ca535c89f11221474875472f887211fc97747178e5e1c5c44f8fae8e5f1cbc5358717113e43dc5524a6b8e2e227c80788b315821cbe44f90de8e2f0ffc3978a6b0e2d3cee36285df08ee4e4479d870d088a0584038472f913e5244815436f8d360dba38bc519113e521c44887171fca3bac3a5902b0d1217d4327872f1f8d3f9644f90f69f8f2b0c54588b315491c5e44f902b0a32227c44885f50e2e43a43a54a6b94d6235a539ca891546152c4f24a6b870e227ca43900f0ff244943a5902b0daa29cc5358b6894e7157427d8a729f5f50748154a73873214a2535c64f14d629bc4598a7288d70e9c2354fa5889e52e428f91e29f371a3ca56446b871611aa6d1c38b1b453e5e1d088d69f23093c9c24f8ba53a02148c14f659eca4a727c4c273014e05c405a4e5d888e1282367c391266609c416786cf0c7208649b44da38c4e4e8c39a497d8e3e511a470c8e11e11255e3608e5c9177113c81d44699f1211a445d49038a3e43d2234c4691305206636f871088d3257c38d862f0a3e113c2348819102a206c40e880b111e21e46d189570c7e4b7c8b3873504c60e1c4be91b51205255e31784691032202c6d18957071e26144be9301120525ce12c836290ff0e2c1d48fdf11323d543b787330d1e21fa45dc9730a5e22ea662cfed0e6d25be3158cc512dd255e317851f12ae11a27c4c59d13153e0e3b094789ec7149c1ff4f4b86b24f0279ec3ad25113c3e7d8935099a30edc6684469806600e4227851f08d1397601b8035071a4fea6dec63b186533166628da292af206c4ab4da3806e00e435f85a09b2b03ac0b548ad855231823e4d25b05d61f243ce8c7680af03ac3c78719248a015c089416f8db2103c3248451094a22b42374017802e05ba6b0c01720bd354600b8e5c9a9b005c9144341802e0d020e1c0170385352e00b94c49a83005c9d74d3f802e4c2a3f2c0170fc934f600b8f629a77005c85147d3802e1f4a2d3c0170b4d34e600b8f3c9a5f005c8654d21802e4dd268fc0172711347600b93b49a33005c9be4d0f802e4c8a686c01720e1342e00b92f2907b005c41e499f802e267a0bec01702f916fe00b85be8257005c0954d09802e46aa67ec017227133ee00b910a99f3005c863492d802e24b213bc01704ed24be00b892e9217005c4854853802e214a42fc01710bd1aa600b86a8910b005c4424cf7802e3fe2675c017202933a600b8ff099ab005c7cd402f802e00ba040c0170101334e00b8635235533461118cd0813b027422e496f8d7e25ba374c7250dd11ad600b86b505ba0b6c13890ca99a316f47fa9288997308d4856825508ad1f6e2fd86010fb61cba655c7db2959329e32c82309847005c6114c9d827e044a02ac03500a9325e317948499271b8ca30492b859224aa37ac2cf0de9321e1c6940c990b00dca4d4c818e3e522262ac62518a917ce22385f298f71b048944c778276466205cc0d5017131d62158cd091eb0b3c47a401988760062634c23b259531860629244883312bc20c4a8d8c822a321abc6c906ad317e36490a498b71b2484e4c598d9246b2350c6c9237d0c2e364830a8d3f1a8435186a50d3e0c1262ac63f2071314e38d939698a31b049864c4f8e3e4e52625c631260d31261cd9364988b0eb499e4c438ec64c723b8c6d70ee1310631492e684bf005c224825f10bd30fe72783d31dc530f63b78f550592469c2fd836c987344d47af4c378daa4c2261ac6c51fc930ce3628742985b25d428e898e91930ffc4644c2b8d3e1a9426e4c298dc61372431c84d1e96218a590c1dd02610c3e364830e959f1bf4379919c9423052c2af81e8941728445058521142917860a9926d22a6518a171c5e105c5273600b92649397031459044118f2a203c057800d082126e612182a52595264e129815905f20d8a4c6c259060247bc3e640b988fe02e24c3c15f0ae213e437c92c309820c124c0d3f50aa925a6372871290b31bc426e812d0aad16e62dc885908dd258600b86ad0e1a4b8c130909292b71bcc37e915e84531114114493d8c86204c411908c92470aa41538ea6920b36ac6d182a51b7123d636494e090c3218472d83d11c8921861ee945e89b7054c811946283a3))) (q (q (ReplayFast.packedGroup 6 0xe84948854125d20e1c34a8b6517d2436c86ac03f15251a561c390730d2a43549798073172e2a44317803e80e7504c1d485a9294e226427e876f00e54bce5b18b5911662da45a892ef9fc640fa86ac54b17811a5632692ef1ffe2d8c1d4887f1dd61a2434a90d511314bbe5b68bdf294e3bc4349869b226e2a6a974cbeb17c22ffc28e839b17fe2dbc1c38b090d821ccc4438f7722c22a7296fc6d316d14b161d39434a5730d7c0404fff9ffa3ffc399412d825a46a2948c3952521416e360905aa5230b941d0929f14620e1c946cbfb0a962ff45f38bbf16d62f7422894130a3a529c27e526d913216a2201c403137548a66e18e191c5e332c73948358c4e20d27f4c6e309e601c26d2c6271fd21efa172c66105ca11148c7488991120a941548da4a4270f9c2158414a28f0e6c7dc50ada53a36b2208c85508221ea2172c2e50cc2125c29e9228a04304f407581151e774b143d24dc981d6489a1d8c2b7076135766ad8d51868241ca35ac6b90d6932ae3208caa842f42b410b45718ae2484a000c0c900011dde3198f3a8bdb189c3eb458187164cea0e7c1cf28dd08ee0a18dc8813308ec04c42298b0208a2197c6e3065d02b62f680ac849f093c3bb4453809a354220cc453083101c622280709a3300d4a2e45b98c9216e2649c6c91a31267e394899e85cb13c433091930cc24a7c172447fa28e3b2a172d2b925221c2417290731ab50b9695c92910e061c2437182e505fe11fc78742e5a5724a4438482e508ff41cc6ae42e5a51a4ae493684f323624a44385870909e2324c8398d8b1ce637a476c8f390192050c1258e1920420b9423f842f1e65324e38184f319260ca4a31528d8cc24a3495c92910e1249b481092dd945628a428e8a32a5734ae494852cb8d8a4282500c3ab074e2802948d2dd259649b427991b10cc2125c29e9290a5bb4b2ca2552d1a0e647f2965c66107421d942a48496a59303548f752b98e12512a810cd8b1db240846e152ad95264a9654d851d15214a7e29e84969c23012c7084c2d985a25ea948d07327b546767658dff06363aea430c86123394a3606a94d6a4e301dc250526d8a9645e2651c089194536ae06280cd1b5529a61d783a914d13f9e7f08fe7126549ae99083c8842f39e411b82d1061502b610b80aca19b4334333526581c20b0a931c44909f1497e0cd88ee9acb189c9cc4d639ac6359292dc579092d372e0a1813d1b95063630c860903190de63a98378a31b15bc8c648d391a631fa92ac16109f14636330918ca497144c9a75243a62e12da920c07706c548ee91d8edaa47f1a8c35c86b7125d358e0668d62a4773a542db8ed2a4731c3c7d88304a1c71b14871523186961ffa8d6c3d91ddd1d563aa86228e7f1b1439f48ef91de46b2037c0d900dd48b636482ff0e1d48ae14581b2a1cb1b7c8725229874214a290cc6bf20b5248e83f8fd48bcb179404049059246241490c8ec69f5b14747d650b58b121afc84b871f2169002609f8008a443142c2944e11808e384290dc3d11c6d48661568e92a3871ae435b91c29adb03b4a0a4d6b87162b4a6b4cd6d1ad20f5c6b54009863a002290bce3b1c9a0f5c721521382be4a7a6c8c0471b21329e20f802d1f7d1dde0fe8ca6851b0a343bb4d8187ba3602491c923120948467dc8342a41b09f41478622a163182c30e829e8c1f183c8584edd8c124fca149c43b084909fe13f82929d2f16242c58c2080274a44009818695df2bbc572851d15cd38067008edd063e3a5a424c8490ccd481e0d9828b036948160a1877ea38b1b04a564025804a471273dd2ad22b639ea6c8c04b1b21434601390d086f30de435e51ef888a12828f1d21d0a9e473a8e2c029030d470e07f8ce89bf3011c6fc51bf81520202810c2b701a5003601c877d0f121184947800d204146d604d802e9cf7165435e4a47948e27e26fcc04b009237e26c7c0471b1d291e1c78a469b2701146c945c18b3617026c7c0451b1d35e612382411cf535de6bb83d91af146be0288080a35b38f48d5cec307b23aea6b2cd651b2e030c6b450538dca414a8d2c04d019e02026b2c0c9018a3592872d0e50aa5444618d9110939f07c40f9808086eb23cc49d8375139d467675d8e3d07a63b2a5a3cb471fbd058e3208163168e51f2872c65d0a9e4392477c2b311de0f6c1eb8e449be3050c6f8518382a6460a8ccc1d528d9460e19881329b2301146c84d63818e032c6b14fb58552034a084c1431f6a04226f8c147027637c26e4c13d02963722646c04b191945d631c8f678d8e3d9a172c047006a1db438c82e509f145be01c9020a2db16dc18e8936a2af067414f51518d920bec35e42a7865a500a004c2a70011452e154831f0011305e7c38c1703e9451e15680d2a28b07343ab4bc5848a09247404a83978a0adc541514188ce034c239513b8e42099c3229347273d44e66188b68a26b0f64190512990e61f5a88fc43f09413f062528fc128b1169e36385a68cc718a4409881b08c650ec33147d38eb61f4a79dc6e11e75443e3608eaca217057406f89cca213146c96650bda17a4062875c71f089e199c4388ffb285e219a6b0c04d1ac143a601a923e887b014c21e89a8a197036c21f8498a18f052c4df50c581c21a0c223849aa14f03d49a250a58976039495a50a382be13e284ec71b27d930de16483890d82) (ReplayFast.packedGroup 6 0x2ef41338c52948b290c0038545012e302460f83a917924a2444c8f55113a34a45d9844d156e2c64a1593011831290e6948097000e15645218b650c6a115432b888502ca4f8c5224d29812e34a404b8be89a530e2c5b24b8d86c24ae25bcc6a50d5a1c3256ecd4b0e191bee03e944887d70f0c0f04097800e34ec31a80070e4e025c1f58e4d1e161a143378ec107ba0f547708ef70dfa1bcc1e3854503ae2214288860f064a35048148dc487d7025c00384fb16f20fac44b81d703ba077c2a281b71b8a10e47398f351c5e38646e18f3303ca35f2340c3db242d0fae5bc8097000e2e3428a81b7036a144428a845908b6151439384fb239e0fac7368e1f1b3a1a040ee83c31be60c540a080eb1946450c0894681a6da078471d86811a510fae33081e503ce0f3c1ec8add03ba0f0c3728d210bfe1af41f586fd0df635c47418daf1dda3ba401b80451af12b769b68add1cad35f625d943c9af3091c8314b8d800e18d45c6866f11092e365bc8175000d2de604b8b79078e225a5bcc097078e4db456e86851c752b761e786851d8d282e137802e912f39cc1e78f1c812f001c04b88970a8a1d3c31a84fb02ea06d4337888508b21d3c0db8a0b03ba077c56e8e4b1c3637b46cc8141287a12ec6e284391c912b7631a855f0d0a19fc92391631d7e3d9c1ee898d1dbd282e3a786351416391c342867f248e458c71b8f6707a2263471f4a0b8abe3bd41ea86851d7d225e04b8635000e156422a8657110a05945058a351ede276a04bc097078e225c4c18a0b07164dba4c1cf1b0abe396a44bc007012e156422a86350cae22143938d4904de05f40bc8513078e225c0dd868505321f345c648978cae0a0403693d108f60fd204bcadd000e05d40da81b70a8a371422390cb0c6a2de47b3898d012e19cc97a40978a8a18d439388850a2218d43308dc521962de42f784391ece1a1c6948c31131a025c0f08d911eba225c7378df51cea399473585c11c61225e2af81e503ce225c79b8e8f1af23c9c4c1906295bb001c0ba81b715ba06d2694cdeb0d9234a256ec5450c6a1a1433f866f219622147b39163131a2b745bd81dd078635c69cd86e527564842694cd6d181f454c4b44b8d95ba2dee5bd83cd079638d25bdce4107ae38e25bcc8ef0d06115a56ec55f07b60f6475b4007a0e6001c3b28e730eca2b725aad1011fa52b7678583db1db229d68b4918e800f154400385550e5209c431a86b51fca075c84f474b909a401438b4007800e1d2c5c08b79171e41cc5aa844f2076193c53a474b8e96001c470c8e117bd2b5637288c491c32f4c5ff83a90e2e40144268ba0800f1d2c8398c0f14de39347858765000e19fc3428c311d822da41ea83dd11c23bdc7ae8ee094df41cc607838f1a521d945378b7117062b5c36a930116fe1afc31590c9079e0f2c1d68e4306b22c9a537d073181e34a43b2838f14de2dec56e9301171929be1c78d7115aa4c045ba9097110e3d042d483af14dd35c61c78f4d0d7e2b4c9808b669a5339cc79a83cf1e3a001c2aa85511e66075c0ee81df08da386425d9228981f41cc1c58f0b1e0a39343b286850aaa154400384831d8211b47808db507aa3bdc0eb81dd1c4a36847024b87986e2bf23a7cf070abe393a3a5c05520e63c14726814b0e9630245c38c0f183e1b5425283a9093a3bdc3a7855503be36d40628d2922411d2e5b2805520e639345f583a91fea3bdc7a9855503ba077c70293d91b6901568398b65071630246078c1f094a1b541d4874b11323fec02a49c78cde271a6a4c635202d1bb637691f896334f5c58c49c78cf6188a07ac02521a203d48da492f885e10cc7904843908638ec0658d70908703340648d7c8d2b0054219842b1a910b96172811d0d290b96421897b05ca1a5449783411fd2271c384868523664b427f4c695125e0d0400a84b9002e271c382870920e632946ab8d11086609342648ced802a00e401d8c91008e4a32497c6950d6e1ae435886a30dc613c40d6819b035e1324978892e908713c434a86e310861504264853d1fd206bc0cd81ad0d6e1ae435886a325e233b27f4c34100ca1262676c8bf125d210e1ca82e50d2a210c7f4875b261a0342421c54d0d2a164425c84c9098a3fa4382870910864a7c0288c2d199a33b46488d471aae45b4688529fa44a00ec00a8039002e41cc6488d471aae3444652842b049a4a3609f80eb279d210e34a80d10b220e1c26f85190ac221144218f551e8240fca478b689fd31a5429489c7185a356a4e3c6950d463fa434a82e50c26182c27986870e16271c68a42e5872a4a7c98e82e5070e15349465321845a00ba98ec2e514614c361c3931ca52322cc5b442bf857e0b0404040738a3a01ca34ac6950a9a28ac1d09290a5df0e9c4f2529189be4a449778a331452510c50c52ef8a7e1a52948c54d0d29416e1cd8b049ef70efc0964695a5224bbc7bd92ef0d2a137c9868a2b0dc612b462d8a3313e6416c50c530da5de14f434a8a35141a28cc51183a91dd6226461e839b13e54c1e1d483af13a94bbe34a9291261a28d41cc8a2914560e1c5199307144622cc51792ef14314c3634a8387261a0e84515931d94524b74506807314654c3634a8a348e5b1cd43968732a6171b0457f53078a3a3ffa979c3ad2032403c5594aa9875a40648078aa8a5d3179c4324695872a)) (q (ReplayFast.packedGroup 6 0x17ce30e86b907260c4c1c2433f8c3a1ae41c1810920ea30ec65487510eb23e54294854713a909560ee911c82131ae419f8109120217cc03d825b04aa4ac40c9830a84ab042448085f304b6228c19f861d0c16095408c829c84ab042448085f304aa08e42ae803b0e76320c0938d45105d042619f81090326488c635c191296d20be7cc882e91ef0e6c2c6c61d0c1636c414e41098ae6187435586a30e1a228c30581090b1a06ec844829c82131aac351870d04c226f42c78591200e1254020873b0076228c305848d19ba0cfc2c68cf50aba18740cb829b243e30ec1708b8d12e223dc084853b011e1e32084c6b901a247c4877902318e2042465a48f782fe14b429783c30f3e34d22c6c33f0d561a8c0cc857d03361c3445190b0867f1874305833f0b1a24042f988a304b6538c83a458d8ae60cfc0ac86ab0b1e1644351870d137a09848038d0d0b1a15a40db82ff2811163635586a30e1a228c911861d0c1606a414d433f8d461aac19f85730e210cfe19f8569073606d219fc33f0ad206ca19fc57301b636c435b855d0d56187435c858f0c161644351870d137a228c13090070082123407f8cdd0b1a315c19f8d4511ee06bc14d48f79be226bc04781e119fe31ac19588f69a8b351400a4d53a44652da691d1711ad933fe01d8b45105d33664948c78995330ec8374c9f802a32a46a94c6f802a348c637922f193d31ae00a8cc719fe4f0c6354b45968a3362417c01500724af481a882f1979427643b90898736487a837c0d10786408c7ca4f99a4b249827cac0151a6231c49178ca09dbb031c6264d7784b653626b4c01500724894218803b206a20be4178c4699b332f40a08c7e990701240238c82927f340c1258243127e30ec66c4cc7848608f46634d2f842609e469743eba39e0faa5abcd771ad11a1e309860b28021a1a534c1dd267d19e65348a7f074e2d5a336c66d0cf108de26c8d6c8403184410082368eab1c9c7cc437b8e520dec3aa421b9dba0a643078fdb04353c8e2418f4e9dcb037c7ca4ec788723712146c6710519241e353890703fd351621584311a891bee22a86fa9d5f4f7c9f84c8d84823232700c0c72295379601a80391bc937de975837c86370c6c7008e03063a3a7a444c8891d963a541568dac85c71b8c97184dc846f3efc1718236801338647578eef1db200246e14dc7885a10c4791431b9c020c6c18c8df6847708ec6e34e5f886a10cc72f429785060a5c3114ea79d8e36e47728e0900123a9a6f8c01518f232949178d4e9b9f39b43d18df29b8f37c46e781411b8d418e27984f1010117961d686d720de47322f1c5e30bc93fe608e8ff8a0470ea49a05017877a018a7fcc2710c763b7430786229fd701dc8114b0399a22c0a770c06d050a4a6a424c8490ac53b067eb85f922511dde3af86530eed23f61da88fd286936d66da8e051dc23b040048ea09fd32abc60a8223169120de25288369fa70ebc1d68a6293931b744e4441b8dde4ecc8a7841b26413e4e9d0889c9f0f515c9cf4b4f96562d3a43ac6c910e93dbe88085be861f0b341874875971a1c421b7c153233d060ea0983a9030621d47e4836e9ecf1fdc9624f5da8b21ace11186b29ea71b1c3864f4d98a61fda741c5dd1d06422234ccf77074e1a649ff4f378432533a796c6bf16cd3c864399356927b24f441d436f86de4dca776c34b26253ba61d88be49dbf196c9aa4ebf8d5e1c4275bca93173250cc5de493d8c5224f22dcc40f0b713a3e360909c9d0718348ba4b158d821afc58a483788a220da73ec2072946223273ac0bb07d539be1cb91169cd70ea4905902a9ccf050c6bc4e65987e3bea101c2031ff1002606380089cbb1abc3874e4d8d4a1ab43874dcf847637c46e74a018f7e28c24eaca0113aa0e944e940fd81fa492a725d0291fd649042504e4980fa01d424f4e3f8d0a447a3a7c74f07160e3c4f64e37a6da3b1c1e78e3a9c6b10fc9a94d67810e02246b34e3181be3e1a712cdf5131d387e2ef8cc8880b195c94c84049c371b943ee4df58a42259202ac055146537b605c8027257d36be61987649b4303843418e5c9b331c0437b86bc96f72dec723921b1c7d36468608ec3079e3b2a6c0c0d51f2535de6bb83db1b0135f69bd80f123ed35c634287649a9b328c8f69120993b0c6c64e4d299306464a67bc447232532ce7b8840500fe49d260fc23d048639f2604c435085e3cb25d9cf351c3212ec7994b19891612447d34a6f894a11448f44a45a2ea086a4e1c9c3290d290e3608b088fbb1b248de44138fba104a4fec6bf0d822c024c1c43f08720fd23a1cbc10e862a6a470c30b236e1aec6a085168e872f4c59f8cd117ed01562908a18800f001c6a689fd11c2001c351860b0e8601548398d2491c3001c6a680070d46182c3a189fd130629bc4708b6c93fb0d0400349839a4634942af8cb2912f356c6a9855f198506160c28cf6906337cc73384bb1cd9180e0ba8516800f36f4003409790623972003c097000e17f451580071a76025c00385fd012e1d94301898307160e3c4fe889713da435c1e249fd8c060e2c2908b5093071d943018983112e0f1486b874e93071d941e3936f13051d3e50a838913f9180e3a78f0a8bfb151424b4097800e34ec04b8b650bfa025c5f545fd9a5229141d48a43000e151404b85fd0c0640ac44e8b991526) (q (ReplayFast.packedGroup 6 0x69404f4015802a0fdc35586b70d62163c3518e7b2162029c60d819d031633a48e181292311049e0d081a5023b3e8c64d40b5801a02d40af81190619027e35586b1013d02d600686ab0d46047438988cf02ba104c2c391b10346005c0cf80b5092e1a1443b40b58c3a02d40e391c2823b003406f86ab0d46111c885871112ba161c250409f8396071c91f4061834e003202ec05d049a0904670405d9a2608fc677400d801a0174114806080bb017403086ab0d46228c387405d80c2003435586a30e120584385825d00ba488c07081d900e21f9404f40d9a89a11b400a94c112f612e47128c751a8d027e00a83f70b1e16445a6840280bb017403086b9013e3e3414381bb00c2027c170800d0e1209740708445008215e492a84b918fa50dc64a409f813e0184898805d0c161a8c00687090e7a097438581610d5652dc06c87e518ae1a5422281d900e2010483d8cc3007604748c7897b0cc23894093411d8aba0b9204fc061001a0174384870b2262182c35c88810c161a8c39e801507ee163c6958c7d19b62d3456d82eb16390186006806100ba1c2491b406180ba0184661405d801a0474114800d00ba056c08e86ab0d46228c038922d2811017608e805d0452003202ec09f001a046402e94c10c161d046ae405d8b22164c006811928ea047402e82850d561a8c2ae84f502561a5438780e103b20974020907b00760b944698c6685cb00ec00a8039257a050c09e8c648257228c08e4127802a00e466b8c791cce355a08ec12b024e003408e809f02325304172875f1aa10b960068119023a3de4940812b801a046408e809f2982182c3a08d51024f027c00681270e1247f2093c09f1ab504762b7800c823313bc172409f801a1aac35181190af20b9404f88a301c21c3c342918a813f00342bc82e5023a1c1404f9189002a0fdc35586b70d62163c351839b1cf5047608c8d14813f182c0d7809e823300342bc844502130b9492a409f8c3a0a72006c109001a24042c8858f012f257404b405d9fba2c8a021c78b249d003600692230086064c635404380ba027c0db805d135e0034911815902120bfc6f5810f0e76038c0938c5702321c1c0218d45168a00ec6a78cd71aae32446a383110f5249f208cc05d001a37ac39d81271a8a2d1401d860b135e042444b874120e6353c65f878d137d027e006809f0c3a06a406d92230c1602c414d409f80ba182c00681a91866036c4d7815902121aac351870d137a225c13089cd087a0104173899b185a1e3202ec00d035a06ac6a94043823a41ca006c0151f32010c04f833f0e0e017465e8c67197e3304218812b023221ec2298c2f195a313491a824101860032095c015197a10c439d8c7f024e429465d405d867e027c0218f99021204ac0dd809f0c1604247cc8043067e04ac61982e90e0e005401c83f70d561adc358858f0b22165435181190e76049c62b8d450b1a096473d8c3b050e0b849008d0300ba1de43cc85f28b1b0cfc06d80b10212010c04f833f1f3241d4095c11d0e0e065c20982e90255104e00a83f70d561adc358858f0d46096417e8e7a82571c1c0958ca90b1904ae00a80390b221654170836106b24804095907b0e76320c0938d450ef21e6420985f38be638946a845f39a9e31e48d08c90882725ec1a08d6920e6353a19fc043067e027c44b8043021201740dd433f8d561a8c38688a3032e427204fc33f013e104c00a8cbd0862319c02181990d0a066ca5b8c9b1f7a30ec1b08cbb0256429463f44139986027e04f8ca9067f010c0cd882e813f1aac351870d1146010c0cd806180c23412021c043036a047402189af021248ac04f9073197d027e19f8043112e1c1c4d7810903660a4483982e9002a0fdc2c78d4f18f232946808d570862039c49f94dd12fe5142021c11d0212010c0d88529013e228c4678c6f1ae1027e06d8109013e1c1c637841300760ba49608edd195d104e068861d0d720e0c00a83f70d561adc358858f0b221654351907504b239ec61d82e124020f0c64590231a66339c6988ca118e233c40248d18813f1a8c35584fb02121c344de8d0504c25004978804108da00ec0308c99189a353463f406187b634aa021c1090086228c46786851ae247042944043835e3e64084809f00c206bc2948c6f008501861748caf019630ba021c7650cc203443838015007216442ca80430b1a0d6417e92010786408c6678d3319ce01246bc4043802a00e41fb839313aa36c4035804f00860144029806505ce25c483d8d450932292c030846d0bb2536c2098d2681ff154c1de8550813f163c35586a30e1a16444de90072112341463e81af1f32042430d861d0a5244649788c571a8a027c6b180ff002a00e4027887b1216331c2c680e30ef20b8490440ff8d721adc08480ff2386337c3438545117d0cfe084833f1be217cc35190a08be726bc839433f867e06c42f98739193d17ce19f81b10be623dc654c0e1016131be3ad91c093ab187435c83850ea2275419681dd0791275635586b10e7648fc24181df0ab117ce19f81b102121aac351870d04c2228c4de86130d6225ec29492f1247e17cc2c6835920de1d5c2a383c0867f0474084897b035e31bc30e86b90706036c56c8f8d171a0a1c19f89bc80bb00544bd83410c16065c02e8c3301c641cc66c8d4e905f18743058199053d) (ReplayFast.packedGroup 6 0x1d64a134121859a435c829812124c5228e109873a8c0f181c802884c867714741c58f5b09f908de19d82368eff0b443bf433d867a4d0a44bc6c1071a4b6416493bc9117077482b429f857e18d4138839526620a7c12d91be910309cc505487b8282453243bd33f0361216e37286c90d0e46a241ec3c910c120be2078fc090530e3c6b5480590ae476c7d147f38c6a104a3eec0c9218d1d061d683af14c1148e1c78ae489c72d448018b58824f049c877433f8e8214ec19f44898fe62f7219fc5230a4e0cfc5ef833f0a4e2fec271833f0a4e1d0428c84888eff084c18544898c8214d424444e3867e149c5ff4489974222ec5e9433f89120cfc2918bdc867f122429185190fe6138c24487410a46146419f8be10c821dfca0588871e821f74a588da314c51f769a48b26867f148c28c817317c22cdc9a488990ede4ccc19f448989121f745fe8b9f0c5e2dac3fec38b007e2a623eec4890a321f7406c84890a3220a2244c48909c753343a044898afa1222247c6c70bba18e483b44898a3212242478bfd167a3fd45b5448f89121d0428c8bfd02e62cf45cf8a9929221ff461c8bd10d82347458244898a3212241e188292046396c81183c31e36052ca6986410aba1f7440287fd091e138c8be882d1d961eec06681e890532dbc6d18a9c89131d0428c8173105e534c2448a8116662e4461c86c126662bca244c627091e45f42448829165a216c53c4829907a20a45308ac90d82325a414c62710521b04529885b9f264d2241ec393171a23ba417cba3153a325c36086bf16121b3c5f94805951a189c5e18b5916662a0483894b12132099c44e868b12f91fce5b187559b462a423a0c7550e82149c519478d8726317a3a0c741146214643c647dd96a2368c53c478d8a6614dc3138a23144e276c80d94588eff1a2443f8b628eab148c5144741946a28642938a330a3218bc518949113b60ebc9cf8ff1192d1cf636089f28e771b8c4968584893b129424e47398c5218b45f746078b16192c30345b98db216e217ac6e30d921c4417a858e8e0b162c133888a801b00343aa437b801a0dea374c00d232119b6006866c8d7b0034697428d801a0a3214bc00d052d0dbe006836e8d7300346cc46b7801a454235ac00d1c351ac6006920c8d5700344e346a3801a3522350c00d0fb91a5600691f68d2700346be40f5801a03d2343c00d252d188e006923885030034140427f801a09fa30ec00d1e1d136e00684da8bc300342f0461b801a256a309c00d159d182e006941e8be700348a94595801a1ba22c9c00d130d0d4e00683528b23003469e458f801a4dda2c6c00d28c502f600680bc8137003404d4587801a40922c2c00d18b50246006809088f3003423c457f801a457a181c00d06050c960068324860b0034182457b801a4b0a2bcc00d2115134e00684d288a700343504335801a0cd221ec00d1f6110560068fa8882700347ce440d801a188a201c00d0d790de6371887486830f9c20a433f92862bf2186c85b28b10bae006872506f10ba6166834285cf19343238a8685cb1b0435f8ae885474ccc5aa4229801a303a100c6a71d7d076600687010bc1071632788fc83070e2c0c140b5864e02d20e1cbed040106e63418f6e8303038471f412b81863e2a094c38b27c501ce1c580728077191401d41278c6a1ad208ec5832365045e193899281b3147c7f190330d12113c34993bb09f9034631490ea816b094481e40b1806e35e204fc7291fc9025e0a0811680c31a944b0405d80aa28aa026c42d214900ee1d38fca802f2e6c0e28b9c802b0384222883c801b187430580170076025c0068229053d0036030860b012e30cc00a8051002e00ec384870500ba014c34a800d0b0a013c035818b135e428c61684b9194a33b4688403b80c2003404f8189135e005403280170b0601ac24c846d0c161d04027803b00a6013406c8c2d100a32941518c5c813f00540308065002e003404f80970ae206e204fc017001a160c04b80610c161d0400a804f00d6163c0ce818b135e428c61684b91a4a324463c943705c20bac3f98cd6812f005c00a800d0232160ca604061802e00540298051009e003435c858f0b22068403087090e0a33340d38fa30fe631b448a891911f6338c2068a7680c300340d086b900c2069408e861d00c21ae4006818f0706069400b8015034215ec033804f00d201ac3558613216244ac8a280d1214612e456087f106c6408c1708c71286e322200bc09f024e005c00a806500d612843af8096813f187400681a7034a049c00b80150c160844342829e802f005430580170e82049c04bc2e700a6013c4b8897b1c4a1e3200bc6ab0d461c34006861d0c16069c0d288a3053d005600b809f0452003405a860b0c3a455c00b809f0e0a02d404b800d0b061ae47d1861d0c16005414d409f816a025c006801702be037c22280810c161aac30e86a300e21c3c12d829a812f003400b815f01be111404080b50c16187409440178b1e16440938017012e240200bc12b001a037c0588127001a38c400b815d01be273404f8341016a182c61985910b2a41d49118259187606e469f920120e6070c2148d03246a353c6528c790302051c3bf412b801a1aac351870d22161c42093c5750019027e00680b50d72027c09341298d52096414d409f801a15fc718818f0342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f246eb819d032238f471080c5224111d6683843f052e3b0c31a84130502019c23a815702ba34fc184874e88eb341c1408e81052e3b0c23a8dd70f9237fc0a988ee88eb341c14b815911dd108616e81771fed0cf6138934a865f15cc71742e38dae46ea0ecc6df0ec604962b788c4817f049429a852b091a047c27786e30ec602fc6aa86a50466115c249849510a607643178a290a3e40047f188411665076605f8535065e28ca092c5350a6628d208fc535143102fe7b185690be2233c2f789cf0a5614d429986e309de1d8c203848d092a020443a833d017e07646f5811f024a080487793e8817f19ac33b86830be217bc04086e3080e02fc138841327de1c544ae40bf8d0617bc37188750be2177c171827304de02fc7d0892d09ba108401593e91f4e1d3c0478db485c719dc34185df080e1ba414d847511d21a1c3e682e2867b19ac33b86830bde1b8c43a85f10102177c2038395067a1ba423a895b0e2a250c4aec09108b9256e341840703b204941e28860867b09cc13780bf05063e8449683c7067a37ac07a81b2867b137421090d103663e9c047833d1d4d250e37182e30e2a26a404e81b2923318bc4fe873691fb2ffc8078bf6919f14d445f48cb86ce3652455c0eb063e044a44bc31f18e64a0a441c519289614fc96e45bb8c96088c2dd475f806a00dc465889711551a2e23d92e08d0f4fa428a81b48b3f225434343b78eb23da2134c59f16ca09a45f593c5145509a62cf8b6512f609a45eb8d39076d09a613483b797d21a2c985859f16ca28ac57f8a930c9e436c138934d16720e3c36b91e684d3167c5b28a2b0d1605cc57f8a930c9e436c4bb897917122ce436b83b71fbe227444d889920c23fec88a8b990a32113c9638f3f0a02088434b84a9095625f413493288d1728ac2cf933516c9198e7fb8f491d3516b66d7944a8b3f167c59c85ad17d623f45f390db269222747e28813152600ec9ab821d044617445f28edf1d6d16b63af8aff119e2fa41c5859f11fa2f9c54985ad29022f8a2cfc8fd17ce1d7c57f82cd1456167c2e88663077e0d649d58fc32319198e2cf85d114561d7c57f88fd17ce436c5f590530eca1a2c5f185891526099c9f08b9917ae220c3318bcc8d17167c2e8875f0dfe2bfa2cfca2b0ebe2bfc16683590b3e0efc2a793cd02421d645f485470d162f5a2cfc59f0ebe0e6c57f459f97d61d7c57f835911fa2f9c2cf82b71525202e83c863b255d167e3af8aff059a0c2c10388fd17ce0ea486d89331fce21cc344880b0b3e3ecc5f148fd92322fac3ad88fd1455242e82990f121ae17bc75248fd91fa0e2c48c8beb0caa436c4bd93d50a8e2ce45eb87d30a9e2f8c5de8a930b121144328890a923f056c7c89014923323f486d838b21a923f63af8aff126a2fa23afc75f11fa3da45f448fda1b6469c44382c90712247a3afd0db12322fac3af8be9007a2a4a3afc75f12322fac1d48be711fa412c82788a1290d246651589190592436c5f4838d234e221c48fcf77258a2a4a48cc38905921c8486d87590a9e2a4c5de8b99258a1944133844d0fee4de44198be50b121ddc32c8be317ce4f542d649158dc6163a345cbbd21b62a4c235c38b04ce11ac345868f189e3d9a2d6ca93167216b477446638a9614d448a85410cc624645f3891f17c524fe28c92ca923f247c36286250b122f1c5de83a9290e2274411881b08a23204850851922822e6248fc3a9290e22643b7891f127e0e2ca56493f8752521c3128589113a2f246408ab6923f1afc5f449198a6a15045eb466397ae0ea448c8be70d8e2f1c815889d177a1144331491997ce2fa406c8b988cc7428428c86631731245629a854d17d5242e3908fd0920318a43eb48fd84ce2a4a47dcda707b236a220dd3b300a6106a1ccc63b121623f448088fb073230d428c8a190c822e5481d844b082640bca3586d51fc2226c83086191fe62e4432d8a79165a2b846128b9c921723f45cb886990d214943088c34920323f41cc890a91fb2d4448088fd073e242e46b8b9e92032d4447e88fb172a1b547f0889d1f8a24042e8907927c21bfc28c8b97173651ac2e98b91173a3b7c10e803b14f124065ca88fb16a223f483c93e10a321b547f0889d1026190453c93570bf240ec5cb48fd95c22e541c486d511b629e247dc745075a0ebc33c839913ae40bc52e480586960e3c3608f4307be17d48eb8800826f04dc07b8804874f0e9c53d47ff8a3a212a1d3c8fb0ffe2eb447e83a715c523f65d588f78c8a0adc1c786c11ac90e9e39583a7278e286a3ffc7590ffd0e9e5a98a7b175a0e2c1d38ba70c5600fc5d78a1b290223dc3ad8baa91f71d6c3ffc8f714350e9e5d688fb16a60e2c53d89670dca1b1c48083a7056e2eac37f87d315c62ebc46d86d318962ea21d3c90107160e9c47e834906b21ffc5714901871617442f38bab23aa21c47aa876f1f364b1247ec6c704ce25a447e8baf007e189c37f8bab1202309c57149018c9e1fdc8278fc51142403c158891f175123f64b387d3231a2eaa47dcb53071629ec1338967165e41143fb904f1026228447d8ba720322ebc3e99477175523ee5978a7b265a2d4a47bc9670a9e2e4c53d8547174a23dc03193d30fa60ef45978ba716a64cb45d688d704ce16241c390450fee313c31583a1175923de2a7853b092d234e3ac90f8919f) (ReplayFast.packedGroup 6 0x25c116cdff03ba3b2a04bc13d2245015e23e8dff0382072c0e68e211b5a3b2c04480971d2a0c7c02b87930f221e9c3d892671bae232c0cf8ec280af11f46ff81cb038238840e68ecb00ae025c74a822d1daa057c6d682ad011200640989245044a02cc0608d7f08da1f947698445093e103c242822f11e108b618f8dad055a12e40a084bb11563b4c3d587a90f961e549228059045616c44354097812e3b540288019088a34fa04bc057097211f46ff84bb1da605040e08e21039a3b2c0e58dad003204c423d843901d607340e080971f7e0c54a5781130f4a07de3d8855109f6328a04bc02d04ea108c82b822d2685015e0e68ecb039636b404b805700a2101202bc057003234fa02bc47d1bfe070471080eb00ae3b5426587a9101e072c6d68089008e00640fb409788fa37fc0e08e2101d6015c76a84cb0f52203c0e58dad0112011c00c809703ef10a4223843f08723b3c769803907ce0d0400885b12476046e0fb8230812f152c06f809680af11f46ff81c11c4203ac0e68ecb039636b40f180190262341c26f815f088a037c04091af1d2a0ab418f88eb11ca015c46a811b0aca131c2608797211a4074a6686a10f56211c1a482c5128a23443e587df06ce4b5463482ec880b3a5415688e48347039c7294019803211ec03b807f012f04c424c40198032101471085a31c7a11f46ff80eb0c1a1e943d880971afe072c0e68dad1d9602240d188cb1d85025e01980191da6168c71e84051c4211f46ff80eb0c1a1ea43ca83490472072c0e68dad233a030c890809708da48cc76a460d88fa37fc64e81cd1d95168e03f806900ee01ec11c80191da6101471085a31afe18346d6813125e118360648033029204c424c860d08da4aec76d460d8262352c25045a38b46078c00c8349035e23ba2d1c60d2896168a306c07f026215146e245a39db204c48394405880a070471e440583ae078c00c834910c106fe08c88ee8033006403f81311b8a3aec03b807f026206fc2504261832238820dfc65720d1026609890cb241e195c04c41099db604c4219842f1d9e3b4c865920f07d2101200ccebb037e38f412c8e81006e01dc03f807b19aa3a5402482611db635fc00c810903be36b42d18435086610bc76a8ecf1da6131422145a3819208e403b807f02621db43c7929d08da1262277cd7f010e3a04761924f0f121e143e387af22fe446a084ce3d027a07746ff4019837e38f46bf82591d0200dc03b807f00f6335474a81f904c208e476580191b5a04240ed8dfe821308e403b807f00f6335413082591d023a540fc8037037e38f46bf8ecb003236b40648edb027a042476a92730f5222ac26ac1d51c41042603f813102123642266d24f1afd089e0ed8dac8033032474a80491db6021415692830f261f3c8d18227062a0c7c2d8923b1bfe006476a847f829650920dfc07700fe01ec66a8e95099a06f40c581bf1b5a11fc6bf44cd80ee01fc03d8cd51d2a3884266819f0346375c6bf808708fa37fc0e581cd1b5a3b2c0618896899b11f46ff82591d0201dc03f807b19aa3a5476184cd0f92375a266c19d000505460a891b088fb071c0a882a7826246c20a6cfd3275104c60988dff08fa0a9c76a81471bae03b40a68ebb029638f43e6819d033e0a62153c47d026237fc68385831c7a05240a18ebb1bae03b4266847d0b0638f40a48ebb026237fc0a18dd701da0a9c6f582ff1b21133626684c3060911f623e856f1da911f62ba847c899f111c841447d826237fc2ae8e3d09de0ccc0f494bb0f7504c62ba8569026111d60cc8e2087fb01fc11c841f07ca45ba098ce3d0ade04c476a8ecf08ea110c1fe8ed3009a375a098ce3d027a15742b78ed5026236b406281e90f7620b462341318ade3b5471e85a50906388409891cf1afd11d629a85310a5612e42ae8d070aea38f423a805b086a10b41998edb1da637fc1f484d5099e21ec672847d0b46375c710809b01de267c0c344758aea38f476c84751afe44f46d680c524f111d62ba8e3d0aba1f721feced90abe0ff46bf81911c42110c769842d097628da1feced90abe052c064813103d238843db87bb0b4a1e3c4168dad253a11b430684eb1da504c676c814b0abe03240f487b907fa3b3c3cc87b70e3200cc97d80871bae04c46ff80eb19ca49f425c8ed3088711ec30641319a0e348c076814f066604c426884d90d4504c60a780ed029607a43db878f0f7629a40988ecb03b60cdc6d692bd25063a548c18ebb25ca2f142218eda886f3b646bf814b0abe03240f487b907fa3b3c21b8dff10ae4cfc37884d108e90ff621883fc886f052c6bf80c903d21eec41684eb1da61edc3c7843707d21a9425c860d24ba11b485646a5829635fc06481e90f72254c3db871922aa132a351c6a1021d1a1e0ea8dad018a3b5476c86a30322375c2af86868d4735fc76a814b1db2157c06481e90f72254c2d292ab1b591a1e94981d31bfd17a60eb84450ade13e408c8d9089df03240628d7f258236b223acd0710ae1a846f54333886210b47678ed307d24aca194cd070296052409e81431daa3aec6ff8dd710ae03b499f833306521a7c2618402852f066476c428183a2364204cc43f26a610fc7b88d0701b610fc351826f05023a0414b8ec308da503c2cb93f91efe17a46648e9501321f0c3c78475206e46940278dad1bfe)) (q (ReplayFast.packedGroup 6 0x11405bc0c5016e36b2022c057008a38840d781a91db2375c2af8c8e812f006409880e701261e5c3c787af02da13ec07940579afe03240228e21010e00640988057035a375c07380930f2e1e843c787190f5e201c0b684fb012e12e4079c55308da120c8908dac812f006419484e9022a0ccc6ff405783c6006421b81b2808b04c40cd8ed90053157c1344019805236b426a80291b5a035402b8e3d012e35fc064801912a6045c76a80451bfe04f4023813101d61cbc769842d24fa1ea40ef84831b22500476d831101e5025e0148dad012e045c76a80451bfe12ec76981310e5d025e0148dad012e1ea4407813101321cbc7678ed318ea11b48e74097808a37fc02b81091c7900660228dff00ae38f43d28019012e042642a8dc904c2375a04bc0451bfe006408b8ed5005236b425d8ed3090e473a00cc01900ae042200cc0571c7a35fc3d280451bfe00a46d6801903aa077c7108ecb1b22025c0438315074a1fbc6ca84230f65045e02b80291b5a00646b081610213218401481df1b5903ce1488e80808b089c014c0291c42075c02240aba3021e92022c0450052388402b8e3d10c205842f440458052388402b8e3d0d0e075c0cd8d90805303cc36481171bfe03ac02b8e3d027a059405581a3045a02240628045003204c401487b30f6a1e9c3ca8dc9012e02bc25c831502123aec0ac830105fe3a0401b821f1d2a139c11a84850786413427c410988da0c5425c805700320d2418e88ef1d2a0c1c7df8e81005a0d14214840b062500a607982e100ae045c6ff80eb1c7a04f405583a3034602240628045194605ac27d836503ee07a40148ccb22424adc25c86dd094a1e4c18a82cb0f8e0f0c3a981091d7623bc1ec834d060e12f474041098d92341c21e82e100320c0417c8e81046e100a014c0571c7a045c6ff813d018a07dc0f4822d01d602240b5826706ca328c27d80f30d920b8405583a30346341c236865104423aec18082f905fe3a04761836900520c541e187530a9a10f420182751b921b743f38c8509de0424270870b1da909d600c87ab0f8208de88d8e95248608d2014c3011d020be436482e11bfe059402b8e3d0032025c3d587a50f82254c88d924d1d2a35fc19583eb1f7e08d42a6802924863e3a110c22d0ca203cc17081171bfe03ac02b80ab0746068c71e834907b223bc1838bc5232a099c18e8923208907de11681171bfe03ac044816b04ce03cc02b8e3d027a02ac1d181a3018a01143db87bd0f1e1c640578dc9012e194416582370dba194475d87e70602087c01b8e8081e708b411086510262015c71e80ab022e37fc07981f701d604f41d181a30112031400c90411d7609d4651816b04ce23bc1ec82370f4a1c644a987b703d20bb43ea82b1063a08fc8ca91610ff2401459a81a928b244246bf42ed84ce3d548229161159109d602b8e3d027a00643d987b50f621e9c3dc8dc904ea07a474a8fbf1cf200a47409351068a138476a4237812e0b2c13a83d91faa41fca1a42218262015c71e80ab022e37fc07981f701d604f41d181a3045a022406280451996448495b8d4d094a1e4c3c8878f0dba1e9c3d887b702d607a42b2923105963aec13a83d9069a3a5425e8e791d0107de09e80c5062a0efc04b92b70f4a11b40fb40f380ae045c6ff80eb1c7a04f405583a3034608b404480c5097215042a6854b1b923394665943d0f4a1ec40b58365078608dc07984510ca2015c68382ed044215ec0df42ed903e20947aa871722c22c2211bc057022e37fc71e84b91b92031438c87b703464efc477935105d90886098941710b1045e0ee80ab834608b40b280ab00ae341c76581e1055a3a54430823701da045a0d1c22d0112375c07381a31bfe10143cb87af02d607749db41a39bae039c02b8e3d0112031421187930f6602bc0b5822103461e92110c22d04ce19440b280ab00ae04440f083a301ce38f40a18035011203140228dc9012e1b7416592310fda1e7410f8fd50fce1f541ec9214843f12e4236821f044240d4008842908160f94189c41f1da508b602b8e3d18c21e4c3cd8341045a3aec02b8e3d18c21e444a983d91d860a445e28e81062637fc3c987a7012e0c5c6e486dd02ca02ac0f083a301d604f43d88089018a01144e58ca302d60d2c25284bc85230a4426644bd89721f1c098803710a21df41b684e10fea3b544138faf097a10ac767422d80ae38f463087930f4e0c4c6ff8097062a372425c80eb027a08b43c7879112a6031402285650d920c047408037249a12143858d7f1db60424123876c890b3b5493e8ed323fe21aa189c1dd062608b402b8861046e03b46838117822e460c268880908050c4e11680571c7a31843c9879b1bae050c9c082e1062621841b3c15325410c4e02b8e3d18c2375c0a187930f364e04170822d00320ce41898ebb24f63a047dc8a6b1f0909d618e8096845b09d474a83671d760c6418e822c86cf015c71e8c6104ea3a541b38e810f26121418a87c70aca0b8488d456582b200641b144858f26108e3cd840580ae0d0471e436780ae38f463087930f360d0402b8e3d06ce0c0418391aa86cf0c546f58dff063a3aec0ac897284eb015c71e8c610f261f3c74a8c691d021e9c04b8dff0f3609d41d188611b220bf46f583418126375a176c1ad1daa284476c427580ae38f463087930f4e) (ReplayFast.packedGroup 6 0xf5c835401da666004e0558013003a007c0bf8c2c803f251400e801302ca006c032806b0752019c05581292206413c450900f00d212843a28053003e09d411683750dda160461b899c8253243c48e851d115e05d44864069938a26c428e8068815724fc0094069935605d4463406780ce004c00e82aa80cf0074009851920f230b40ba88cc809f0c744ba401d82ca006c45f853902ea05cc29a8067003a01a41d48129135a013c4b64069929229bc4a040678ae6004c28c944a809f20dc944401d928e04a44d14013803a004c29782d8802700742b481650036004c461853902e614d44b5894913320ea47ab820e802700742b785690ae6059400d806700ca01a4035818300261ca418888c10a6222e4a529005009e43b482f88cc809f014c0278c2b07460eb405588b0830700742b485730a72075c0b9853500360a4400d83a91e390076140817302ea059400d819b05d200744a481291359007600e8959106a212c14b895510822da413a8924803b0ea40c18717003a40144d1854b03b10ba64d2894b030626da0cdc21107fe066c46b428182ca006c3a2805105b2230c14088c7207e22647fd8501089e22da16cc1650036142c0bf88b5075204a446682d9209e2284a4388c885b3440c9f088ae85232504a35894683b352940ec420f80360144881890d20f20e6c4d6838b0b023fd41b88ea1134e083c10c8e8683b3060c4b6401d8daa213a00dc99700361d7400e40f383224fba00ec75b0421006e00e899700360c4a010c0f300420e244ac401b8a76006a010c38f01e5006e32a848d003600840ec852d08ba1fca0ecc533091a0c5c37386df03b214b403182e907460f0414888cd117222a446082d911690c7628f8964862f3d8c189c06500d614dc24d42f58dca0a42116c05300a20bd200ec06500d6265c24c831300ce007401085490a86084429494c1096e18cc1ce87250d8a08cc1168063064a3632189c06500d6128418b83130a9e0ffc466431786260194035849f062e25b446686e7138a014c02893d30a9a268c20782ed1d550c5e032806b07fe127a189c269062625c42a688be86271cac25c94c11c4a0c46029804f17650bd62ed85ca85db23cc4e2822312750ba62c4858b13750b6645b82670ca2314c3fb883b21c23d14486429180a2013c148420f841e452463442ab9bea09a2153c2d50fe10a5e094903f0ffe2522055c01b00420b64055429186b20ba2140c557201a155213ac05300a2194c98142619e8e1cd211bc4510d1e1a6c19d42338dbe1d6486c422d8dbe1d6487d4227836e50640dd4221889e181a10fd4410e6507de1f685ae83eb0e2c31393a307c61a3c7c392c483ab1b246858402837f113c89d41a38db60adc39885bb1fae17ec7904197a632204462a4193894a162c747416b8c524d62098c36b10cd045e414811707122c1a08bc82916d90426317864d0e3614847b5888f110e206c4118f411ee62294775874701a60aac34893f681e724741c588fe81df0a4c8bd870c817318c497440b78a32158a057c83b113a1fac27e40ab8de208cc2c840a581ae07d2051c11905e9026641d889d1ec1025e3b583e281271b2436f872500c60f041ac82cd20a6435c2f78335082a0d0c48f84f880af0f6c002404587ae0012021c0491f75006640481b0800b010c76a80450032375c0028e3d00863b5423e887b1bfd006609880051c7a00640ab91b0808b001471e80df08fa37fc09884bb1da610e423d84988087001471e815f00320a9a002c0431c4200142d28dac800b010c71080051daa00640f180571bfe43cc02281be80af015c6bf8085000a3b540218e21012606546eb80c900320ca409880e5012e12e40558114812f11140f1925524bd024e0028ed5088a00647918dad0126375c02b8d7f010a010c71092871bfe032404b91050149025e76c80571afe001476a80190262118402e8ecf0bd64f22049c0431c42001476a81e30262341c0c980ef11de1a7c92a84c709821c2c3114057808638840cb8191000a3b549438dff00ae05fc6eb80191cd20c541e08d9080af010c7108057032e3b6400c81310e7e4b7202bc04308e901160028ed50032341c0aa86f90e06167c2c684c30be5010e00c8043019203146bf921d1b59010e0028ed5008a056c02b8ed9000a3b5400c8131088a13e408c804280af01140d58d070032001476a8045010637fc0758d7f1e76015a041c15b267e215c0768deb1d1a130c3504057800a3b54022815b0262489c25c92a6808b375c04987970f1e1e743c580051daa006409884451e4636b404480af08da37140518d7e800b0424002804503c6015c04c81b080af042471080f3000a375c07380b700ae00647678431256a12e488e80971bfe020c04484bb1b5a02e4769410982120a5c05b80051bae015c022855f2526045a084c0b7000a01140f181bb0a1600146eb810902d6495c6ff416b808a0a0208bc2811bfd042600c81310972429c2a98dff08f612ec76940058032001408b8e20800b011400c8131000a3b64021c73f00b9001602281e303560014477804526c500160d58d7f01e6011400c81e311de04246ff80eb02d60d9400280430f6905ae0d58ec300321d3c7bf898d0531045e0ca8191086d042607692d281e701146c840578192015c6bf40b7808a078c4774057803202da022c01900ae))) (q (q (ReplayFast.packedGroup 6 0x1b24167806b1fe5047e08f8ba307da14ec50c43ed823e2e8c03183a30eb61ddc5d08c31255227045cd83ed16a21074570862b263629e220ecc310dc2177c36489110e1e13148c48f7906c21f921f6c11f17465254031411f87da2d4408f8405a99a286208fc3ed16a21014134811f1862194c3f9848d07de124c20f44058eee2e8461883ed16a22cb41d686d7255227045cd862b0d7e0b8c04b858727162e44570864d16950fb63bb848487d712245cf83eb08462e6a1bac3a910de3d04a43403b8c763e0c1cc826914320ea45cf86c5214214647e380970b5222647aa889d10261c5c412801700762b8437f8b9b263e4d5c53c403b8752257c4b1904b220645842fd860506ea152c5c840178752174401d8b9d0da6005c5cf85d31fc22e6c44c8f550dfe0fb200bc03b07d6005c7cb8ba0802f0ea41c58016807700ec5cd8405173e1ddc23a440580762e6c312841d080a2e8220ec03b173618942e8841d14f111f623e8398883b0f8c57086c520f214641cc8fc7083a025c5c893a1013100ee37085d107d61b1c5cf849b174218dc7cf90772552173453c821d00761f547aa91610dfe2b8224dc3eb173e12263138404890b29e45d086150c4e18ac5cd83eb173d11f620e8b9088eb2e84211c62b080b185453c43eb8d8e0fac5ce86e118950fae1d4900f113210145d08c3d07d5101644c8f55126a0fb6570916114f10fae9808ae087cb2e2450c4097812e0e1c1f2847507da2f841f5840517bd0fb62118bdd07ca0fb423e8afd17be2d8c031828107462f64315931b1521108e1f283ed08462f7a23ec39b012d11d623e847517c111f61f28bdf08fa2f74313840488fb025c23e8be10a6e2e5c5dd839b05022f642c483e517be0fb45b18afd1522099c8b086511e99120e1e0806288fb0f945ef809707da2d8c05f8bcb07362e1a1f2c3a1012f0f9404b8dbd17bd025e04b8be1080a18bc5cb4097812e11d629d8a28880b0fb42028b62812f11f45ee872b08ea2f843ad9073012d11d61f68b6307161cac23a447d87da108e5b181f515210f962b483e508462f841f68b6311ae2f7c1c5847587d610121f2c42317c20fb45b18bdd172e18a4548939f10de3d041f244238a320fb45b18569086e2f7c04b875b0845025e21b8bdf07da2d8c1c5872508ea018c14083a317b21afc3158a91265a314404b8b3715fa0b1486b86c9082a242a23ac3ed091110de3ac90e288471d545ee440b859e108c20590ee87db108c1f68a2888470e548178a2888174f1c51444058c2a2a421f6c2710e522cdc9e28ff302e63a64210839517c22bf47fb83a315222e5c8cb86d70d5e193c1f68bdf0c76101444e889b1046204c8308c2517b604a45dd943323a22f7420491f887db1b043178b4a87d72f7c3158bd907d6221c7a08a291eee2f7c1f68afd080a2d8c6138a90880b0e54548902f20322cda1f6c3eb110e3ddc7a086cf291e2d8a1f5cbdf20e643d45cb43e58c9e522a1f1c2c9071207121bcc271072e49ac73743758c8240ac44f877308e611bc2b0935b10fa031c922842d02960ae48594371856e00120eac14b21f9004e00981d486d7004c440436980261cea14fc013053d0cfe009833e869b004c45141278026049a00ac01300290d1600983788683004c43a433b8026442a19ac0130d790cce00985e28657004c83141b9802606e20c2c01303090ca60099406863b004c58c431780262b72189c0131719001e00980068623004c47040f5802603d215fc013057d01be009806e85eb004c4e742f18026169a04fc013013d0186009806085db004c61142e98026334a12fc01304bd01c6009807085b3004c4e642b1802626a2155c0131a950a9e0098d40852f004c69f4291802634ea140c0130fa509de0098d2084eb004c68f422d80263472108c0131925083e0098d0e841b004c686417d802605f20fcc0130b7d076600986f48337004c6844183802633f2094c01319f502ae0098cf88103004c496406b802609da034c01310a5019e009885e80cb004c354405380262212028c01319d500be009802e809f004c04040218c82433200ec13d0296385200dc625287d004e00d8971119e004a00dc0130ade15cc2b48311117e14bc00d804f131d006e2ce801380ca01ac2508f97003a004c0108051138a019c029801a80cf004c46640538da624744798ab911323d548b089590dca02aa010c0530026006c49d83ad003a24744e2900f1136418417692c680270074484801b003a004c01080530d8204a449b801b124e23541d78eac80a70194029806b1862019c034412980361b5c1d6880510820d2c163838f0d82226c44c87df20c21dbc89782f10646420422f824303f20832010c053121e24c4360838f075a4be44d98c31136223ac979906d1849004e372802100262514055c3b9054d004e0108013261e22d2010c051003a006c0948909004226c461b8073134215044d540218036007448482c90d820d9401080aa825300741b28021003622bc36082c9118e02ae369930880a30194029805100d64c0c61880678cb6127a00ec2f5003a019403584990cae084200ec01d0036251405586d70596237413391370716019a055c93b11aa1854317892680d3014c02890c280cf408c029805112b223cc49d82cb0dae406489b889d11363f14830801f21860bb200fc64f0562) (ReplayFast.packedGroup 6 0x84e6098c0b1842088455e4163812e1c84314844f17f22a7431f85d30e090206068863b0d9a05ac0d583b727c2022c1d0872310160a8420682b304321adc31e808102c605c400b942d10e23fec1bc417181a218ec366816b032a4ccc28c93e101160e64109817082c718ec06883210d9902f6391863b01a205ac08580510d9a06540d58163074200bc0cd8f89017a4b5a12dc25b06d604a212dc65b28fd084e3208097089e40ec0578b6128562a3a0b8c3990c82025c45d8bce82d7005c06883a102d60c2410c878d011618ec366852721e214649f08171042609a404b8b3b16ce113c1d983ea8427022c0b880d1074218ec36685270a324f8413485890c8218a404b844f015e206c409897d28a650b4131910c82e3022c31480d1074205ac18482190f1a0edc9f0809716de2fcc227858922762a720b5c3a10116034431d839d0d9a149c1db872304b6086410981ff02d6005c21b8695010211941598269014e18a428c8a351f1205c45e181b10c86108a232c0270046029c0cd44378116190431d80d10d9a149c1ce93e107421c8c34a84a3010212bc25880a703360acc134942d10e23fec7c080968847078c4244379812e21345ea416b81a20e8487880d10c761b3429393e1076e155499a825b043207fc1ce87230d2a128c1348017011618a406883b70c761b3428c93e1012e3cfc41d900510264d0c38b816a84b7034431d86cd0a4e022c3308a7501a20e847c682d30c761aec36685270116198414c829b22c634a41b5416380ee034431d86cd0a4e022c3309184829b23ec6cb40d1874210dc1d0863b1866108c04586610a4e461c0688423033239bc1d1808b0a4e108405383a1232e3fdc16a86af0d4e0de428c80a9014205343208dd308ca0e64314825b015a123c0b1425ba2b607fc12d91892735119616a9197005e1aec357866108ca32cc20c917888cb02b4247832b0a96197c7ed83ef03ba13720b1cb47113a206c0b193a708c9108e0688271011619841d0863b0e463fe415091692202095c070804e86eb14042278016829b03441ba90ef029a11d404586610846456c03f927088eb022c330842301a20e8431d8a75265d108e0688527293244521cbc2b715390dd60688b890cc6022c33083a10c761c8c82f8c33033229d47fc414d86ea053400b43758d960c862938268829b022c06886cb0a320e840a6844f0c521c8c190945308c602841fb8ff903723e7a190c81d10f205ae9cf8a9c829b03440458869162605ac5a482c706962d245d8862921de2abc0a686af273e123c4398c151fd2418436d832082d703444348b89148103461d0843701a20dd40b58be10a5e28d20b5c0d106ea022c33083970a4a2ec45c18b1302d62aba202c24724090f9621e857f0361034600b837501a20e8421b8b6e81a30dd404583a121c61d8421b8269153a191415b826701a10dd604583a10c760dd48718761186614641f280970752101400b826907d718a4320903b07d5101604586410c0a17e4227874d0752227444c88131eaa412c9cf8a5087d71c5c7ba887d1386401440e814b086a13a40f3850128a6041c41543e586ea025c1d0863b186614640458017089e18a40578813273e29b2045c3a11236022c13443a781020992045cf9701150e7e74b8b6f002e2c245f98a9d17f218b48b0826721090d561aa8215001d099637886a0813f05cc138809e81170e8421b8a310e460e9c28c839f002e2ff413287170b52401444d88991f0241847aa84a3215e1a5c04585fb0e721b8c2ff83e516d6412c5828f37059a1bfc5fa8b3d0ba242f454c43e597fa533499a8a99091e2cf45828c2517e909961d183a91d322daa045cbfd13122614045854b177d022e7c084ab0952113c280871f0c9a0264419881b1046022c7b980d31149022e045826704ca4ca21cfc55d073e025a1d3c55d072d0e7e2928397874218ec2d643758d8a3f1a119c43d021d00ee1d483af14d9005e1198ba314f20ebc08f948707222e841198ba314f2047c15b8661113a204c00b8b9b263e23b44998b9d0ba24d6c23e40179136418400b8b510d9e2b8453c8391174208cc5d183e5165a30945ce86e1091d005e1198ba314f20ebc08f82b707222e843208661002e0dd41338665263e00ec5cd85dd173a068c8078b2d11323d2c7aa904b15c10e4653c811f072223dc5704391943208cc5d183eb266a2d42119c11f080a46341c88ba104660d243ac88d316a2047c53c9315284e2b821c8ca19023e1cac53c8ba103ea4f145a8411f973e0e4432a811f14321d6c9ea411f823e2e745968a7907220e7c5c88397074e10162a68a18872f1b6c1d58223117a1dd442e8b510fd242041cb439f8722153c50c439795c2525484a4391823e2e7453c864b17461b4c1d7839717420fac7ef8b51113641841c88ae1184a10145964391823e29e45d18397073e2e841f58b51173e0b3c1c8876321de414c1ab85ef053d0e7e5ce864b0da60ebc5d08fdf11321dbc1f58b5104d20e7c211847515c112161c9829088eb0fac5a882cf0d9e2e6ca3393e5012d108e5d0838f0d821ccc1ca8422873f192c36983af17423f7c44d906107d62d4428c8529202605fc5cd8ff70d9e0b545708c2516590e5e5cf8a791746047c5ce86d311ae0e5c1cf8ae0872f235c1c388db072e2d42211c29120e5047e08f8b9e87db)) (q (ReplayFast.packedGroup 6 0x53e15682451d4503d613580f51c4e3b8c72781490aba4a147838263003209e499f8ddb03624b0419b83dd1d863684786824d240903d67278149250a3c1c2af8f0b0aba006469681d324fe35d428589810aa615544778339090224e4880867d01e9052600c8e4f04f2053c7818149297a09547138efb02aa09946db81d10286376c0b18d6c83a307a44e587b7055a1e3c7519121066211b4a5f41559c9e00640a494bd1c4e095477d814f1e0609e4783814b03d21edc3c781551b6e022445692831d863a8c12e833123ba460a0aac48703b644f443b4149829e3c0c00c814903b637b20a4c14f1e06052478381e51c9e006413c833703a229a473241499c9e3b8c0a4814f1e06006413c8155250e389c0f487b70f1e09946db912108da52fc14992950056466c590901f11163bec2b78a7084cb10ec0ed925d005649da0a7d285029d091619892fc829f00647278f07029609140a7933f14d235b493f81db1df6389c6db89cb055a3a8c1988c3e848b3c1c2168e4f0096006413c8ddb03a252f46478e2683a3376c0e88f06847f052c95e41d19c9e00d477183dd1d86052c8338ee3047e09147518e8903fa3edc73240199c9e09e425c84c909ae3c1c781814b009610b41328ddb006a006477181d112261394415834f24790746783842d0096393c0a5855d11de3b8c6ed80351e0e3684786824d21f900662648f0709ae3c0c2168e4f097209e400c81d11c4e066493c8f0a83a307441328ddb09923c1c26b8f03085a12e493741d18032054c1328ddb09923c1c26b8f03085a012c72782790abe036c78582d903323c3471380e703a20014125945083a3054c06d82d91e1a376c14384051d1100661328ddb09923c1c26b8f03085a12e400c81d31c4e039c95a40199b0a34b42f0801902a609946ed803509923c1c26b8f03085a393c0a5827903a2402c2d28efb066236dc751808525060f543c98ec3008607e4786426589b2134469680ed060a099213cc0c9018a36149608db684cb053c07684d11a5a09ac09782651bd509ae0ee8e6483cb07949594263886210d421681e51dfe3c3478185c308f61a2c6d093f9092d033e1e88004811b02340678cb084b734b413e828f045711e48e741139c9e3b8c0a480350ef21e643b6871902aa381c0728c771c0e393c77181490696044a01bc13f008e091401b8189033a389c6c281070443030c109cdb703f7072c79141bd839206f477d8e27063e22ac3e889b883cb10b42188f0307d23bfa033c25700cd06fe22285832145060693e87ad0301066e37184f8830312ec909417181b6013a0b4c25d087e03840204167888a45620b1c32d066245946f5401180222fca0a2c4ad09ba15042f0412b86a207941f040e9871e27fa008c01116de03a4a668a3481d3005c0958b0916820b1c0138bff0a3e18b4227838f069652ac447888d10361f7c6cf846280232c2409580111746113c2cd85990b2e05ac28f816726fe223a008c16304ce29fc0c0902d02c609ac13686050bf62c2416486c30b2e26544c8816b0a3e0e340b3888f111a345c3ef85a105e60bbc1fc8145002203a407385028023004492841639612165c00b8163110e05c20b1c163002e18b42278991132a12ac2548b09059204ac36185890e3e3ddc804816b0a3e0e34643873706e622340b487df18f60bcc1268145020a1e5c3c187670f0216d418c82af0455058e58482c90d86162438f818102c61a720c0cb090b2e221c5d1817182d6059e28f838d1231058e58482c91eee059c0138bb7071a058c1b641678da204ac2c4871f089e18b480485b302ce05ae0138bfe82cf18b438f8589089e402431e8b09205a0b2409585d10d86165c28f838d1232140c4b7888f111a059c0b48d170fbe168417982ef132a2fe41fc8145020a17243cb821d03f61d9a0b1c3650cf1041e0838778825704ac584802717fe253454e412b96121b0c00b862d004e2ffc28f838f0e6e223c68b9339040e005c28f838f0e6e221c7bb888f103604ac5fe414d872a4cc2095c635153a45845b78271072a0a84050938c82530f1c43040d1942a279c52640bd89220c4a057c34100fa0c5a045c5d10bbe531c5b440818a3a1cb2028c4092271009e00b83a10116034431d839d0d9a149c1db8027015e02040b581ab00a2042c0d0872321a602f48bc846d025209cc13c841b1b020d645ab812b072e053205ec027011618ec06886cd076e0e84057808102d6065499993e11d2e18a404b8b6f037e2a72057c21921a5020604586410e3a18a4013863b07420344366816b0356014428c93e10e46025c227903b015e204c33382b31016119413193eb074e2f3a013c0d102d6042c1d0863b0d9a06ac013819b0a4e022c3308a74804f034431d86cd02d6149c04586610742009c1318a751015009e05e80d10102086431d83a10d9a05ac0d58051032a4ccc1db852727c2022c33080270dc61b840b140bd82d6034404082fb04321b243918171095e1b8c20140818c760e8406886cd02d606ac0288527073a022c33087230102009e013849681031abc3568695236d01461379366804f034431d86cd02d60654999810b03560edc29393e1073a022c1d0872300a2096c05e80270102098c0c0821302e2058a109d3d10831058e0b18268830308642d781810531058e00b8b6f0c521c8410981631681) (q (ReplayFast.packedGroup 6 0x5420cdc0170a3e025c2978493033604a400b851f012e14b43b1883c83370bd42f88c4283230f1c8f54129802e147c04b848d0a5a1d8c24a849300d206442f890c505ea14bc13a81288323124c24a80690ec606062b7845682d313d415f41638ade146400b851f012e123405f8493084a12542e8852d0ec6115c5bc8069062614bc0aa91db146a289c5118a2f089a103c8e38de71c263cbc0728435256905560ac8329256205520abc06d13821d8c203929b1c6a182a0aad4210a2d054615f940e829f0ecc16586d71889052636a84a52122221c39a85f50bf240ea0a2c6df1ea504fe31586bf23bd04762e793270b91018606f811d00c104d66e38f2708563cba097c64f007e4b7c843411b8d7e30e208ac4b307e9044e047852d00b9041e02580491d5504163538e5c81d71c9c0a240af8d9202ba04fc395013d033e3538202818b0eac0d140c38ae631ba058c365169d02362a78a0280cf0324058405f836248840dd405b9e223c5c704804d1bb901660fc82ed08ad00de10086a70d5e097c3874031825e04d425880f70b2900ae37181190e2100a60d982ff036d006601b814f042600c478380191c0e00ac25d8f03097200dc02d80590052376c09d80c71d8615d423d8ee510d6318c33085b122ba47d4786403780ce3c0c046805f1b6e00dc2ae80191c0e00a46ed80e50186393c97f879d1d8e1e2c9558d84818700dc2ae808d00ce3c0c21c928a811b017c6db80311e0e006470380291bb611b4046847b1e0612ec208408d806e00c478380291bb6006470384e124ad017e02f8f0300cf00c478380191c0e12ec015405f806e121c2ae80d50872126201bc02b00623c1c00c8e070052376c072813b008e12e425d8f03020a1e7401b924902a100de00c8e070052376c072813b020a1e8440380311e0e017c27640318062019c72781490aba006470380292526376a018c0191c0e00a46ed813b088a00dc713803103c606c46e2846d011a36dc062912119964adc3c984b90f361fb41a592551dc500c601b8e27019e006470380291bb6039409d8e4f034a36140df84b9022a1ea43ca80eb00623bec0e48db701864484236923281d7047472740cf806e00a40da8067823a00c40e68efa8063111406f815f009e006470380291bb604ec018801500d233541898973000a3a8c7448e01037a36da018c0191c0e00a46ed8ee3222200c412b80ce806f041c0c7810700ce00dc78580eb2465041e01b84b90032381c0148ddb01ca04ec08a87a512a6393c0338445020e361406492ab0b4a36da083c1991b8a3c2c075c53d20e5019e01b84b90032381c0148ddb01ca04ec39f88d70332496c9648d8508da36dc7b28114806f00dc06f8570806f111427c9255006e3c340dc88ee806f3b8c72781490052376c00c8e07008e093401b81131dfe10bc08d40379dc600a46ed80191c0e011c219824d022500ae0148ddb0032495c7034029805205a400c8e0701d600dc01580671dfd00ae01580290032381c0838f0724fa046e2218f02820f160c7d74067805200dc00c8e0701d600ac0338029033a36140d08f0b08c2037c01581570032381c023814124fa10c4781843908f6013c11083fc806f00ac014803700cf06fc7834037806e36dc0fd8028806f00a401b80c3020d00de04480191c0e05043d487a501d600a406f8157008e00dc76181f91e1a49cc7448257009e10fc21c8eff1e0600e41f38181191a1da42d8811b1d4500de00c8e0702821e5401480df02ae4bdc75184cf1e1a10d41258295020d00ae01481890032381c71380eb006e00ac77f84b90052019c0ce8d85010e3c2c78380191c0e132c3d2895304424a3a033c1a1005100de27880290312389c0158eff0072006470380471a5a0684785819d1b0a11842c9815504423b8c01b92a3027e3a243c4877d00ce0924002402b8052058c2c18d2d0052058c220815703360674260840100564d4436486b70c46097c14c4163805215d40b18d851e0e12e4014826902d200a400c8e07028203ac04384cb0f4a1ea44a98795032206847918f0b1b6e4424a1e41918052055c0e581cd1b6e3bec061822525060aa47518ec301ba094421f91ae82d306247134163833a00a20aac43108563c1c2628f0282a3110c77f40298032381c727813d02a23c1c0aa8e27005215740a48ce503d212e425d87bb1e0620b42218c471dfd00a6727815102aa389c0148f0b0356361478380191c0e34b40b184b909763c0c435847b08721b8420f802b07e20c14771845707ba318c761416380324084703402980523c1a0aac1511e0e393c0aa819500523c2a0aac1951c9e05242ae81511e0e0064703813d1e1616946db81e90f721eec4a9882d0322361496684611dfe4aa42758f0282a315bc0ad8d2d088a13e40cd84c102a215ec182415182b60544222819b02aa089c364807111dd05560ad844509f21cfc78580db00ba152ca26415182b6059c72780191c0e065471384b91b921e940d58953249e36120a7ce4f0293033406480c51d86361412d8db6820f06746c240f58572041a021c79b0209006600c81c70aea054200cce4f04f200640a4855d250a3c1c13180f5297a09547138efb0086076c96088768087054c0a583371b6e0f54761825d02d203840fc80411dfe3c3401c814f248a1e4c021847f1d46091c19891b91d11) (ReplayFast.packedGroup 6 0x644007830706ae059a0c8c00f060e0d5c9538359001e0c1c62c835712161d6c37282cd0d921c4c00385ef053e0aac0f691e50321003e1ac839b001d076616b938683ab009c52641d38716314400c839b13f506860d081890a2d06561ac90f1266606540c48eb483a3153c5df410588e611bc08292ce8277193c536413396f604cc09d83d307ba3af20e4c143028e39520dec50d054d06ae16582230c963f620d4c521023d068e2848290833f18bc290892a83371b9439386c906a6167c8d441878e3a3d04854869c83071d7451a40218daa00820c0c57d0009058e2b6816282f31b64417416f873600620b1c567067d056e3ae8bfc82af1bc42c7415588a2103c81c8504827f18641279253053904ee1a4838707b22dea099cb7b1c820f3c1ea8eb282530e3c4f94091a60e024207bc04f06c610a417080f6820b4d6c4a887d6820719a433a840c81ff04ec07b40e3859e1b24394837f0a0e1d4c20140ab8eb62062035c06b013b0d840868c5e80e31b2486b867f12d101ae035835f059e0854185406b80e20b3c364872901fe1b8c03580ab122a076420184af020643c407183c90eb615245bc809d0dd1040e394817b02061ba4155849108b9040e37194730e1a0c7422e86aa81ff083416786c90e52040c027848b01fd040e16786c90e52124407fc0f30306100c36f93350ab103ce2a880ff00c501c616786c90e5211140388fa31f1a058400a8259009e083424886f90e161c2420193df19e60e0c289841501fd01c603886e50dbe4e72038c15b0d9203cc342807081e70b3c7fb827101e503f612e8a7281ef011c01a810281cb092c11e8eb081c70b3c0358df68177189c22886430bda4d6ca2c847308de15842b1824b018e10bc0ea409b8ec6003422b4091a75a285a032d1fb0435018628f801680b705cc0db40418afa1d9201cc51f1871008e0ac92b0803b45dc5da8c11176d00362ba8763092a124c0348569003a008c2f880410d0619ac33b848d080e00340d981b501220e5401c853b1ce900e624680bf0072120c2ad4039809a1d8c29683c929a100363b18495092601a401187010cd619dc37b8313091a101c05f809b0afe00e402d818701fa003435c405b82fe156c74e837b11ce0baa01cc495092601a42b4801d004617c402085df091a02fc8bd804d00b5008e24a849300d215a4189848d003a013405f802304ba01943398041084a055c01c806100b714ec0eb805b02e64d0a030c5690ce6123405f8493084a013403083c126564d0c02d40618ad2123405f8493084a4f44026817f072a06ec143806107fe1234523804d017e28cc5138097027e288a030ce871e123c147028efd0b823c0201cc01d0ad2481c011c495092601a42b4801d017e008c2d2803903b6476a01cc04d0ec64f7c01c84070aba08ec6f480bb1cda38ec7388df3049603944948e6127a20184318822b108502ee02687631e6a1d8c026855d065e039c91780bb1c2e3b5c79480cd2552339425d8f30817710d405d8dfd1d9a1e8c95484bb1da102ee12580cd00c23caa011c76327be007424a849300d215a401c80bb004500e60268035007211a46f192a9186102ee24a849300d215a400e804d017e1574a5e91db02a6095429d8cd50266241407b8385268637746dc8e571c523c5c0a389ca804715a43b1804d1e7215a402680230496091c1208e7f1cf23a4a011c04d0ad2038c11d8763017e157433080231b56018405d886b0b62175c21a84331e49038e0238d92817715a46d5823b0aba384449790671e69018633092a927a238442cb8c090bb1008e11d8e6d1b1e38ec6ce8435018e419a00ec763017e056424a8493091a0b641898b790ad2055400e855b0caa054200ec1590ec6018424a84930626043c07880e300460ca4106825900da4f4495882d900d215a466a822f08d202fc43593df1ada08e4246804d0aba14ec05d81e107860e0c0d48d631e72007472f88311b9d01860cf81590ec65014106401d9bf200740308435047d01866c48e0f0f0e38b200ec42f003a4af2026c763009a177c030818080cb30c41178763080e02fc24a8493091a01a420f8bed07de15e2030c04d045e094c61880bf087212542468069194d0136030851907fe02fc0268bd317ee1b6400b8763091a2f04226840f0c9201942dc846f0ba220844118457020a209c7eb889d09be16f447e84bf043a0e8c18f912d167d0196026851907fe14ec51940618a320ffc0268bf7017e2f4c00b876300ca025c893871f089e1254249848d00d20c4c5e08b3f160e103c324816f0b7211bc03084df0ba220845ff814513922fc2032c51907fe013405f8bd317ee14b42468bff1782191c2078061802e113428c83ff017e2f4c24a849308de01a44118b3f113a3cf2026c0170a3e025c2978519002e147c04b819b0ade124c24a8763080e01340308b790562144428986e9036a0a0c0d9404d817e04a40cd91db002e147c04b852d0a3212340b18493092a0c4c2b784250ec6101c032804d0bce19dc33582b10d720cec4fe80170c5e1c6c0068517036a112c1c3827526860e7c8088a2e801b05e40bf946500190136a1081550a2e05fc1e293431e323c4c705804d1bbd019624984950a32005c28f80970cfa19cc032832902ae4f4490381790a2a003408a836a8337124c246876303364314339845709ee))))) (q (q (q (ReplayFast.packedGroup 6 0x15c15088290d921b7c3ad85470e1a15340458b7080af151c2a78b5a80a315341c58829054207dc536851f054e014436f875b118a02bc5ba82c100ae51c2028ca6d29863d4440f86bf00a2153c5af86df0eb62312028c44f0ca2218c028846e854f1b243ad90d70a9e24442a68b2916ba2da47ae8b7285430e2c0fb82a1054e0a042a68b851abe2dca153c4df28850a862a384df16fa0a0490c8b7e83ef14ec3ae802510520f042b790d6818b005c4148627071629b49cf8871102e1dbc1508097018a3dac2968268818b3cb479b86ff03ee2da42e88453018a2c92150d2ed29720fdc2d78f2c84ab14747fd876f24063bc203ac07d00ea13cc1a241638716193c0b1887f110e1a243994193a3b23daa0c6cc3d11320e3489290471eb1058e13383b50c9e4122077c06301dd05567fd876f01010416302810481df125c012c53b00c6009451840e1947e147c50f407783160632012c53b023a00943ae8533231a03848be40258eba0014012852d0eba415c299807707360adc12a8a6d13ba278c4ef89d10c4e1b640c940778eba441c00c8533231a415c29b872504ee1b2436f859f01de058c296875d144e023c5d940258eba415c29985370a763d3c296811d004a41f40b28155054201dc070823184622222150c75d0a6614b429d853720ae41f40b281550eba14cc8c682b722fa00120aac9dd13c6277c0aa89d8853f0e5484a800300c90a761dd935c852b0e547fb93330525047629d8a310eba14ec36f829d0cb2439c29982950a6e14b408e839500320e3c4fa89ef13e227dc49e8f44853b1d7429b853b053a276c15b948300090a7629d8a490eba14dc29d8a250a5a28fc2998a3913ca0a541ca8a1f26223d143598a06852b14ec115411d8cb21b7c29b852d0e4a1b241c98585262e490c08e843d1cf20b4a149c6a704021c347f590291b1a0ac40f88569036904ee14986d502761d1a149c0f111321dbc00b86bf1ebe3dac0268268851b0d4c297800e837b1c4c003870c82fb0e4c0354171869644bc1ef82070566053204ac2c72725017e007824880a74bd414c9405281e111c0b8404184062aac35f862b23c1004e2b581fb000f15cc38486fd0de60104029801318de0e6c003828d122a06ec0da82d1015205f404a8312802701041cd857300a61c9c37981bd0a0e1a4c02f80a9014e0c4c4c18012851f19c435840bd891602f2146c72705fe10f418284ad000d069617e941a80a7014c2bb8e3080a70a3430886190c4206940e08052834b01042a380270e4e1bcc2838303034e1a140d2428d80821bcc1468511054d0a36297828c834b069414c428d8e4e1aac06dc24900d3153c24b404181b601a2013c0270081017e013805e822f009c08b4283804e1d7a13ec027171502c601380b084f3009c3a14055804e015213bc0270e9d09ae0138ad884cb009c9524263804e4b7202ec02700b9097e01392ac803b009c00e408f804e023a12ec02715dd096e013944e84af009ca0e4255804e4d7a128c02720e509360138b2a8493009c3b24247804e3062122c027155909060138a58847f009c552423d804e307211dc027136908e60138b808457009c5194229804e2a6a112c02714c908860138ab68437009c5454215804e2b12109c027171d08160138c0c8407009c56141fb804e14a20f4c02714f907960138b3e83c3009c5f84191804e2fea0abc02717ed04560138bd28227009c58340f1804e2db2075c0271781030e013898a80d301a406181750e4e1bf4384870701e21a5429785450226069c07582731efa04bc19281568227145c22c845b04ee04ba075c0690e0e030c07887270d2a045431a875b058a15141c383490a3206bc28480eb081a081c483865307ee044a0abc2292125044e01380170226055c54d81c517fd044e0138a6d16de2db401d811282af43d4317888f111a206c3ef92e718f62bca097cfeb2052126208ac0270a5e151c3b24113802e18bc01f812f0d822b4a078c027096612d41b587270186151c29785110d561d92068c0cb1a85030e013872701861a54162806901b60e1c1a480f10eb628340688115004e044c5004115910e3ddc07dd2c513b503c651a8a0d038a276a075c28d27e1030e06d84ad018628d40138a0d13e628cc61b8a26805f0b7401740db872a01a6061802700d215cc3b24095882e03aa034c763012a01a47f580db0a8a126206dc0270cf619bc08a80db0826045a06dc7630e1203c43ad8e31000e1bf437980690e4e0dbc33d866f022a103404a868502ae1e7c1e28ebd1c8e380c06680db0a0e1a5206dc3c50f3e13ec10282df01b603ec6e2921d1c4611b46a68db282af19ec3378115082503c603480950ec63fac29e849881b70b7c07880fb036101a604a86850e4e1bcc37e87090e0e0d6c03480db0922055c48a80eb095a0c9c1178dd5138239ec14c4157812a01a406f80db06ba1d8c3ad8709000e055c01387630e4e1a4c02f4157896a143ca2d4115812a1d8c3ad87270dfa1c2422a845908b6126406f8feb04ee1a540ab850d000d025634286f30dfa1c1c03f843f138206448b186fd0de610fc3b1875b0e1210e407587272052122c2ac81750cf619bc206811503c21a4c2f9809506d5078625a836a83231c9c5228e7b04de144435540718dde437499f83c71f55003e1ac800f07364372007c35900e2) (ReplayFast.packedGroup 6 0x310a006c56f0019038e317801d0d32527a070c01d003103160ea801d03aa28fc0708fff149d02b600e94ac813b189c6628c40811f0f04012405d80ba14c400e809d011e3ffc511408f813a13ec047409d80ba14ac04b405d80ba02661318099110e3d04a4689da81270e5400c405d81264f9c02e8099110e3d044208a028133007422f8a2d2172280498089f2812709a400e8093113202645068073012e0d4c02e814f1405024e04e8263012609a204ed3071dd614f45114099941a27cc1d48c3c81271d140488093141e058c4ef4093803a05549364083a0563f8c1c8407187260062037c89311423d62028c83f1126020201cc32324ae025201ac17f090a0e4c0714031804a09a200ec083012601c40288035071e0e1c00e816502e600c4138810900de026441a803915d902661c78051010600d49e5801c80df097428f8521161d007600e806f0063020c01880e880df00740418051071e27dc01a801d1d360e8c041809300e20e3c4f7803981b2414458b401d810600c403880930492014401a801d070e40bc74c8ff7006e073472588ee806f1a9c3718b55220200dc8b4820100de07ec113401d870e00d48178083006201c4049824900a20e3c74c8ff707460b14357801d0c7202b4432803916aa0b0c7bc820080730e1c67b91d2803b00e400e80c4810700d41c380710062024c1248099013a1ca481786e506b243c486990d720a6020c22481d909f208b40bd83688133026401a4093812605f401a4099859e00c48774093806201c40288035071e0e1c0948173205e465c31a8e99013e3fdc1d186a7058a024c2cb85e7138239dc1fb822f01fa042c5738ae504ba29445638adf15d616a47fe80990fb6088c44d8fc520c2007a085c051071e042c587900315ed042e028838f0c5e14848288acb15ea2aa47e692e681fb0e3c038803100a2025c58d8af114b62be400e8ad1288a18bc12a86db04461f8c42291350ac5024e89980a100722c6c5788af9163e007431788f91fda3dca01cc093161e2c545738acd0072295a049c0930a462b2c52a8b110a42046a049d05105ca2ba4563862b05c501ae160906480630e1c01a803100c60ef40358128806300c4038805103f5022e13883810332063c14f8132806300d49e2812900a200d404580310a3a102a018c035012605dc0bd816501161b2414e8387013a00c403880fd069a29d408540fd806a425436786df0b0a128c14e805121fe490c07e8a071676463435f810f0ea22eca087cb431f4a2e5207ec05101fa043c5ca8fa50d7e2f3a087cc03180a2a7c0cb8c0081fb014407e8a3b147e277c0cb8a3c81fb13fc802889128ce28b2049d3330069022e1348071806a022c08e804d0ad21d742b78495001a026c15581f100e1022e1c38035021e022c07e8035021e0b3c049856900e20d6487740fd806a043c1678271070e01ac049857d011603f49d2926506b20e1c340819482174ccc47a8c490ff503f61c3835f01fa042a087c093006a0e1c0948173205e07bc2b48387036e06d421090ef01524d4408786af00f6056414a87630586042e90b83d926d504261d183ad239627aa062cb0d012e2c7c85a8ad081270144049408b859e43bc8788189266501460458051006a0e3c58493c513e5022e9c5803480a300d40bf933300a21d1401a805982fe198a028c035070e0a440bf8519071e407c2a2854100a2210444c876f212e2c045798a5315f63a0c5814051a6662b2201ac051071600d402c808b16de09a404b80b5a0a2005a045c08b006a01441c58b6f09c6025a045c539011501c68d68e7280b3014404883cb079a00d40288829016a0164038825103f63ae202cc0b500a220a41c380c5021207ac085803701fa0162085c82900a201c2084c82900a202d406283cb079e01c472240c587464d0c096805e816b0f2c1e7803500a220a40f7856900e2390c049c061012d01c61ac9342806b01444148387006a0e8c39380710a56024c1ab852f10b5024e297879e80e301c412483a301224d0c1a9812080e302441469342806b00d4028882907162dbc980807104d22d9c7968017027604247568b6125222d62038d30116ce14ac09d8b60806b01444148387006a01c40138249000e14ac62c82110a5e4b6c1ab813680e31c9c038835f06b2136c29785fc806b0144414809300e20d6499b882900a20e2c049807106b21c9c1c783871c1a03140ba8f1b028200d408582f9060a1ae43708f1f16d210d410b872705f21ae478f83011d163aa464285b7034100d678d814106b21c9c6f0803518ee1e6405a82f706061ae43708f1f16d23e1421a8ea90b6e04e40d0cf15018210e418940b59bc20d641b086c9070e3e3474586af05a21f243868ea9240202d4a49833282eb0d641af86c90e161be43118403060637841688e8b0f923efc75440c5905201440388387095a03140df8e5b002a3642062c6ad10521b243868361070e0cec72d81f91b2101c6364838718b208440388ee707b20f5c72d8005006e24547d181a1037e4b8a038c0710e4e073447780c50a0e1ad41e140c582ea06dc143831080e30f14166835321a6435c8298071276235da049c051049214bc045c38b141901a61e0854901dd0146034805103ee20a43ad841d012501a602880c50716284a028c1f700d2014400b40578a3a025a028c0510716)) (q (ReplayFast.packedGroup 6 0x62041c02527e9020631a809e80ff1abc067406f872a068a00fc3af003d01161448334807300e459e806f05aa42fc5184039808a00e45fe4053803a444a01cca3100de4cd458283ad0322007436b80530d820b1c03f808111361f7c8308038810352447ef407f803a1c6c2529031030e226c44385f680df2dac0228bfd0322047c31787fc808b28c40e88a3100de01140c8801d00320e6c1ca8b0516d601fc29a8bd080ff064461b853b17f901be03f80450eba15f40408bfd0322014c8018191003a05cc0f794cd1d320e5499a8b31074606d4576806f02021b043f08094810301143ae805309f6031203fc04516d6056c02981910c9a0ea4041404580fe28c42a68a3100a606441348bfd01022daca668b3d008a055444c9019153102060298073032101fe5e882690322014c00e8fad023d019600e8fac80a701945e88191003a025c0298a310a8e2ff442088990ede117c5f78a990a8a2efc0328053062a33447418bf480cb025c029852b03220074032824900320e545fe819116d641740518b0480a7014c04b8a310322151c59e8bfd06a653345828b6b00ef0ea40c64053812e2cf40298bfd00cb151c51840538e8a014c124852f1461014e5e88191003a0064029833d00c9014e0c8801d00320e545e8874503222dac61b8053160901965b58c3720b5014e1e3819a808b00740c84031803a024a016c0811971009e36f87570cba018c0128077005a009c36f87570cba018c541802d00c6009c0188a39040a007400c8aa3004a301c2a38c0500a2413c1cd8395161645845bb4031805a009c01282b7047e2a8446f88e30c4e00740188547153e147412a87bf103e21144388053110d00c601389dd005b018c36f8757006200b401283710cba45aa016c0650dbe1d5c32e8063005a103c5df402d80c61b7c3ab865d004e00c40168f150062009c36f87570cba018c82b8025005a011403b402da0ae49a42138425005a01fc8b482308103462411a406580621b7c3ab865d00c6415c012806500ef45ac0024065856e2fd2022c65d0c120a941548eab1b7e478c09f4041803a1cd2018c0270062463482b8041152e01142e885d3028a2a52022c5b91d8221b2020c6df0eae197454040318dbe1d5c32e806320ae009455a8abf151200c41018aab0082147455d8179061a1b1c84740318a8e2792013c54d004e283429f854d00c60094018822b04d228fc28e89e525de074a018c0310a7e153411581f513bd00c636f87570cba15340138031008a08ac51182770506189c28e81550e6a11ac40f884510e2221c4538053a05a02ea022c54d045600de00e816e8067098c6d240278a9a1b7c3ab8025072a42ac8838027182e037403b40278dbe1d5c30c839506fa433c031829d0a7e009401b802709e61b7c3ab83950c32182443090cf053a25cc14d40278dbe1d5c30c83950cba42ac8678063053a009438687111c923632011c01d0455002e00e822b0016008c1c38d911cb607b46c38033000e3c6c0ae80050382072c0e38e2b066e36ec6b38e0d01a6050415a888901a210a466a400b80460e1c6c88e5b000e3c6c0ae800501ae009c052819d03163784715814725f61e5c3c781cb038e36ec706800b018e491418a82b51112094c07b4027870e36442ba8e5a8047011477340138102025a005ce0d1cd23782003c583037e037c8f787090232111406f815f009e096400a8052800709f453683af0425000601381330002002c1ed8d1b1b0600640198013000601943848ef502961bcc38380070dfa3be41f2824b086a034404380851c4646646d940138092011c74f83671c05002e0008133001606040db80230375002e0138ebd000a0004099800b0e123b142af8e370026036c0008ebd000a19ec337860f0826045a009c08b04ed002e14f826a800304cc00080050e0e0004764813300160604076400b8002009c75e8005026602f43848ec50296002c6bd80c90066007400980e9047903b60d2829881d308ec95e85d5053208641234013800a1c24762855f002638da05ec001004e3af400281330e123b14003800b1af6032403180bd0ec6154425c90c70abe07ec71b400b8002001409987070e123b2421a8ec48003009c09983db0032000470180fd027a011c1ed8019019a002c07f81088017360c74282430015000601383db0032360c68d80cd0d920b8409980ff01d23a1407e80011bb203b417c87091dea052c0058c8500963a7c77984d32305000606682e10286000400540e98266009c1ed801901fe1b2417b80e901fa04261ed83011bb2050c6c180cd001503fe12587071df103f638387091df210d477a40e99a36012c0248ef31d3e134c19881fd240217141b7400b80660b84068877b21d2002c3e08dd904160c0474240279c72396c09987071cb2092c3848e55000e35bc06580331ca232dc0018299004e37bc023814101a2021c0428e1d1b36186c0748065233103a672882e1060203fc6e64027853204cc00186fd000e1c2438386f3196e184c07483590606136c1b7854d095e0694174802681d304cc0018e391cb2092c6b780331ca201941b38e33009203a46e681b10392073c06880851b3503a60a98cb7046500362b4800d01d203f427b81b9013503f600680e901fa17bc15f40fd81d205a404d40e98ec60134777800507ba39cc0f881f30556) (ReplayFast.packedGroup 6 0x54c028845f0d9e28b2028c6410456189c447888710263d047f7939f13b9010e006803f845600740a78023019e01c2013ca0d004b009401f8027045600740a9818300c2058c0a489dc804b009404b403f80a228d40138051004a010c115803f00ba017a028c02713b608ac0fa80c6804f01540218025004e020c1d1822b003a00641cd86eb00a201dc4e889f5011e0034134806513dd023e0fa822a80ef009402a80430dd608ac00e80190736009c04183a300a21b0403b89dd011e52b4443902d1e8a275a047c22b003a00340ac826880ef08ac628931b0a3a189c0474051845627dc4ef931b0c56189c51d80a50239009e115801d00320e6c02a8025004e0e8c03b80550456007429982690a92288c11b8051209e03ea03bc533045627dc4ef888318a1015651a822b003a00641cd89f300ee08aa01fc26904560ea4039818d13ed0096115803f00aa459c4438f7722c200944f48c3700d301744ee4025807e08ac02a9167110e3ddc8b0888d0fbe255c4498803111e204c40d862705921b0400e88a7004a416482586010c0a14b4134812b13ae189c290942d0326118c23382bb01e900961159167110e3ddc8b0888d0fbe223c409862705921b0400e83a3004a150c1348a2326b61f5c1e885d118f6081c4eb8521013a0fdc6cf85ab13c1015601f806900aa0e8c03140558a5a09a4115805518a2276a034c069011f00341344069807e08ac1b28091187a22640348c371dd6288c29e805502c62772034c22b1442067c4f4403f808608ac00e8069011e028407389ff13de18bc01f89d081cf08ac084854313a227e451186bf01c627ba050c353001d023e0068069845607d44ed4043845600740ad815f00d20e9416580ef02ba1ccc10f9055111a221c3ef808f09f614b413489d1003a3ddc822826d284620041d2812b012a039c0b680430f65023e07783650142023c13440a184560074034815b02ba087c0af80a113a103d621980f4814301a4115815b02be0e94a11880102ba0b2c82a801d0e66221c7bb90450bf618140b4855d111a1f7c447881b043e3db404a81e30142514c4eb40a18202059405081fb036505a6115801d0e6622343ef888f103627dc1a58f6d012a0f7c06680e7227e119c50e415d86ca0f0411580ef004a09a4290801681df0574034c15f045627ac0348a09186e0174502406986ca03bc0348a0481df057c4f5822b01de459c4438f7722c2274a077c36502d20f0407741698a6e12e41b28543018e43920afca0302b608ac00e909b146a057c1d2822b003a0d940b7816907360f040fd8ef682d308ac00e816882df08ac00e826302d31d740b7415f82b60574115801d07360064a1188710d9214fc36f80c7231a06f42e885ed0a86288a0aec22b02b6007484d8a3482b708ac0ad8a350d1e1a2400e83650f3e4c1401f89da82b708ac36086bf003a280c51689f302123cdc51783b113b5056611589dd13ae3eb44ef4153845601740c14039843a036a011c66100450036006803882a30a3c01c414f82fa00e2035c06b007104960928038801f003c01c404d809a00e2079c0f30071040e0818038815702ac01c409b813600e20a6c1510071051e56a8038828b053401c40af815e00e2040c0810071050e20e803882831fcc01c40bf817e00e209fc6e9007104f60e18038827719b401c4045808a00e209ccee1007104de7578038825b387c01c4129862e00e205cc0b90071049e9808038823f0afc01c411d85e200e208dd421007101b6036803882230aac01c410f986200e2085d49700710426140803881ff161c01c40fd841a00e207bc579007103b6459803881d3231401c40df938200e2031c0630071037623b803881b708bc01c40d7880e00e2068c5e70071033e33082488193177c01c40c78eb600e2062c763007102f633f8038817719ac01c40b78cae00e2052c6550071028e3298038813f18d401c408d8be200e2045c5ef0071021e2488038810b122c01c403587f6118a019d335010a00cc1ca8519030a097a019d4cd006a007401990171d3202041d1808b111a221c44987df1e82200c0438a5b14ce1b040b8408ba172294a043c8411dd6297a042c035003a00cc3b18092806b3a641de82150772089436b83a304e200cc0b981271fe63fdc10d8241058a1abc35d81e9069600d41108275009a02fc122849d047d00d612b821b0aba3bac2f2889d113e0444411877323a21024618825b09ba137c2a0825f0ac100ce74c9335072a00e4019864100460ee41d18035049200640708225044247cc44e889f03d2204c3b9942d07b6021405b8184810b09942b14035807200cc1dc83a3041e08a400e803514c6036452e4035a5f247cc360889914aa29443b789028067008c1dc83a300720854533801d02e64cd452d86c1238a409c1ca888d03c603843ef82490afa50e404a402f85b600ba011c033072a008c115875101c100ce1de8395004700cc01193c713b5008e01a93c5004500d601a8025053a392a01ac29d004a125c01c808d0a9e152485b831b231a47ec84f9043273500ce01c82b700661d7401c8645010a4f14043803504c6008c6d24087853a02149e2803913e63bb45014085a78a08aa019c11d004e0ef401c8645010a0adc00280870a7e008c019822a810f009c1dd82a3007246341008ff6810b009c1de83770046))) (q (q (ReplayFast.packedGroup 6 0xc04c807704d211b400b804900a209440e68f1c80a301dc1d183a9217608e2024c51b039607040e381cd1b8638bc70c8f1d01120ea41d78d9523da02ca01fc027003607b40f581108007009c00d800300921504a66803f04f201da00acb79002a3932001c07700a201240018257205622647aa805481431504a344055822603c48b0822880a3028402a90d700a1015600d80a103ba150400a8f79014a1b9482980d10222043402a40a580a2028600d8077009215040a1812104f10276051802280f700a403b406b80360e6c04e806a808700a405a402d803602f2009c0a10a7a005c00d80a10dc601ec03b826900ae025c00e8013005a1f7c346869b00860044037806d0d8e034410387d90e25010e1b0810d0246010a050c269002e0124050408f803609a4047807725da0fdc06f805d124201a2047c815205a023a03ec361021a0e6c184407b80fa01ec14b8026814301dc04b806500b9009601085410049026e013801b059a0d644a780bf013a0e6c0358e630656026a01ecafb151e00f45b0409983de07ea043d02b21be0b9a038c24d010e01c2048c1e728a100260048a4280070024001405f8012017a008c0090021023e0048378810f0024058408580124cda041c009268502060048b4080ff00244ca40798012154203bc00902d501c6004821280df0024584406980122fca031c00916dd01860048bc280bb00245ea405b80122a7202ad0dd059a0c3c8a3834280a300241e1404d80ba370a024c545004d00fe04f80a3021e036c06e813d087201dc08f402f80de0502015c0b7010e0214088814c803f088c165864f04ce403c7e7889d11363f14830801e801f1b241ac90530056003a016d0f51f923cfa004c01b00121534013402980c2009a00ac0290036035c38186f902c2001c385844502ce005427c80050aba03f4026835b06be094c12c8f391e5639cc1b7861d007e37442198dcb27710026004806280531be400d8161088213e409293c88013009c004854f012251a2004c01b004e075c05080c70a9e002436486df0122023c057881900f203346e28028801301c400d8091011e154c0ef81dd018e020c052802f005a01240288701019a0944862800880a3006c048808300a251a40554051812204ba024d469025e115a017c01b013e008e064810f0872042a010c01b072a01240108091018a01a42b4814f004e05cc8778055036900860288049072a006c01380811d3243bc35d802300fe03cc0ee8021185200bc066805a805f1aec35786a704e210841ca8729014e00bc4cf83ef01be0504065815103fe4bd203fc1cd1d31008e0138e99039a006c0138081009243bc3579335017201fc06d86bb0d4e09c4394802301e60084100870d185240a40ff88d902760512011c271072a01ac44a8129004307ec056401b804e026400d81130186033c07580e1022a0364134802301e2040416483890c861b5469b8e6b038a0ea444e889911424c1441188131eaa200c010904b02560aec08240238036033c01180ea81b3044c075853b02d6008c06c40e181c203c4011c02302d65334114801703ca245ca1940e181a615340b540cf8a72153c00d816b04d215142a58097022a4ff444c8ffb019d036607880d387c608a2067c84d002d026600d80d301d602642a280968133006c99a80f101a603ac2a780990a7209a204cc4fb073605ac1d486410e4215743a687170132033c44c9005002e09440fd80fb0c52113c6ac813081a7006c06980f503ca05ac9a4889d1026005ca19822881a711b406980970a5e45e2069c01b266a03c427d845101a605ac1d48eeb113a0d64166933501e24ec40f085890c4a50a411440d387361c941df84531ef60d648699165235203e41f9824f038e182c099401b8206006c04b406181de00ea00dc01b00660adc322801d00c102b60b9839508424cd49a881b480c301846d2401b815a034c00d8a9c81a7006c05681f516dd02b606c801680370074011854f01c2042400d853b15ee2d748e282c9110e3ddc9628a848037042407080230206007400d80ad110e3ddc0488b0f16fa0b249628aa6815b459c29d8b0e80370424070801b015a14ec985401b911e005c40988231036114432181090c4e50cc480851f25da119c2e883f701a6024423884090b8e2acc00d9175156104262a7917281c30e6c2a780e10eba45e2081c52f0a8a45e2080c16b01eb024407a40fb84a20dd207ac0270a9e45e202ac6af00aa0a4a077c3af0065039e2a08026819b15a40fd40cb81961c4203bc72700ed032e08187128143029406386df2289027630f827304de0e9a04dc3590d9225a4007c359059a003c3bf812d129d0266067801880d307cc2c180688127055404b40918a76009a047c547004d020e1df802680ef1bec20640139072223400940718a9e009a034c1f10222026a02ec55f1b81016699a802680ab10849a84051a78a009a024c271269a009a023c0cb019a35ca01fc049008e37ea013c027007e009601280588087009451a403f804a28d4115803f001a0262012c025141a08ac00e803f018e024a01fc03f0086008c51a403f8456007402883af007e1b0440686d500d100fe02883af007e2742028c03f0456007439e8caa808708ac01f802513da459c44788130c4e4e7c0128a6c807f009c115801d07260064021803f0306) (ReplayFast.packedGroup 5 0x18c03b801d04d2015c85c88871eee001a001c01b000a017404f809b0005001e8b0805a800b009c0038077000a1b04001833d0a8a018c030801701c6016a003c07704d2025c0328016800b12e4001800100be01ba001c0270036000c03b82690102017400281a9003601dc00386bf024e01a2003c08100ee007402c8063043e016a002c01b0dba01fc03b801d0e3609a4004806f058e001404a912f040e01b40088069012e18ac22f8209111e223440d87c50a8a129c00b81a900c2113401a80910e91001600d806f00ee007413487df111a06a485c4003803601dc00e826901ce025c02b808100060024008806f0e6639f40364003803601dc01380810dc60fb4031812700b64cb403440018006005c00d800f000a001c009809f022e000400a801b001e027200ad0f5110e3d041d180870c5e0184031869900b5001e0188000800b000400e801b0032003c00380270a821c9c00082690026005428481ad002e18bc01080d1011a0324045917b23923794a0080bb18c604fca3492f10e920984060827f000a3e8409a83371112052c60f82bc8043001c00780270a8251a400d800f08ae004c0008007002a005c87a888f103618bc3938509003206bc0d3809f004e1504134812f0e9209849c181470dca052c9e8870d0d4e008400280dd026e011c4358f911b8e03941a38107057a076c4444021803609ec07b40158036004c04f8019001e001c0138541000209a478e80150c06005c225861708b218bc87a80230272223c21393d110363ccc795804b0042046c79c946905160a1479a8d8b1d221d240a580668043006c00080170c5e004c013800f04d2023404582971ce60084a008c6301aa119c0028fb500990086013800f0142001a00ac01b000e009c2a08727096612d4288801506d604fa009c01b000206a4134400f804e1514003c00704d200040218096800f025c00380790002007400c839b0036000400e801902321b8c0748010800f001c000801d0032046404b808f002d001e00d80130055000e01b8001804e0004003854b0229000600d800700f6000400180790dc6003c05c8077022603ac0f281e11dd619341a582c70bca1b0c44d92570fbe02541c4802101e1003ea6680f100ee002e0698112800f005c001826900ee01ec3a580968003006c003803f008a01d4013800f0dc61b2400581290e1a022c00d839b023e02a404280008017006c013803f008a003c03a811909e2006408f808500150116003800300f2006c06b839b005601f41b08c59008a23ba01fc01b004e053c1d18071001e0482003c027003600fc364800303da07ac02480790dc604a4003870e8093)) (q (ReplayFast.packedGroup 3 0x3d0400580292061002e004800304d2010c004800504a2005c00e90f5110e3d04001948d153d002608a8017000a000c134809700521d2a002c017004e002c00480050c5e09a42908041110e3d042a28003010643dc7758bb88017000402f8009000a18bc1348521022e43d44438f41000600f401d90f6801305fc9878027000a18bc1348521000600cc3a0805321ee406459a4005822a00149c580050002017c00186d500e243dc44e889b1f8a418400d807101e207941658229038a06ac003c7710072055a002c0050006002c07840058006009ca66801b005e03fc05182788007001402e80e7000601bc002805d004a) (q (ReplayFast.packedGroup 2 0x3c005811301a6000a007c0f10017009c00285410016000c1348073012d002e0018269003a002c021800f16b619340088899005240aa008c09304d1003e00d800b04d2000c0218ad7000a03b45b48017000609a4014910e8017009c2a080048013000c0218268800b00240028251002e000c00e90f5110e) (ReplayFast.packedGroup 1 0xd800d000a009401380050a82025c004800b000a000401680032756046427984f100d60d5402740038036000c03880f103ca08a400f80068017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31097 : (runProg 6 (evenMask 217) (s31097,get4 s31097 0) p31097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h64 h78 h86 h87 h96 h102 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31097 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R Z4952 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5790,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2729 53),Z7238,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1108 86),(R (R (R Z5258 u42 42) u87 87) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u111 (R u104 Z2011 104) 111),Z6178,(R u111 (R u104 Z2011 104) 111),(R u111 (R u104 Z2011 104) 111)⟩,⟨Z2903,(R Z7511 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z440,Z4270,Z440,Z440⟩,⟨Z1328,(R (R Z5376 u42 42) u106 106),Z1328,Z1328⟩,⟨(R Z2319 u47 47),Z6478,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3093 124),Z7750,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z637,(R (R Z4568 u42 42) u106 106),Z637,Z637⟩,⟨Z1497,Z5564,Z1497,Z1497⟩,⟨(R u104 Z2497 104),Z6829,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R (R Z5001 u15 15) u102 102),Z928,Z928⟩,⟨Z1814,Z5856,Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z7342 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3886,Z228,Z228⟩,⟨(R u86 Z1127 86),(R Z5278 u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6258,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u121 Z2931 121),Z7593,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z525,Z4312,Z525,Z525⟩,⟨Z1363,Z5411,Z1363,Z1363⟩,⟨Z2362,Z6544,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7799,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4604,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R (R Z5670 u42 42) u102 102) u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2585,(R Z6958 u64 64),Z2585,Z2585⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z5035 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2808 53),Z7435,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4088 u15 15),Z334,Z334⟩,⟨(R u86 Z1224 86),(R Z5305 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u111 Z2216 111),Z6342,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2953 57),Z7648,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4380,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1390,(R (R Z5472 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u111 Z2440 111),(R Z6626 u64 64),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3208⟩,⟨⟨(R u111 Z735 111),Z4690,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5715 u42 42) u106 106),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2649,(R Z7030 u64 64),Z2649,Z2649⟩,Z3483⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3795,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5212 u42 42) u87 87) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,(R Z6098 u64 64),Z1942,Z1942⟩,⟨Z2859,Z7464,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4218 u87 87),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1288,(R (R (R Z5353 u42 42) u102 102) u106 106),Z1288,Z1288⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7693,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4474 u42 42) u102 102) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1436 124),(R (R Z5542 u42 42) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6712 u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,(R u124 Z3302 124)⟩,⟨⟨Z752,(R (R Z4931 u15 15) u87 87),Z752,Z752⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5767 u42 42) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2699,(R Z7144 u64 64),Z2699,Z2699⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R Z4965 u15 15),Z879,Z879⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7261,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1115 86),(R Z5264 u87 87),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 Z2061 104),Z6198,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2914 57),(R Z7530 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4276 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1335,(R (R Z5381 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u111 Z2323 111),Z6494,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u124 Z3097 124),Z7764,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4575 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1501 32),Z5571,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6864,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R (R Z5013 u15 15) u42 42) u106 106),Z941,Z941⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z7366,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4056 u15 15) u87 87),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1137,(R Z5287 u87 87),Z1137,Z1137⟩,⟨(R u57 Z2100 57),(R Z6290 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),(R Z7604 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z532,Z4326,Z532,Z532⟩,⟨Z1370,Z5424,Z1370,Z1370⟩,⟨(R (R Z2395 u102 102) u106 106),Z6564,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7813,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4630,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1557 32),(R Z5675 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2608,Z6972,Z2608,Z2608⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z5047 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6030,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),Z7446,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4108 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z5317 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2222 111),Z6354,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7658,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4392,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,Z5487,Z1394,Z1394⟩,⟨(R u111 Z2444 111),Z6646,(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R Z3233 u64 64)⟩,⟨⟨Z739,Z4708,Z739,Z739⟩,⟨(R (R Z1604 u87 87) u96 96),Z5736,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2661,Z7048,Z2661,Z2661⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R (R Z5223 u87 87) u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1949,Z6114,Z1949,Z1949⟩,⟨Z2890,Z7472,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z396 1),(R Z4226 u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,(R Z5357 u102 102),Z1302,Z1302⟩,⟨(R (R Z2266 u42 42) u60 60),Z6418,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 Z3037 121),Z7708,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z619,(R Z4510 u102 102),Z619,Z619⟩,⟨Z1453,(R (R Z5546 u42 42) u106 106),Z1453,Z1453⟩,⟨(R u111 (R u104 Z2482 104) 111),Z6781,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩,Z3319⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4936 u15 15) u87 87),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5772 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2705,(R Z7169 u64 64),Z2705,Z2705⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z890 u22 22),(R Z4972 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1787,Z5822,Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z7274,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3878,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1119 86),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2066 104),Z6218,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2920 57),(R Z7563 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4290,Z493,Z493⟩,⟨Z1339,Z5391,Z1339,Z1339⟩,⟨(R u111 Z2332 111),Z6518,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3101 124),Z7778,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4585 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u86 Z1531 86),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6910,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z3730,Z35,Z35⟩,⟨(R Z966 u87 87),(R (R (R Z5017 u15 15) u42 42) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1833 4),Z5974,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2780 117),(R Z7410 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4064 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1151,(R Z5292 u87 87),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R Z7632 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z541,Z4344,Z541,Z541⟩,⟨Z1375,(R Z5450 u102 102),Z1375,Z1375⟩,⟨(R u111 Z2432 111),Z6582,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3180 u64 64),Z7828,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4656,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,(R Z5686 u102 102),Z1564,Z1564⟩,⟨Z2613,(R Z6991 u64 64),Z2613,Z2613⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5196 u87 87) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6050,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z7453,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4192 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5326,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2228 111),Z6370,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z2999,Z7669,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z577 68),Z4402,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1406 32),(R (R (R Z5522 u42 42) u102 102) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2448 111),Z6682,(R u111 Z2448 111),(R u111 Z2448 111)⟩,(R u111 Z3247 111)⟩,⟨⟨Z743,(R (R Z4921 u15 15) u87 87),Z743,Z743⟩,⟨(R u32 Z1611 32),(R (R Z5757 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2666,Z7087,Z2666,Z2666⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5228 u87 87),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2000 u40 40),Z6134,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2894,Z7484,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z421 65),(R Z4236 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,(R Z5362 u102 102),Z1311,Z1311⟩,⟨(R u124 Z2276 124),(R Z6446 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3041 121),Z7733,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4556 u42 42) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1471,Z5551,Z1471,Z1471⟩,⟨(R u111 Z2487 111),Z6789,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3333⟩,⟨⟨(R u78 Z797 78),(R Z4941 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),(R (R Z5777 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2710 124),Z7197,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z908 86),(R (R (R (R Z4992 u15 15) u42 42) u102 102) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1802,Z5841,Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z7289 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3882,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1123 86),(R (R (R Z5273 u42 42) u87 87) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6234,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z2927 57),Z7579,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4296,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1346,Z5401,Z1346,Z1346⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨Z3105,Z7789,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z687 78),Z4592,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1536 78),(R (R (R Z5665 u42 42) u102 102) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2573,Z6936,Z2573,Z2573⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R Z5025 u15 15),Z970,Z970⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5990,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7425,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z329,(R Z4080 u15 15),Z329,Z329⟩,⟨(R u32 Z1200 32),(R Z5297 u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2189,Z6318,Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z7639,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4362,Z546,Z546⟩,⟨Z1384,(R (R Z5466 u42 42) u106 106),Z1384,Z1384⟩,⟨(R u111 Z2436 111),Z6602,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3200,(R Z7851 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z703 78),Z4674,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1591,(R (R Z5708 u42 42) u106 106),Z1591,Z1591⟩,⟨Z2634,Z7005,Z2634,Z2634⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z5206 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z6074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z7459,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4210 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),Z5333,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2234 111),Z6394,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3013 57),(R Z7684 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4416,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1424 124),(R (R Z5532 u42 42) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u111 Z2452 111),(R Z6697 u64 64),(R u111 Z2452 111),(R u111 Z2452 111)⟩,(R u124 Z3291 124)⟩,⟨⟨Z748,(R (R Z4926 u15 15) u87 87),Z748,Z748⟩,⟨(R u32 Z1618 32),(R (R Z5762 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2692 u60 60),Z7128,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3831,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1103 86),(R (R (R (R Z5248 u42 42) u87 87) u102 102) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 Z2007 104),Z6154,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2898,Z7492,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z428 65),Z4254,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z5372,Z1317,Z1317⟩,⟨(R Z2290 u106 106),Z6458,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3088 124),Z7739,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4563 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1485,Z5557,Z1485,Z1485⟩,⟨(R u104 Z2491 104),Z6819,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R Z4946 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,(R (R Z5782 u42 42) u106 106),Z1718,Z1718⟩,⟨(R u53 Z2724 53),Z7220,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4956 u15 15) u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),Z5791,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),Z7248,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3866,Z175,Z175⟩,⟨(R u86 Z1110 86),(R Z5259 u87 87),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u111 (R u104 Z2012 104) 111),Z6182,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u104 Z2904 104),Z7518,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4273 u42 42) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1329,(R (R Z5377 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2320,Z6486,Z2320,Z2320⟩,⟨(R u124 Z3094 124),(R Z7753 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z639,(R (R Z4569 u42 42) u106 106),Z639,Z639⟩,⟨Z1498,Z5565,Z1498,Z1498⟩,⟨(R u104 Z2498 104),Z6839,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R (R Z5002 u15 15) u42 42) u106 106),Z935,Z935⟩,⟨Z1815,Z5859,Z1815,Z1815⟩,⟨(R u117 Z2752 117),Z7353,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3954,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1128 86),(R Z5281 u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7596 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z526,Z4314,Z526,Z526⟩,⟨Z1364,Z5417,Z1364,Z1364⟩,⟨(R u78 Z2378 78),Z6550,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7802 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4616,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,(R (R (R Z5671 u42 42) u102 102) u106 106),Z1553,Z1553⟩,⟨Z2598,Z6967,Z2598,Z2598⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u4 Z982 4),(R Z5040 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6014,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),Z7440,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4092 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5308 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2219,(R Z6346 u64 64),Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z7651 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4382 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,Z5473,Z1391,Z1391⟩,⟨(R u111 Z2441 111),(R Z6628 u64 64),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3209⟩,⟨⟨Z736,Z4692,Z736,Z736⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5716 u42 42) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2658,(R Z7033 u64 64),Z2658,Z2658⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3799,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1023,(R Z5214 u87 87),Z1023,Z1023⟩,⟨(R Z1945 u40 40),(R Z6100 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7466,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z387,(R Z4219 u87 87),Z387,Z387⟩,⟨Z1296,(R Z5354 u102 102),Z1296,Z1296⟩,⟨(R (R Z2263 u42 42) u60 60),Z6410,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7696 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z595,(R (R (R Z4475 u42 42) u102 102) u106 106),Z595,Z595⟩,⟨(R Z1441 u96 96),(R (R Z5543 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),Z6716,(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,(R u124 Z3307 124)⟩,⟨⟨Z758,(R (R Z4932 u15 15) u87 87),Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5768 u42 42) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u124 Z2700 124),Z7148,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u22 22),(R (R Z4967 u15 15) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1770,Z5806,Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z7263,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3875,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1116 86),(R Z5266 u87 87),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u104 Z2062 104),Z6202,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2916 57),(R Z7538 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4278,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1336,Z5386,Z1336,Z1336⟩,⟨(R u111 Z2325 111),Z6498,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3098 124),(R Z7765 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4581 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1504 32),Z5575,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R (R Z5014 u15 15) u42 42) u106 106),Z942,Z942⟩,⟨(R u4 Z1822 4),Z5962,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z7369 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4057 u15 15),Z281,Z281⟩,⟨Z1143,(R Z5288 u87 87),Z1143,Z1143⟩,⟨(R u57 Z2102 57),Z6294,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),(R Z7617 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z535,(R (R Z4330 u42 42) u106 106),Z535,Z535⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨(R u111 Z2428 111),(R Z6566 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3158,(R Z7814 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z696 78),Z4632,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1558 32),(R Z5676 u102 102),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2609,Z6978,Z2609,Z2609⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z5050 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z7448,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4113 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5319,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R Z7659 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4396,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),Z5494,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2445 111),(R Z6650 u64 64),(R u111 Z2445 111),(R u111 Z2445 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u111 Z740 111),Z4718,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1607 32),(R (R Z5753 u42 42) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2662,(R Z7052 u64 64),Z2662,Z2662⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3808,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z5224 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1950 u40 40),Z6122,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2891 104),(R Z7473 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4228 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R Z5358 u102 102),Z1305,Z1305⟩,⟨(R Z2267 u60 60),Z6422,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3038 121),(R Z7717 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4524,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1455,(R (R Z5547 u42 42) u106 106),Z1455,Z1455⟩,⟨(R u111 Z2483 111),Z6782,(R u111 Z2483 111),(R u111 Z2483 111)⟩,Z3321⟩,⟨⟨(R u78 Z785 78),(R Z4937 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1692 65),(R (R Z5773 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2706 124),(R Z7172 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z895 86),(R Z4975 u15 15),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1788,Z5827,Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z7277 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1120 86),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z2073 104),Z6226,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2921 57),Z7574,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4291,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨(R u111 Z2334 111),Z6526,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 Z3102 124),Z7780,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4586 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),(R Z5654 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6913,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R (R Z5019 u15 15) u42 42) u106 106),Z967,Z967⟩,⟨(R u4 Z1834 4),Z5978,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2781 117),Z7414,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4066 u15 15),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1182,(R Z5293 u87 87),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z7633,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z543,Z4346,Z543,Z543⟩,⟨Z1377,(R (R Z5454 u42 42) u106 106),Z1377,Z1377⟩,⟨(R u111 Z2433 111),Z6594,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3181 u64 64),(R Z7829 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4660,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1566,(R Z5691 u102 102),Z1566,Z1566⟩,⟨Z2618,Z6992,Z2618,Z2618⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z6054,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2833 117),Z7454,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4194 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5330 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R u57 Z3010 57),(R Z7672 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4404,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u60 60),(R Z5523 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2449 111),(R Z6686 u64 64),(R u111 Z2449 111),(R u111 Z2449 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u111 Z744 111),(R (R Z4922 u15 15) u87 87),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1612 32),(R (R Z5759 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2667,(R Z7094 u64 64),Z2667,Z2667⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5231 u87 87),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6138,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u104 Z2895 104),(R Z7485 u64 64),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4248 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,(R (R Z5363 u42 42) u106 106),Z1313,Z1313⟩,⟨(R u124 Z2278 124),(R Z6448 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3085 124),Z7734,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4557 u42 42) u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1472,Z5552,Z1472,Z1472⟩,⟨(R u111 (R u104 Z2488 104) 111),(R Z6792 u64 64),(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,Z3337⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4942 u15 15) u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),(R (R Z5778 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2715,Z7198,Z2715,Z2715⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z914,(R (R Z4993 u15 15) u102 102),Z914,Z914⟩,⟨Z1803,Z5846,Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z7297,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1124 86),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6242,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u57 Z2928 57),Z7580,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4306,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1347,Z5402,Z1347,Z1347⟩,⟨Z2350,Z6536,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7790 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4596,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R (R Z5666 u42 42) u102 102) u106 106),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2576,Z6937,Z2576,Z2576⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z5030 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5994,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7430,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z330 u87 87),(R (R (R Z4081 u15 15) u42 42) u106 106),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u32 Z1202 32),(R Z5299 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R Z7642 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4364,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1387,(R (R Z5467 u42 42) u106 106),Z1387,Z1387⟩,⟨(R u111 Z2437 111),Z6610,(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3205⟩,⟨⟨(R u78 Z704 78),Z4676,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1592,(R (R Z5709 u42 42) u106 106),Z1592,Z1592⟩,⟨Z2635,(R Z7008 u64 64),Z2635,Z2635⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z5207 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z6082,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),(R Z7460 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z4214 u42 42) u87 87) u106 106),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R Z6398 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3014 57),(R Z7687 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4418,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1429 124),Z5534,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u111 Z2453 111),(R Z6698 u64 64),(R u111 Z2453 111),(R u111 Z2453 111)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u111 Z749 111),(R (R (R (R Z4927 u15 15) u42 42) u87 87) u106 106),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1620 32),(R (R Z5763 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2693,(R Z7136 u64 64),Z2693,Z2693⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1104 86),(R (R Z5249 u87 87) u102 102),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u111 (R u104 Z2008 104) 111),Z6162,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u104 Z2899 104),Z7496,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4256,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R (R Z5373 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2295,Z6462,Z2295,Z2295⟩,⟨(R u124 Z3089 124),(R Z7740 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4564 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1487,Z5558,Z1487,Z1487⟩,⟨Z2493,Z6820,Z2493,Z2493⟩,Z3352⟩,⟨⟨Z833,(R Z4948 u15 15),Z833,Z833⟩,⟨Z1724,(R (R Z5784 u42 42) u106 106),Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z7226 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z4957 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5792,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2735 53),Z7253,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1113 86),(R Z5261 u87 87),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u104 Z2013 104),Z6186,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2905 104),Z7522,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4274 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1330,(R (R Z5378 u42 42) u106 106),Z1330,Z1330⟩,⟨(R Z2321 u47 47),(R Z6490 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3095 124),Z7759,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z641,(R (R Z4573 u42 42) u106 106),Z641,Z641⟩,⟨Z1499,Z5566,Z1499,Z1499⟩,⟨Z2499,(R Z6847 u64 64),Z2499,Z2499⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5008 u15 15),Z938,Z938⟩,⟨Z1816,Z5868,Z1816,Z1816⟩,⟨(R u53 Z2754 53),Z7358,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4054 u15 15) u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1134,(R Z5283 u87 87),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6278,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z7597,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z529,Z4316,Z529,Z529⟩,⟨Z1368,(R (R Z5421 u42 42) u106 106),Z1368,Z1368⟩,⟨(R u78 Z2384 78),Z6554,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7808,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4624,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1554 32),(R Z5672 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2602,(R Z6970 u64 64),Z2602,Z2602⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z5041 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6022,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2810 53),(R Z7443 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4098 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z5312 u87 87),Z1235,Z1235⟩,⟨(R u111 Z2220 111),(R Z6348 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7655,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4384 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨(R u111 Z2442 111),Z6634,(R u111 Z2442 111),(R u111 Z2442 111)⟩,Z3211⟩,⟨⟨Z737,Z4704,Z737,Z737⟩,⟨(R Z1602 u96 96),Z5721,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2659,(R Z7036 u64 64),Z2659,Z2659⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3801,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R Z5220 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1946 u40 40),Z6102,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2881 u64 64),(R Z7467 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4220 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5355 u102 102),Z1299,Z1299⟩,⟨(R Z2264 u42 42),Z6412,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7701,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z599,(R (R (R Z4476 u42 42) u102 102) u106 106),Z599,Z599⟩,⟨Z1447,(R (R Z5544 u42 42) u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),Z6719,(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u32 Z777 32),(R (R Z4933 u15 15) u87 87),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1659,(R (R Z5769 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u124 Z2701 124),(R Z7151 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4969 u15 15) u42 42) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1773,Z5812,Z1773,Z1773⟩,⟨(R u117 Z2739 117),(R Z7264 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1117 86),(R Z5267 u87 87),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u104 Z2064 104),Z6206,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2917 57),(R Z7545 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4284,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨Z2326,Z6502,Z2326,Z2326⟩,⟨(R u124 Z3099 124),(R Z7768 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4582 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1507,Z5576,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R (R Z5015 u15 15) u42 42) u106 106),Z958,Z958⟩,⟨(R u4 Z1827 4),Z5966,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z7378,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4058 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1146,(R Z5290 u87 87),Z1146,Z1146⟩,⟨(R u121 Z2121 121),Z6298,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),(R Z7626 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z538,Z4338,Z538,Z538⟩,⟨Z1373,(R (R (R Z5444 u42 42) u102 102) u106 106),Z1373,Z1373⟩,⟨(R u111 Z2430 111),(R Z6568 u64 64),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3175,Z7823,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z697 78),Z4644,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1560 32),(R Z5678 u102 102),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2610,(R Z6981 u64 64),Z2610,Z2610⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z5052 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z7449,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4116 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),Z5320,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2225,Z6362,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7663,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4398,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1399 32),Z5498,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2446 111),(R Z6652 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u111 Z741 111),Z4730,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 Z1608 32),(R (R Z5754 u42 42) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2663,Z7073,Z2663,Z2663⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5225 u42 42) u87 87) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨Z2892,Z7479,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z415 65),(R Z4230 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1309,(R Z5359 u102 102),Z1309,Z1309⟩,⟨(R (R Z2268 u42 42) u60 60),Z6434,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 Z3039 121),Z7728,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4548,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1469,(R (R Z5549 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u111 Z2484 111),Z6783,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3323⟩,⟨⟨(R u78 Z786 78),(R Z4938 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1694 65),(R (R Z5774 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2707 124),Z7192,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z901 86),(R Z4977 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1789,Z5831,Z1789,Z1789⟩,⟨(R u117 Z2743 117),(R Z7286 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1121 86),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 Z2076 104),(R Z6230 u64 64),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2922 57),(R Z7577 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4292,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨(R u111 Z2336 111),(R Z6530 u64 64),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u124 Z3103 124),(R Z7781 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4587 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R (R Z5663 u42 42) u102 102) u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u87 87),(R (R (R Z5020 u15 15) u42 42) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1838 4),Z5982,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7423,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z322,(R Z4068 u15 15),Z322,Z322⟩,⟨(R u32 Z1187 32),(R Z5294 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2128 121),Z6314,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),Z7634,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z544,Z4350,Z544,Z544⟩,⟨Z1379,(R (R Z5464 u42 42) u106 106),Z1379,Z1379⟩,⟨(R u111 Z2434 111),(R Z6598 u64 64),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R Z3182 u64 64),(R Z7845 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4667,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1568,(R Z5692 u102 102),Z1568,Z1568⟩,⟨Z2620,Z6997,Z2620,Z2620⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),(R Z5200 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),Z6058,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2834 117),Z7456,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4196 u87 87),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1274 121),Z5331,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2232 111),Z6382,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3011 57),(R Z7681 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4408,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1422,(R Z5530 u102 102),Z1422,Z1422⟩,⟨(R u111 Z2450 111),(R Z6688 u64 64),(R u111 Z2450 111),(R u111 Z2450 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u111 Z746 111),(R (R Z4923 u15 15) u87 87),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1614 32),(R (R Z5760 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2679,(R Z7106 u64 64),Z2679,Z2679⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z5233 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2004 104),Z6142,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2896,(R Z7488 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z424 65),(R Z4250 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,Z5365,Z1315,Z1315⟩,⟨(R u124 Z2285 124),Z6450,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3086 124),Z7736,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4560 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1473,Z5553,Z1473,Z1473⟩,⟨(R u111 (R u104 Z2489 104) 111),(R Z6805 u64 64),(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3339⟩,⟨⟨(R Z809 u96 96),(R Z4943 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1706,(R (R Z5779 u42 42) u106 106),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z7201 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4994 u15 15) u102 102),Z917,Z917⟩,⟨Z1808,Z5848,Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z7298,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1125 86),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6246,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u57 Z2929 57),Z7586,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z522,Z4308,Z522,Z522⟩,⟨Z1349,Z5406,Z1349,Z1349⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7793 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4600,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 Z1544 86),(R (R (R Z5667 u42 42) u102 102) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2581,Z6942,Z2581,Z2581⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z5031 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5998,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R Z7433 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z332 u87 87),(R (R (R Z4082 u15 15) u42 42) u106 106),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R Z1205 u22 22),(R Z5302 u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2210 u47 47),Z6330,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),Z7643,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4366,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1388,(R (R Z5469 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u111 Z2438 111),Z6614,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3206⟩,⟨⟨Z733,Z4686,Z733,Z733⟩,⟨Z1595,(R (R Z5710 u42 42) u106 106),Z1595,Z1595⟩,⟨Z2639,(R Z7015 u64 64),Z2639,Z2639⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3792,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R (R Z5210 u87 87) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u102 102),Z6086,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2846 117),Z7461,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4216 u42 42) u87 87) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5339,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6400 u64 64),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7688,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1430 124),Z5535,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2454,(R Z6700 u64 64),Z2454,Z2454⟩,(R u124 Z3296 124)⟩,⟨⟨(R u111 Z750 111),(R (R Z4928 u15 15) u87 87),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 Z1623 32),(R (R Z5764 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2694 124),Z7141,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3837,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1105 86),(R (R Z5256 u87 87) u102 102),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u104 Z2009 104),(R Z6166 u64 64),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2901 104),(R Z7500 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R (R Z5374 u42 42) u106 106),Z1325,Z1325⟩,⟨(R Z2316 u47 47),Z6466,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3091 124),Z7744,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4565 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1495,Z5559,Z1495,Z1495⟩,⟨(R u104 Z2494 104),Z6825,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3353⟩,⟨⟨(R u65 Z840 65),(R Z4950 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u42 42),(R (R Z5785 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),Z7234,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R Z4962 u15 15),Z864,Z864⟩,⟨(R (R Z1764 u102 102) u106 106),Z5798,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2736 53),(R Z7256 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1114 86),(R Z5263 u87 87),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u111 Z2021 111),Z6194,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2907,Z7527,Z2907,Z2907⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4275 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,(R (R Z5380 u42 42) u106 106),Z1331,Z1331⟩,⟨(R u111 Z2322 111),(R Z6492 u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u124 Z3096 124),(R Z7762 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z651,(R (R Z4574 u42 42) u106 106),Z651,Z651⟩,⟨Z1500,Z5570,Z1500,Z1500⟩,⟨(R u104 Z2500 104),(R Z6855 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R (R (R Z5012 u15 15) u42 42) u106 106),Z940,Z940⟩,⟨Z1817,Z5954,Z1817,Z1817⟩,⟨(R u53 Z2755 53),(R Z7361 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4055 u15 15) u87 87),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1135,(R Z5285 u87 87),Z1135,Z1135⟩,⟨(R u57 Z2099 57),Z6286,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2934 121),Z7601,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z531,(R Z4324 u102 102),Z531,Z531⟩,⟨Z1369,Z5423,Z1369,Z1369⟩,⟨(R u78 Z2390 78),Z6562,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7811 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4628,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1555 32),(R Z5674 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2607,Z6971,Z2607,Z2607⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z5045 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6028 u64 64),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2817 53),Z7444,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4104 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z5315 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2221 111),Z6350,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7656,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4388,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨(R u111 Z2443 111),Z6638,(R u111 Z2443 111),(R u111 Z2443 111)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u111 Z738 111),Z4706,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5734,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2660,Z7038,Z2660,Z2660⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5221 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u40 40),Z6110,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7470,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4222 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R Z5356 u102 102),Z1300,Z1300⟩,⟨(R (R Z2265 u42 42) u60 60),Z6414,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u121 Z3036 121),(R Z7704 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z618,(R Z4480 u102 102),Z618,Z618⟩,⟨Z1450,(R (R Z5545 u42 42) u106 106),Z1450,Z1450⟩,⟨(R u111 Z2481 111),(R Z6730 u64 64),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3317⟩,⟨⟨(R u32 Z778 32),(R (R Z4935 u15 15) u87 87),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u1 Z1663 1),(R (R Z5770 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2703 124),(R Z7157 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z888,(R Z4971 u15 15),Z888,Z888⟩,⟨Z1782,Z5821,Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z7273,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3877,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1118 86),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z2065 104),Z6214,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2918 57),(R Z7560 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4288,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5390,Z1338,Z1338⟩,⟨Z2328,Z6506,Z2328,Z2328⟩,⟨(R u124 Z3100 124),(R Z7775 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4584 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1513 32),Z5586,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6902,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u87 87),(R (R (R Z5016 u15 15) u42 42) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z7394 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4060 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1147,(R Z5291 u87 87),Z1147,Z1147⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z7629 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z540,Z4342,Z540,Z540⟩,⟨Z1374,(R Z5445 u102 102),Z1374,Z1374⟩,⟨(R u111 Z2431 111),Z6570,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R Z3179 u64 64),(R Z7826 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4654,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1562 32),(R Z5679 u102 102),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2611,Z6988,Z2611,Z2611⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z5053 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),(R Z7452 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4190 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5322,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2226 111),Z6366,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2981 121),(R Z7666 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4400,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1405 32),Z5508,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2447 111),Z6674,(R u111 Z2447 111),(R u111 Z2447 111)⟩,(R Z3237 u47 47)⟩,⟨⟨Z742,Z4732,Z742,Z742⟩,⟨(R u32 Z1609 32),(R (R Z5755 u42 42) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2665,Z7077,Z2665,Z2665⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5226 u87 87),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6130,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u104 Z2893 104),(R Z7482 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4234 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,(R Z5361 u102 102),Z1310,Z1310⟩,⟨(R u124 Z2274 124),Z6442,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3040 121),(R Z7729 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4550,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1470,(R (R Z5550 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6784,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3331⟩,⟨⟨(R u78 Z788 78),(R (R Z4940 u15 15) u102 102),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1698 65),(R (R Z5775 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2709 124),Z7193,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z903 86),(R Z4978 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1793,Z5837,Z1793,Z1793⟩,⟨(R u117 Z2744 117),Z7288,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z5272 u42 42) u87 87) u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6232 u64 64),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u57 Z2926 57),Z7578,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z517,Z4294,Z517,Z517⟩,⟨Z1344,Z5399,Z1344,Z1344⟩,⟨Z2346,(R Z6532 u64 64),Z2346,Z2346⟩,⟨(R u124 Z3104 124),Z7787,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4588 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 Z1535 86),(R (R (R Z5664 u42 42) u102 102) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u87 87),(R Z5022 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1848 68),Z5986,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),Z7424,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4076 u15 15) u102 102),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u32 Z1191 32),(R Z5296 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2131 u106 106),Z6316,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),Z7638,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z545,Z4352,Z545,Z545⟩,⟨Z1381,(R (R Z5465 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u111 Z2435 111),(R Z6600 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3183,(R Z7848 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z702 78),Z4668,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1571,(R Z5707 u102 102),Z1571,Z1571⟩,⟨Z2623,(R Z7000 u64 64),Z2623,Z2623⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R Z5201 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z6070,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2835 117),Z7457,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4198 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),Z5332,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2233 111),Z6386,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3012 57),Z7683,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4414,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1423,(R Z5531 u102 102),Z1423,Z1423⟩,⟨(R u111 Z2451 111),Z6694,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3259⟩,⟨⟨(R u111 Z747 111),(R (R (R Z4925 u15 15) u87 87) u102 102),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1617 32),(R (R Z5761 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2691 u60 60),(R Z7117 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z5234 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 (R u104 Z2005 104) 111),Z6150,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u104 Z2897 104),Z7490,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4252 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,Z5366,Z1316,Z1316⟩,⟨(R u124 Z2287 124),Z6454,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3087 124),Z7737,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4561 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,Z5555,Z1476,Z1476⟩,⟨(R u111 Z2490 111),Z6818,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3341⟩,⟨⟨Z811,(R Z4944 u15 15),Z811,Z811⟩,⟨Z1712,(R (R Z5781 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u53 Z2722 53),Z7217,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,(R (R Z4998 u15 15) u102 102),Z922,Z922⟩,⟨Z1813,Z5852,Z1813,Z1813⟩,⟨(R u117 Z2750 117),Z7303,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,Z3885,Z225,Z225⟩,⟨(R u86 Z1126 86),(R Z5277 u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u104 Z2081 104),Z6254,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2930 121),Z7588,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z523,Z4310,Z523,Z523⟩,⟨Z1358,Z5407,Z1358,Z1358⟩,⟨Z2356,Z6542,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7796 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4602,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1545 78),(R (R (R Z5668 u42 42) u102 102) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,(R Z6945 u64 64),Z2582,Z2582⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z5032 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6002,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2807 53),Z7434,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z333 u87 87),(R (R (R Z4084 u15 15) u42 42) u106 106),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u86 Z1221 86),(R Z5303 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2214 u47 47),Z6334,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2951 57),Z7647,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4368,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1389,(R (R Z5471 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u111 Z2439 111),Z6622,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3207⟩,⟨⟨Z734,Z4688,Z734,Z734⟩,⟨Z1598,(R (R Z5713 u42 42) u106 106),Z1598,Z1598⟩,⟨Z2645,(R Z7021 u64 64),Z2645,Z2645⟩,Z3477⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3794,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z5211 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1929,Z6094,Z1929,Z1929⟩,⟨(R Z2857 u87 87),Z7463,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4217 u87 87),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1282,(R Z5352 u102 102),Z1282,Z1282⟩,⟨Z2242,Z6402,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7692,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4473 u42 42) u102 102) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1435 124),Z5536,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2467,(R Z6710 u64 64),Z2467,Z2467⟩,(R u124 Z3301 124)⟩,⟨⟨(R u111 Z751 111),(R (R Z4929 u15 15) u87 87),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5766 u42 42) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u124 Z2697 124),Z7143,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3854,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1107 86),(R (R Z5257 u87 87) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 Z2010 104),Z6174,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2902 104),Z7508,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z436,Z4260,Z436,Z436⟩,⟨Z1326,(R (R Z5375 u42 42) u106 106),Z1326,Z1326⟩,⟨(R Z2318 u47 47),Z6474,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3092 124),(R Z7747 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4567 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1496,Z5560,Z1496,Z1496⟩,⟨(R u104 Z2495 104),(R Z6828 u64 64),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3355⟩,⟨⟨(R u65 Z845 65),(R Z4951 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u42 42),(R (R Z5788 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),(R Z7237 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31097 ok31097)
