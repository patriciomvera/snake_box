import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s25503 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641702458) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 1144031961552699468) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 124808529248336) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 1646745) (lf 981902375437156438) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 1144046255204073556) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 140747018584078) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529118)) (node (node (lf 10182981044251920580612) (lf 9371873829932193398836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399003) (lf 1022405085873045518) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913288357932669026390) (lf 1153040263674527792) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3195173)) (node (node (lf 12684894357) (lf 8855464076158700388406) (lf 12684894357) (lf 12684894357)) (node (lf 46734412161093) (lf 1022424878559035428) (lf 46734412161093) (lf 46734412161093)) (lf 1958115) (lf 3514795))) (node (node (node (lf 1138823) (lf 123154228576332) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 1135039055815114828) (lf 3959775243) (lf 3959775243)) (node (lf 8781587041621250719886) (lf 7231799293808627335180) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980549861)) (node (node (lf 1187981) (lf 1026940570734198874) (lf 1187981) (lf 1187981)) (node (lf 101716973625493) (lf 8855446081551400173658) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 936831192174034966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952545)) (node (node (lf 7896026202252887867526) (lf 8486529193584326639668) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107771) (lf 1022413882368851988) (lf 8389107771) (lf 8389107771)) (node (lf 141302345375905) (lf 1153040264479834172) (lf 141302345375905) (lf 141302345375905)) (lf 3408183)) (node (node (lf 12819062935) (lf 1144016568389828666) (lf 12819062935) (lf 12819062935)) (node (lf 98531217821735768226848774) (lf 140752723427366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980484325) (lf 3457387))) (node (node (node (lf 1155205) (lf 981897977524863054) (lf 1155205) (lf 1155205)) (node (lf 16040583345) (lf 8486511193479468286030) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192721) (lf 1153024868095590412) (lf 62128917192721) (lf 62128917192721)) (lf 16577781975)) (node (node (lf 2214731789) (lf 1080989263820882020) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 9371981940512506298464) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 7010591498306157215776) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 10805780629) (lf 963870381587398710) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705591) (lf 1022420479572934678) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260004) (lf 936857581124190278) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227973)) (node (node (lf 15100813457) (lf 8265123232001670463546) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 1022424879901212728) (lf 5436416071) (lf 5436416071)) (lf 1958119) (lf 3391869))) (node (node (node (lf 598033) (lf 123154228576340) (lf 598033) (lf 598033)) (node (lf 16174686377) (lf 1008926169741606996) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 675618015739559950) (lf 6107603027) (lf 6107603027)) (lf 1024123)) (node (node (lf 1204243) (lf 837768491838160948) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1022405085738827788) (lf 1515577) (lf 1515577)) (node (lf 8389402709) (lf 1153025969352065062) (lf 8389402709) (lf 8389402709)) (lf 3162391)) (node (node (lf 1794203) (lf 1135007169977679926) (lf 1794203) (lf 1794203)) (node (lf 4094107697) (lf 1022413883174158368) (lf 4094107697) (lf 4094107697)) (lf 62129454227529) (lf 3424599)) (node (node (lf 12148088997) (lf 1035941170838618188) (lf 12148088997) (lf 12148088997)) (node (lf 1663051) (lf 1022431477373730878) (lf 1663051) (lf 1663051)) (lf 1153054011731607728) (lf 1026919680147488820)))) (node (node (node (node (lf 548871) (lf 1080966174076698682) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 1135026961187029068) (lf 3288670245) (lf 3288670245)) (node (lf 61029271347279) (lf 140754334384208) (lf 61029271347279) (lf 61029271347279)) (lf 1728691)) (node (node (lf 1006739467) (lf 1026938371845161046) (lf 1006739467) (lf 1006739467)) (node (lf 33538661720085) (lf 9298140915524447191126) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1153024868632461332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457101795695841518534718)) (node (node (lf 810731505810817156) (lf 1080962874132299828) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 1022418280012775438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338129) (lf 1153024871048380472) (lf 6510338129) (lf 6510338129)) (lf 3326245)) (node (node (lf 87971266199692) (lf 9371981917422762115126) (lf 87971266199692) (lf 87971266199692)) (node (lf 97926681115941660810297348) (lf 124805576458276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056395) (lf 3457381))) (node (node (node (lf 1204363) (lf 131950321729612) (lf 1204363) (lf 1204363)) (node (lf 15906250893) (lf 1144027563506171982) (lf 15906250893) (lf 15906250893)) (node (lf 1712209) (lf 675616916899020812) (lf 1712209) (lf 1712209)) (lf 8523800663)) (node (node (lf 1216014781417381894) (lf 1080983766396960858) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 6936804533563976614036) (lf 9298185953719744233562) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1153018271965249562) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 3825410071) (lf 9371981916323250487348) (lf 3825410071) (lf 3825410071)) (node (lf 12685107381) (lf 1022424877485293588) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 1153030369009254462) (lf 827491) (lf 827491)) (lf 3359035)) (node (node (lf 87971266216078) (lf 9371873833230728282170) (lf 87971266216078) (lf 87971266216078)) (node (lf 127008023060679) (lf 1022424879364341808) (lf 127008023060679) (lf 127008023060679)) (lf 7584211047) (lf 3441009))) (node (node (node (lf 1105927) (lf 1035941172919189582) (lf 1105927) (lf 1105927)) (node (lf 130854635831462) (lf 8486529207877977800782) (lf 130854635831462) (lf 130854635831462)) (node (lf 123709085573321) (lf 882782499758440460) (lf 123709085573321) (lf 123709085573321)) (lf 17249001657)) (node (node (lf 5436088337) (lf 1144039658738401380) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 9298194966416557129828) (lf 101717107957927) (lf 101717107957927)) (node (lf 137453652033738) (lf 1153024869437767712) (lf 137453652033738) (lf 137453652033738)) (lf 3260685)) (node (node (lf 14563942553) (lf 1035927976699068470) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 1022435872735952918) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 140750776680518) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 12013838499) (lf 9371927876426256826426) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 140752723574840) (lf 5973286981) (lf 5973286981)) (lf 1974385) (lf 3539325))) (node (node (node (lf 1187975) (lf 126452763508820) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1144034160575987796) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1153018271159943182) (lf 14430134419) (lf 14430134419)) (lf 2072827)) (node (node (lf 10134659219) (lf 9297996781644673400884) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1022418279878557708) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846489043020) (lf 140748629278758) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 3293463)) (node (node (lf 14698373275) (lf 9371909859828724056118) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969646010416) (lf 1022424878290599968) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 909421) (lf 3227993)) (node (node (lf 56628540153895) (lf 117653516222540) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198019) (lf 1022431477776384068) (lf 13893198019) (lf 13893198019)) (lf 974947) (lf 1144013269854748679)))) (node (node (node (node (lf 286739) (lf 113258757996620) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 1080987063388209228) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465358) (lf 17181728872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389566549)) (node (node (lf 10403029131) (lf 1135024762768031830) (lf 10403029131) (lf 10403029131)) (node (lf 93091568007182266614972436) (lf 9371954913417183887446) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415303) (lf 140747421237268) (lf 135804250415303) (lf 135804250415303)) (lf 1153061709118554302)) (node (node (lf 10256777027746147745798) (lf 8265105214304626065460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 1022431474152505358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332689952801) (lf 101162049847352) (lf 53332689952801) (lf 53332689952801)) (lf 3260711)) (node (node (lf 103364831641740) (lf 927843783054819386) (lf 103364831641740) (lf 103364831641740)) (node (lf 125357547602052) (lf 1022420480646676518) (lf 125357547602052) (lf 125357547602052)) (lf 8389533805) (lf 3457383))) (node (node (node (lf 1597587) (lf 138547525812300) (lf 1597587) (lf 1597587)) (node (lf 103365905514636) (lf 8855401038958056620110) (lf 103365905514636) (lf 103365905514636)) (node (lf 44535523155985) (lf 693631314737446924) (lf 44535523155985) (lf 44535523155985)) (lf 7986667575)) (node (node (lf 1171595) (lf 1144034161180262490) (lf 1171595) (lf 1171595)) (node (lf 9002857884217955877012) (lf 9371981937213971415130) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210304249880) (lf 1153035864151556122) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3514795)) (node (node (lf 5972893717) (lf 837769591349788726) (lf 5972893717) (lf 5972893717)) (node (lf 1548469) (lf 124804502716436) (lf 1548469) (lf 1548469)) (node (lf 1859779) (lf 140750239891518) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 104463940632718) (lf 1035930175722389562) (lf 104463940632718) (lf 104463940632718)) (node (lf 127008023109831) (lf 124806381682736) (lf 127008023109831) (lf 127008023109831)) (lf 7449927759) (lf 3391859))) (node (node (node (lf 581639) (lf 1135020364721520718) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 9371981930616901648462) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670280) (lf 936825694615896076) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443449529)) (node (node (lf 11879456911) (lf 1135039056553410672) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 9372081021903331885156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020317460381850) (lf 1153040262600785952) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244303)) (node (node (lf 1270046982567772170) (lf 8412643139197063512118) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17114325175) (lf 1022405086678351898) (lf 17114325175) (lf 17114325175)) (node (lf 135805189808295) (lf 140751984640088) (lf 135805189808295) (lf 135805189808295)) (lf 3375437)) (node (node (lf 55528894308389) (lf 8855464078357723643962) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 1022431477239513148) (lf 7047159881) (lf 7047159881)) (lf 13577312605488510795824) (lf 3441023))) (node (node (node (lf 1187973) (lf 138546787287045) (lf 1187973) (lf 1187973)) (node (lf 12148170915) (lf 1135030259721961556) (lf 12148170915) (lf 12148170915)) (node (lf 5704933397) (lf 1153025967741452302) (lf 5704933397) (lf 5704933397)) (lf 2072701)) (node (node (lf 10403111059) (lf 981883680853688372) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 1022431474018287628) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001999) (lf 7010609521500759752752) (lf 53332690001999) (lf 53332690001999)) (lf 3244315)) (node (node (lf 14698373275) (lf 8855419040162426601526) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 124805307940896) (lf 1597507) (lf 1597507)) (lf 909355) (lf 3490139)) (node (node (lf 10847144912192706764806) (lf 126450682986572) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698504331) (lf 140752723673156) (lf 14698504331) (lf 14698504331)) (lf 111830139851395718072385586) (lf 927841587856785462)))) (node (node (node (node (lf 1138821) (lf 117656804573260) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1135032458745249868) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 7674485122781442850828) (lf 114912858267791) (lf 114912858267791)) (lf 7852433461)) (node (node (lf 1206973497100812292) (lf 1008926169741606917) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101716973740181) (lf 9371981935014948159574) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1153025968278323222) (lf 135804116066455) (lf 135804116066455)) (lf 17249067233)) (node (node (lf 14429659287) (lf 9371927873127721943092) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 1022399588717477908) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332287299617) (lf 1153030368875036732) (lf 53332287299617) (lf 53332287299617)) (lf 3309873)) (node (node (lf 10805764239) (lf 1008908577555447866) (lf 10805764239) (lf 10805764239)) (node (lf 56630687948871) (lf 1022431475763118118) (lf 56630687948871) (lf 56630687948871)) (lf 8389501005) (lf 3309929))) (node (node (node (lf 106501) (lf 113258758045774) (lf 106501) (lf 106501)) (node (lf 129754989887628) (lf 8486484171881704013902) (lf 129754989887628) (lf 129754989887628)) (node (lf 62127843434513) (lf 792710506539778060) (lf 62127843434513) (lf 62127843434513)) (lf 2023607)) (node (node (lf 1140973581) (lf 1144037459580928096) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930775) (lf 8855464099248444571744) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 7010555469509138186272) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 10268893333) (lf 9297996782744185028662) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1022407285433204758) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 936856480941473860) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408193)) (node (node (lf 1297089471455625232) (lf 8043744288718243676218) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 140749300523056) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175194319) (lf 3449251))) (node (node (node (lf 1630343) (lf 117656670355540) (lf 1630343) (lf 1630343)) (node (lf 1450129) (lf 981902372551442516) (lf 1450129) (lf 1450129)) (node (lf 8855446076609906933904) (lf 6124994650483552600078) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1153056760913395896)) (node (node (lf 14026940557) (lf 8412535051706494795828) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1022395190134030348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107603021) (lf 1153025969217847332) (lf 6107603021) (lf 6107603021)) (lf 3195157)) (node (node (lf 10404369013426299748362) (lf 1008906378532257846) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228358177) (lf 1022420479841370138) (lf 4228358177) (lf 4228358177)) (lf 1108012517094375590) (lf 3490127)) (node (node (lf 10773348927599102173188) (lf 9372026955618059157562) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14027399365) (lf 140752723607612) (lf 14027399365) (lf 14027399365)) (lf 1153054011731837136) (lf 819754097288069172))) (node (node (node (lf 1253521) (lf 139646433132549) (lf 1253521) (lf 1253521)) (node (lf 12282388627) (lf 1144039658134208596) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 936826794127523854) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606975676)) (node (node (lf 14161240211) (lf 1144013269854945332) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 140752723214348) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1153029268558086192) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 10403094669) (lf 8855446061760190873654) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1022413883442593828) (lf 14161584323) (lf 14161584323)) (lf 109412288176133264657432618) (lf 3244383)) (node (node (lf 127005875298467) (lf 981902372551442508) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315529805) (lf 124807858159686) (lf 7315529805) (lf 7315529805)) (lf 2007251) (lf 1135007170581987382))))) (node (node (node (node (node (lf 155653) (lf 927843786880041018) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 1008926169741606988) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784587) (lf 140751447810128) (lf 52232238784587) (lf 52232238784587)) (lf 2056419)) (node (node (lf 1646761) (lf 981902375571374166) (lf 1646761) (lf 1646761)) (node (lf 33538930286629) (lf 1144052852273938516) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 1153006176934510612) (lf 48934106488855) (lf 48934106488855)) (lf 14093884496544902529086)) (node (node (lf 10182981059645284720644) (lf 981883680853753908) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33539064422427) (lf 1022407284896333838) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913288357932669026382) (lf 140749300285488) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227941)) (node (node (lf 12684894349) (lf 9298185933928534933558) (lf 12684894349) (lf 12684894349)) (node (lf 55531042086981) (lf 1022425978070679588) (lf 55531042086981) (lf 55531042086981)) (lf 2056431) (lf 3375461))) (node (node (node (lf 1204359) (lf 123151745384455) (lf 1204359) (lf 1204359)) (node (lf 12685025445) (lf 1144046255204073548) (lf 12685025445) (lf 12685025445)) (node (lf 1071971074416656526) (lf 7305586270103599759372) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16980549813)) (node (node (lf 1171471) (lf 1026940570868416602) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 9298167939321234718810) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270018969750) (lf 140747555454998) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1157564759124345056)) (node (node (lf 1253401) (lf 9298185932829023305780) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 1022418280415428628) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709555343520) (lf 140750105591868) (lf 123709555343520) (lf 123709555343520)) (lf 3424567)) (node (node (lf 12819062927) (lf 8265069188806141919290) (lf 12819062927) (lf 12819062927)) (node (lf 127007083520195) (lf 1022418282294476848) (lf 127007083520195) (lf 127007083520195)) (lf 1941733) (lf 3285391))) (node (node (node (lf 1220741) (lf 1008919575154917454) (lf 1220741) (lf 1220741)) (node (lf 12819161231) (lf 8855446074954330406990) (lf 12819161231) (lf 12819161231)) (node (lf 101553310987325458780586000) (lf 855760901323079692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16577781943)) (node (node (lf 3288473613) (lf 1135032459349426276) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 9298240000213807661152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087579) (lf 828750299346173984) (lf 6376087579) (lf 6376087579)) (lf 3178765)) (node (node (lf 12416393365) (lf 981884780365316150) (lf 12416393365) (lf 12416393365)) (node (lf 12819325111) (lf 1022424877619511318) (lf 12819325111) (lf 12819325111)) (node (lf 1099004218327990436) (lf 1153035867104346182) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260741)) (node (node (lf 1335331) (lf 8486484160886587736122) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1022431476971077688) (lf 5973286983) (lf 5973286983)) (lf 17114718415) (lf 3416479))) (node (node (node (lf 335897) (lf 123154362794068) (lf 335897) (lf 335897)) (node (lf 16174686353) (lf 1026940568519524436) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 675618016410648590) (lf 6107619411) (lf 6107619411)) (lf 1040507)) (node (node (lf 1543675923) (lf 8043618184630142189620) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 1022407284762116108) (lf 3825655861) (lf 3825655861)) (node (lf 8389402701) (lf 936839988267057190) (lf 8389402701) (lf 8389402701)) (lf 3211543)) (node (node (lf 12550627475) (lf 1144014369366638646) (lf 12550627475) (lf 12550627475)) (node (lf 4094107681) (lf 1022418281220735008) (lf 4094107681) (lf 4094107681)) (lf 13282128667113555558440) (lf 3473751)) (node (node (lf 15369412773) (lf 1080977167783411788) (lf 15369412773) (lf 15369412773)) (node (lf 5302231115) (lf 1022435875420307518) (lf 5302231115) (lf 5302231115)) (lf 1153054011597390000) (lf 1035926879402246196)))) (node (node (node (node (lf 155659) (lf 1135009369605242938) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 1144034160575987788) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784527) (lf 124809066037336) (lf 52232238784527) (lf 52232238784527)) (lf 9224480056518695862450)) (node (node (lf 1812045835) (lf 1035945570965700694) (lf 1812045835) (lf 1812045835)) (node (lf 93089501971846011145191444) (lf 9371927891819419615318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 1153025968144105492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153061709118619886)) (node (node (lf 1237015) (lf 1135006070466052148) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1022420479036063758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338081) (lf 1153025970560024632) (lf 6510338081) (lf 6510338081)) (lf 3162407)) (node (node (lf 103364831690900) (lf 9298239977124063477814) (lf 103364831690900) (lf 103364831690900)) (node (lf 109964384813188) (lf 140752723410980) (lf 109964384813188) (lf 109964384813188)) (lf 1126030764565872842) (lf 3506533))) (node (node (node (lf 1335435) (lf 138546787221509) (lf 1335435) (lf 1335435)) (node (lf 12684927117) (lf 8043744299713359953998) (lf 12684927117) (lf 12684927117)) (node (lf 44535523156041) (lf 6125012663782550487052) (lf 44535523156041) (lf 44535523156041)) (lf 8523800631)) (node (node (lf 1216014781350232070) (lf 1135026961791287386) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9002857885867424759972) (lf 9371972930014716657754) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 1153024869035114522) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260675)) (node (node (lf 5972893719) (lf 9298239976024551850036) (lf 5972893719) (lf 5972893719)) (node (lf 1548475) (lf 1022425976996937748) (lf 1548475) (lf 1548475)) (node (lf 843875) (lf 1153035866567475262) (lf 843875) (lf 843875)) (lf 3391803)) (node (node (lf 104464343318678) (lf 981886979388637242) (lf 104464343318678) (lf 104464343318678)) (node (lf 118211393151171) (lf 1022425978875985968) (lf 118211393151171) (lf 118211393151171)) (lf 8523751535) (lf 3457393))) (node (node (node (lf 122887) (lf 1035941173053407310) (lf 122887) (lf 122887)) (node (lf 130853696225422) (lf 9371972923417646891086) (lf 130853696225422) (lf 130853696225422)) (node (lf 132506252353743) (lf 1153029266142167052) (lf 132506252353743) (lf 132506252353743)) (lf 16577667257)) (node (node (lf 5436219409) (lf 1135033558861054054) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 9371981942711529554020) (lf 101717107957911) (lf 101717107957911)) (node (lf 137453652033690) (lf 1153025968949411872) (lf 137453652033690) (lf 137453652033690)) (lf 3326221)) (node (node (lf 14564139161) (lf 1080963973643862070) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 124804636852246) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 972891875030270032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 12013854883) (lf 8486511182484352008250) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 1022421581634715708) (lf 7047028805) (lf 7047028805)) (lf 62129454063665) (lf 3359103))) (node (node (node (lf 1253511) (lf 126452897726548) (lf 1253511) (lf 1253511)) (node (lf 3959873587) (lf 1026943867054456916) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 7305739393590442262542) (lf 14698569923) (lf 14698569923)) (lf 2089211)) (node (node (lf 10403094675) (lf 9371783757939645825076) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 1022421578413490188) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 6936804530807277813808) (lf 53332690034775) (lf 53332690034775)) (lf 3326231)) (node (node (lf 12550627475) (lf 8265123229802647207990) (lf 12550627475) (lf 12550627475)) (node (lf 1441185969646010400) (lf 1022425977802244128) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 892971) (lf 3277145)) (node (node (lf 10846928731713944436742) (lf 119852807913548) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698537163) (lf 1022435875822960708) (lf 14698537163) (lf 14698537163)) (lf 974899) (lf 1144013270459334708)))) (node (node (node (node (lf 548883) (lf 8926167116) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1135030259721961548) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929432590) (lf 5534662810227242549260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389566517)) (node (node (lf 10403045515) (lf 1135024762902249558) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593222676) (lf 8486529212276024311894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 1153012774138593302) (lf 119311441649815) (lf 119311441649815)) (lf 1148555360443678910)) (node (node (lf 84023517546404981246148614) (lf 9371909858729212428340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004373065261234) (lf 1022435872199081998) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510288977) (lf 140749837156408) (lf 6510288977) (lf 6510288977)) (lf 3309863)) (node (node (lf 10805797015) (lf 102260219150394) (lf 10805797015) (lf 10805797015)) (node (lf 125357748953220) (lf 1022421580158320678) (lf 125357748953220) (lf 125357748953220)) (lf 7584194637) (lf 3178857))) (node (node (node (lf 1597603) (lf 139646903238732) (lf 1597603) (lf 1597603)) (node (lf 129754989985956) (lf 9298122896727891165262) (lf 129754989985956) (lf 129754989985956)) (node (lf 53331750412361) (lf 7231844329804901122060) (lf 53331750412361) (lf 53331750412361)) (lf 2089207)) (node (node (lf 13892706443) (lf 1026943869269082208) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424645268) (lf 9298239996915272777818) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 6493992592248802672672) (lf 15101272279) (lf 15101272279)) (lf 3547567)) (node (node (lf 3825475609) (lf 7896044233139708969014) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 140752723279892) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 7674737355146901635140) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 1318945) (lf 1080966172667183162) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 124806381764656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735119) (lf 3424627))) (node (node (node (lf 1171591) (lf 1135020364855738446) (lf 1171591) (lf 1171591)) (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 1008921229322158224) (lf 936825695286984716) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17248755897)) (node (node (lf 14026940559) (lf 1144052852743716988) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 9298240003512342544486) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510305365) (lf 140748226543648) (lf 6510305365) (lf 6510305365)) (lf 3260687)) (node (node (lf 1270064574753816586) (lf 9298086854736732602422) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 2089151) (lf 1022408385213284378) (lf 2089151) (lf 2089151)) (node (lf 1108016365720846534) (lf 17180721246) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457357)) (node (node (lf 10773132748219717271556) (lf 9371972912422530613306) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 1022435875286089788) (lf 13490512069) (lf 13490512069)) (lf 141303419363537) (lf 3473791))) (node (node (node (lf 1253509) (lf 138547391594580) (lf 1253509) (lf 1253509)) (node (lf 12148170899) (lf 1144037459110920276) (lf 12148170899) (lf 12148170899)) (node (lf 5973385285) (lf 7674737325460087685134) (lf 5973385285) (lf 5973385285)) (lf 14020088513050675347516)) (node (node (lf 12013723795) (lf 1008905279020564532) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 1022435872064864268) (lf 12416639145) (lf 12416639145)) (node (lf 69825498701911) (lf 1153024870511509552) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 10805797013) (lf 9298140897932261146678) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 124805308022816) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3539291)) (node (node (lf 12282306727) (lf 131948912214092) (lf 12282306727) (lf 12282306727)) (node (lf 5436448843) (lf 1022431477910601798) (lf 5436448843) (lf 5436448843)) (lf 2023669) (lf 100064484294710)))) (node (node (node (node (lf 1204357) (lf 119855693643852) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 1144039658134208588) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 639588119208902668) (lf 131405666967695) (lf 131405666967695)) (lf 2072821)) (node (node (lf 9887797105876965343236) (lf 1008926172224684122) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99517816152213) (lf 9298239994716249522262) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068102) (lf 7674728322658879438870) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304358904033)) (node (node (lf 12282159251) (lf 8855446060660679245876) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 1022405086275698708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345441489) (lf 936852082894962748) (lf 141302345441489) (lf 141302345441489)) (lf 3375413)) (node (node (lf 12819112087) (lf 1035930175722324026) (lf 12819112087) (lf 12819112087)) (node (lf 98530627489893313900199942) (lf 1022435873809694758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177957) (lf 3342697))) (node (node (node (lf 172037) (lf 963883578881130574) (lf 172037) (lf 172037)) (node (lf 12819243175) (lf 8855419053356566134862) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192781) (lf 1153018271025725452) (lf 62128917192781) (lf 62128917192781)) (lf 17114783975)) (node (node (lf 2214731791) (lf 1144037459715145824) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 9298185957018279116896) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 792721502327144480) (lf 15101272265) (lf 15101272265)) (lf 3227913)) (node (node (lf 10805780631) (lf 9371783759039157452854) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 1022408384944848918) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 936856481612562500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 1319065) (lf 8265105217603160948794) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 140754334122032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1974511) (lf 3187075))) (node (node (node (lf 139271) (lf 117656804573268) (lf 139271) (lf 139271)) (node (lf 1974449) (lf 1080981565829988436) (lf 1974449) (lf 1974449)) (node (lf 1080987069898621072) (lf 7231799294908138962958) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 135256306548920)) (node (node (lf 11879587985) (lf 8486322028001467220020) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 1022398488668962828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389353557) (lf 1153018272770555942) (lf 8389353557) (lf 8389353557)) (lf 3227925)) (node (node (lf 1269907) (lf 1026920777310175286) (lf 1269907) (lf 1269907)) (node (lf 4228325425) (lf 1022424877887946778) (lf 4228325425) (lf 4228325425)) (lf 9076870067985174806694) (lf 3244369)) (node (node (lf 12148056227) (lf 9372080998813587701818) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 140754334220348) (lf 14564270277) (lf 14564270277)) (lf 1153054011731837104) (lf 98964972601396))) (node (node (node (lf 1384593) (lf 139646903238740) (lf 1384593) (lf 1384593)) (node (lf 12550824099) (lf 1135033558256894036) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 1153035863346249742) (lf 5704818709) (lf 5704818709)) (lf 1153060609606910140)) (node (node (lf 7748434236364146507923) (lf 8265069185507607035956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 833265998702641304) (lf 1022398488803180558) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364451407) (lf 1153030368069730352) (lf 69825364451407) (lf 69825364451407)) (lf 3277089)) (node (node (lf 12684845205) (lf 9298167919530025418806) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 1022418281489170468) (lf 14161600707) (lf 14161600707)) (lf 1958125) (lf 3277151)) (node (node (lf 15503646887) (lf 1008923970718318668) (lf 15503646887) (lf 15503646887)) (node (lf 5436448781) (lf 140752723689542) (lf 5436448781) (lf 5436448781)) (lf 2007219) (lf 1144014369836744758))))) (node (node (node (node (node (lf 548869) (lf 102263507550266) (lf 548869) (lf 548869)) (node (lf 3825541159) (lf 1026940568519524428) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 140752723771472) (lf 52232238784583) (lf 52232238784583)) (lf 1859795)) (node (node (lf 7379454317793767374980) (lf 1008923973335646294) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286613) (lf 8265123247394833252438) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641372183) (lf 1153018271562596372) (lf 52232641372183) (lf 52232641372183)) (lf 14093884496544902398014)) (node (node (lf 12147925139) (lf 1008905279020630068) (lf 12147925139) (lf 12147925139)) (node (lf 34638576050203) (lf 1022408384407977998) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 140749300367408) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 12684796045) (lf 9371972910223507357750) (lf 12684796045) (lf 12684796045)) (node (lf 97926090784102505085681668) (lf 1022431475628900388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958091) (lf 3391845))) (node (node (node (lf 1335431) (lf 123154362794060) (lf 1335431) (lf 1335431)) (node (lf 11879620749) (lf 1144052852273938508) (lf 11879620749) (lf 11879620749)) (node (lf 1071971074416623758) (lf 7674521151578461880332) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16443547829)) (node (node (lf 1215980696489771014) (lf 1035947769988956250) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 134702591025301) (lf 9371954915616207143002) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 140747555536918) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 1677910037) (lf 9371972909123995729972) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 1022420479438716948) (lf 8389107765) (lf 8389107765)) (node (lf 140752589619360) (lf 140750105673788) (lf 140752589619360) (lf 140752589619360)) (lf 3178809)) (node (node (lf 12819030159) (lf 8855364999165921312826) (lf 12819030159) (lf 12819030159)) (node (lf 118211393167559) (lf 1022420481317765168) (lf 118211393167559) (lf 118211393167559)) (lf 2072813) (lf 3375473))) (node (node (node (lf 1351813) (lf 1008919575289135182) (lf 1351813) (lf 1351813)) (node (lf 16040583311) (lf 9298167932724164952142) (lf 16040583311) (lf 16040583311)) (node (lf 101553901283135817486237712) (lf 1153025967607234572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577650871)) (node (node (lf 5435957261) (lf 1144039658604183652) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 9372026976508780085344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 1153022670414479392) (lf 52232909905947) (lf 52232909905947)) (lf 3195149)) (node (node (lf 14563877013) (lf 1008906378532192310) (lf 14563877013) (lf 14563877013)) (node (lf 12819325111) (lf 1022425977131155478) (lf 12819325111) (lf 12819325111)) (node (lf 9003074083391570215076) (lf 972886377472131142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 2617548835) (lf 8855419042361449857082) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 124806918553656) (lf 7047028807) (lf 7047028807)) (lf 2089199) (lf 3441021))) (node (node (node (lf 598041) (lf 125353251864660) (lf 598041) (lf 598041)) (node (lf 1466419) (lf 1035947767908483156) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 7305658328797149446158) (lf 14698602707) (lf 14698602707)) (lf 1007707)) (node (node (lf 1812111379) (lf 8264979113515059462196) (lf 1812111379) (lf 1812111379)) (node (lf 3825655849) (lf 1022408384273760268) (lf 3825655849) (lf 3825655849)) (node (lf 8389304397) (lf 1153035864956862502) (lf 8389304397) (lf 8389304397)) (lf 3227927)) (node (node (lf 12550627467) (lf 8412679167994082541622) (lf 12550627467) (lf 12550627467)) (node (lf 4094042145) (lf 1022420480244023328) (lf 4094042145) (lf 4094042145)) (lf 13282160193960348811304) (lf 3178841)) (node (node (lf 8412526037914533249156) (lf 1135020364117164108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 124807321288766) (lf 6107537483) (lf 6107537483)) (lf 974965) (lf 1135006071070359604)))) (node (node (node (node (lf 286731) (lf 1144016568860000314) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 1026943867054456908) (lf 7046766629) (lf 7046766629)) (node (lf 52232104501263) (lf 124809066119256) (lf 52232104501263) (lf 52232104501263)) (lf 2007157)) (node (node (lf 1812062219) (lf 1080981567239487574) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025198314593337380) (lf 8855446079352376918102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 1153029266679037972) (lf 119311441748167) (lf 119311441748167)) (lf 9445881521099734106302)) (node (node (lf 47832447000599) (lf 1144013269855010868) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550600218) (lf 1022424877082640398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690018385) (lf 7674728341350577111096) (lf 53332690018385) (lf 53332690018385)) (lf 3211559)) (node (node (lf 103364831690892) (lf 9372026953419035902006) (lf 103364831690892) (lf 103364831690892)) (node (lf 1026930679425286276) (lf 1022413883576811558) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941613) (lf 3539301))) (node (node (node (lf 1597579) (lf 138547391594572) (lf 1597579) (lf 1597579)) (node (lf 15906152589) (lf 8265105228598277226574) (lf 15906152589) (lf 15906152589)) (node (lf 53331750412365) (lf 6493947545257412608012) (lf 53331750412365) (lf 53331750412365)) (lf 7986798679)) (node (node (lf 1187983) (lf 1135026961925505114) (lf 1187983) (lf 1187983)) (node (lf 9002857885867424759956) (lf 8855473103149164445786) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 1153025968546758682) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326211)) (node (node (lf 2214797333) (lf 9372026952319524274228) (lf 2214797333) (lf 2214797333)) (node (lf 16980091067) (lf 1022435872601735188) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 1153040264614051902) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 104464343318670) (lf 1008908577555513402) (lf 104464343318670) (lf 104464343318670)) (node (lf 127007486173379) (lf 1022431476434206768) (lf 127007486173379) (lf 127007486173379)) (lf 7584211023) (lf 3482023))) (node (node (node (lf 188423) (lf 1080977169192976462) (lf 188423) (lf 188423)) (node (lf 130854635831438) (lf 8855473096552094679118) (lf 130854635831438) (lf 130854635831438)) (node (lf 123709085573265) (lf 7674737324360576057356) (lf 123709085573265) (lf 123709085573265)) (lf 17248985305)) (node (node (lf 9731956877) (lf 1144040758250029158) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 9298240002412830916708) (lf 105015777091751) (lf 105015777091751)) (node (lf 137453651968154) (lf 7674728328156437577760) (lf 137453651968154) (lf 137453651968154)) (lf 3162383)) (node (node (lf 1269787) (lf 1135007169977614390) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 124804636934166) (lf 1564855) (lf 1564855)) (node (lf 108203214782563847118798886) (lf 114356189380688) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511)) (node (node (lf 1017911383462019235) (lf 8855446063959214129210) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5973352521) (lf 1022424880169648188) (lf 5973352521) (lf 5973352521)) (lf 13577312605488510992464) (lf 3383707))) (node (node (node (lf 1384583) (lf 131950321729620) (lf 1384583) (lf 1384583)) (node (lf 12282405043) (lf 1035951066443415636) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 828740403070435342) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 12013707411) (lf 927840484519936052) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974313) (lf 1022424876948422668) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690034767) (lf 7010591507102250238000) (lf 53332690034767) (lf 53332690034767)) (lf 3162395)) (node (node (lf 14698111123) (lf 8412697182392592056374) (lf 14698111123) (lf 14698111123)) (node (lf 1441185969645944864) (lf 1022431475360464928) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 909411) (lf 3342681)) (node (node (lf 10847144904496058220550) (lf 123151745450060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 124807723860036) (lf 13893197963) (lf 13893197963)) (lf 811059) (lf 837769595174993974)))) (node (node (node (node (lf 548899) (lf 9060384844) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1144037459110920268) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 6124958620587021942796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852564565)) (node (node (lf 909811796654784651) (lf 1144031962022789206) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 103916265447603) (lf 9371972927815693402198) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 1153018271696814102) (lf 135804250415255) (lf 135804250415255)) (lf 141304359002353)) (node (node (lf 10256777044238889312262) (lf 8265123228703135580212) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150620029082) (lf 124804099981326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288929) (lf 1153025970828460092) (lf 6510288929) (lf 6510288929)) (lf 3326247)) (node (node (lf 10805797007) (lf 963872580610654266) (lf 10805797007) (lf 10805797007)) (node (lf 1630279) (lf 1022424878693253158) (lf 1630279) (lf 1630279)) (lf 8389501029) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 139647037456460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754184581260) (lf 9371909873022863589454) (lf 129754184581260) (lf 129754184581260)) (node (lf 62127843434569) (lf 7674566187574735667212) (lf 62127843434569) (lf 62127843434569)) (lf 2023655)) (node (node (lf 1695887) (lf 1026943869403299936) (lf 1695887) (lf 1695887)) (node (lf 1499191) (lf 9372026973210245202010) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 6789194540624220913696) (lf 123709622509721) (lf 123709622509721)) (lf 3383707)) (node (node (lf 5972959257) (lf 8043618185729653817398) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 1022401787874983958) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 891820485338775620) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 6509830169) (lf 1135009369000935482) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 140749300326448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194343) (lf 3539315))) (node (node (node (lf 1237127) (lf 1144027563976278094) (lf 1237127) (lf 1237127)) (node (lf 1369155862660448272) (lf 9372026966613175435342) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1080978823360086160) (lf 1153035863212032012) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 140753999134936)) (node (node (lf 10805715085) (lf 1144052852877934716) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 9372081023002843512934) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510305357) (lf 1153018272636338212) (lf 6510305357) (lf 6510305357)) (lf 3326223)) (node (node (lf 1270064576834265106) (lf 9371873831031705026614) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228358201) (lf 1022413882771505178) (lf 4228358201) (lf 4228358201)) (lf 1108016365720846502) (lf 3490125)) (node (node (lf 10773348921001831055364) (lf 9298194943326812946490) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 124807186989116) (lf 14027399367) (lf 14027399367)) (lf 141303419347153) (lf 3506559))) (node (node (node (lf 1384581) (lf 138546787287047) (lf 1384581) (lf 1384581)) (node (lf 12550856883) (lf 1080989262411497556) (lf 12550856883) (lf 12550856883)) (node (lf 7852466261) (lf 891790798524825614) (lf 7852466261) (lf 7852466261)) (lf 1153060609606975724)) (node (node (lf 14161207443) (lf 1080962874132234292) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 124803965763596) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701903) (lf 1153025970023153712) (lf 69825498701903) (lf 69825498701903)) (lf 3178785)) (node (node (lf 10805797005) (lf 9371927874227233570870) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 140752723378208) (lf 13356277955) (lf 13356277955)) (lf 1007659) (lf 3342685)) (node (node (lf 12282290339) (lf 138546787287116) (lf 12282290339) (lf 12282290339)) (node (lf 5436448837) (lf 1022435875957178438) (lf 5436448837) (lf 5436448837)) (lf 2056437) (lf 1026920779524898870)))) (node (node (node (node (lf 1335429) (lf 119855827861580) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 1135033558256894028) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416656582) (lf 639588119879991308) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2007269)) (node (node (lf 1207006482650996740) (lf 1008926169741606919) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 103916265447589) (lf 9372081014206750490710) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 891795195900248086) (lf 972895731106496662) (lf 972895731106496662)) (lf 17249050865)) (node (node (lf 14429642899) (lf 9298167918430513791028) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 1022407285298987028) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 1153035866433257532) (lf 123709622460577) (lf 123709622460577)) (lf 3424565)) (node (node (lf 12819112079) (lf 1080966172667117626) (lf 12819112079) (lf 12819112079)) (node (lf 98531217785703672605851654) (lf 124805710594086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980517101) (lf 3359083))) (node (node (node (lf 303109) (lf 963883579015348302) (lf 303109) (lf 303109)) (node (lf 11879637135) (lf 9298140911126400680014) (lf 11879637135) (lf 11879637135)) (node (lf 53331750395921) (lf 7231952416195958210572) (lf 53331750395921) (lf 53331750395921)) (lf 17114783959)) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 30239992635415) (lf 9371972933313251541088) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272217) (lf 1153018272367902752) (lf 15101272217) (lf 15101272217)) (lf 3260681)) (node (node (lf 12416393367) (lf 927841584031563830) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1022413882503069718) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 1153035866970128452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 1319057) (lf 8855401027962940342330) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1022420481854636088) (lf 1646665) (lf 1646665)) (lf 17114718439) (lf 3219847))) (node (node (node (lf 204817) (lf 119855693643860) (lf 204817) (lf 204817)) (node (lf 16174686377) (lf 1135024762163740756) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 7305586271203111387150) (lf 1728595) (lf 1728595)) (lf 140753998905528)) (node (node (lf 14027071633) (lf 9297978767246163886132) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 1022399588180606988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389353549) (lf 1153022670817132582) (lf 8389353549) (lf 8389353549)) (lf 3277077)) (node (node (lf 1269899) (lf 1035927976699134006) (lf 1269899) (lf 1269899)) (node (lf 4228325409) (lf 1022407286104293408) (lf 4228325409) (lf 4228325409)) (lf 62129454243941) (lf 3260753)) (node (node (lf 15369281699) (lf 981897974504865868) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 1022424880303865918) (lf 14564335817) (lf 14564335817)) (lf 1085498367919390896) (lf 98964972666932))) (node (node (node (lf 1646737) (lf 139646433132551) (lf 1646737) (lf 1646737)) (node (lf 12550824083) (lf 1144040757645852756) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 972855591146553358) (lf 1761367) (lf 1761367)) (lf 1139548161054703804)) (node (node (lf 1220629) (lf 8855364995867386429492) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1022399588314824718) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1153035865627951152) (lf 69825364418639) (lf 69825364418639)) (lf 3326241)) (node (node (lf 12684845197) (lf 9371954895824997842998) (lf 12684845197) (lf 12684845197)) (node (lf 14161633475) (lf 1022420480512458788) (lf 14161633475) (lf 14161633475)) (lf 1941731) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 1035945568885194828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5167947789) (lf 1022435876628267088) (lf 5167947789) (lf 5167947789)) (lf 2023651) (lf 1144014369970962486))))) (node (node (node (node (node (lf 155655) (lf 981886982408585274) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1080983764853276748) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 140751448006736) (lf 44535523106831) (lf 44535523106831)) (lf 1859763)) (node (node (lf 1138699) (lf 1026938371710943318) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 8855419057754612645974) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 828743702276407316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093884496544365527102)) (node (node (lf 12147957909) (lf 1026919677798547508) (lf 12147957909) (lf 12147957909)) (node (lf 32439015923739) (lf 1022413881966198798) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338137) (lf 7010609525898806263864) (lf 6510338137) (lf 6510338137)) (lf 3309861)) (node (node (lf 846764701211852940) (lf 9298194941127789690934) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 97926681079912863791333380) (lf 1022435873675477028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859787) (lf 3424613))) (node (node (node (lf 1597575) (lf 126452763508812) (lf 1597575) (lf 1597575)) (node (lf 12685025421) (lf 1135020364117213262) (lf 12685025421) (lf 12685025421)) (node (lf 1071970524325265550) (lf 675616916227932172) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523800679)) (node (node (lf 9961593089371192508422) (lf 1080983766262743130) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 8486529214475047567450) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 747682207518474266) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 2214797335) (lf 9298194940028278063156) (lf 2214797335) (lf 2214797335)) (node (lf 12685107381) (lf 1022421578950361108) (lf 12685107381) (lf 12685107381)) (node (lf 140752589553824) (lf 1153029269497610302) (lf 140752589553824) (lf 140752589553824)) (lf 3227961)) (node (node (lf 855771900466610318) (lf 9298086856935755857978) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 127007486189767) (lf 1022421580829409328) (lf 127007486189767) (lf 127007486189767)) (lf 1957999) (lf 3408241))) (node (node (node (lf 1613957) (lf 1026933973664432206) (lf 1613957) (lf 1613957)) (node (lf 104465417158798) (lf 9371954909019137376334) (lf 104465417158798) (lf 104465417158798)) (node (lf 101553901350691461298454544) (lf 882782499087351820) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17249001689)) (node (node (lf 3288604689) (lf 1144039658134208519) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 9372081019704308629600) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 7010609512704666730528) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244301)) (node (node (lf 12416458905) (lf 1026920777310109750) (lf 12416458905) (lf 12416458905)) (node (lf 1564859) (lf 1022431474689376278) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 108858631241798) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 11208532131) (lf 9298140900131284402234) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 124806918635576) (lf 5436416069) (lf 5436416069)) (lf 1958095) (lf 3473789))) (node (node (node (lf 79791760605869320014184452) (lf 125353386082388) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3691421747) (lf 1135026961187029076) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 747675609777618958) (lf 14430134467) (lf 14430134467)) (lf 1007675)) (node (node (lf 1812127763) (lf 8412553066105004310580) (lf 1812127763) (lf 1812127763)) (node (lf 3825655833) (lf 1022413881831981068) (lf 3825655833) (lf 3825655833)) (node (lf 1567320846489043028) (lf 140748629196838) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3277079)) (node (node (lf 14698111115) (lf 9298122883533751631926) (lf 14698111115) (lf 14698111115)) (node (lf 3825606689) (lf 1022421579755667488) (lf 3825606689) (lf 3825606689)) (lf 13282160193960214593576) (lf 3211609)) (node (node (lf 1368103) (lf 1144027563506122828) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 1022425980218163268) (lf 6107553867) (lf 6107553867)) (lf 958515) (lf 1144013270325116980)))) (node (node (node (node (lf 548875) (lf 113258623778892) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 1035951066443415628) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465414) (lf 15234564190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566565)) (node (node (lf 9597722763) (lf 1080981567373705302) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 9298167937122211463254) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1153035863748902932) (lf 119311441748119) (lf 119311441748119)) (lf 1153061709118619838)) (node (node (lf 10256632912558071889926) (lf 8043744285419708792884) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178115550791936065562) (lf 1022425976594284558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690018337) (lf 882806689014251576) (lf 53332690018337) (lf 53332690018337)) (lf 3227943)) (node (node (lf 103364428988556) (lf 9372080996614564446262) (lf 103364428988556) (lf 103364428988556)) (node (lf 1026930679425286276) (lf 1022418281623388198) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194661) (lf 3424615))) (node (node (node (lf 1335443) (lf 138546787221511) (lf 1335443) (lf 1335443)) (node (lf 15906349197) (lf 8412679181188222074958) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434573) (lf 6789095450437302304780) (lf 62127843434573) (lf 62127843434573)) (lf 7986798647)) (node (node (lf 13892722831) (lf 1144034161046044762) (lf 13892722831) (lf 13892722831)) (node (lf 9002839869819446395028) (lf 9298194960918998990938) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792317210438467608) (lf 936833391197290522) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3416479)) (node (node (lf 3825410069) (lf 9372080995515052818484) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 124804502634516) (lf 16980091067) (lf 16980091067)) (node (lf 1892579) (lf 140750239809598) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 104464343285902) (lf 1026922976333430842) (lf 104464343285902) (lf 104464343285902)) (node (lf 127008023044291) (lf 1022435874480783408) (lf 127008023044291) (lf 127008023044291)) (lf 8523735143) (lf 3359091))) (node (node (node (lf 319495) (lf 1080977169327194190) (lf 319495) (lf 319495)) (node (lf 130854635749518) (lf 9298194954321929224270) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353737) (lf 891789698342109196) (lf 132506252353737) (lf 132506252353737)) (lf 17248985273)) (node (node (lf 10805715087) (lf 1135039056419192944) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 9372026978707803340900) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 1153035864554209312) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211535)) (node (node (lf 50031738707979) (lf 1144014369366573110) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325175) (lf 140752723296278) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563297027211302) (lf 140751447769168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)) (node (node (lf 1351717) (lf 9298167921729048674362) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 1022425979681292348) (lf 7047094345) (lf 7047094345)) (lf 13577312605488510992432) (lf 3408255))) (node (node (node (lf 1646727) (lf 131950455947348) (lf 1646727) (lf 1646727)) (node (lf 12550840499) (lf 1080987063388209236) (lf 12550840499) (lf 12550840499)) (node (lf 5704933445) (lf 1153024868229808142) (lf 5704933445) (lf 5704933445)) (lf 2056379)) (node (node (lf 14161191059) (lf 98961684267060) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 1022425976460066828) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701915) (lf 1153022671488221232) (lf 69825498701915) (lf 69825498701915)) (lf 3195163)) (node (node (lf 14698111115) (lf 8486484158687564480566) (lf 14698111115) (lf 14698111115)) (node (lf 1441185969377509408) (lf 1022435873407041568) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 909387) (lf 3391835)) (node (node (lf 88859811120682653817520134) (lf 125351037141068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 124807723941956) (lf 14698504387) (lf 14698504387)) (lf 679987) (lf 100064484229174)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656670355532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1080989262411497548) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 7305550241306580729868) (lf 114912858300559) (lf 114912858300559)) (lf 7852564533)) (node (node (lf 1155085) (lf 1144031962157006934) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 8855473100950141190230) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1153024868766679062) (lf 118211661586583) (lf 118211661586583)) (lf 17249067249)) (node (node (lf 12282175639) (lf 9298140896832749518900) (lf 12282175639) (lf 12282175639)) (node (lf 1126004373065261210) (lf 124804100063246) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6510223393) (lf 1153029269363392572) (lf 6510223393) (lf 6510223393)) (lf 3244337)) (node (node (lf 12819112091) (lf 981886979388571706) (lf 12819112091) (lf 12819112091)) (node (lf 56630151028807) (lf 1022425978204897318) (lf 56630151028807) (lf 56630151028807)) (lf 7315693645) (lf 3228009))) (node (node (node (lf 1089541) (lf 113258623828046) (lf 1089541) (lf 1089541)) (node (lf 129754989985932) (lf 8265123242996786741326) (lf 129754989985932) (lf 129754989985932)) (node (lf 62128917192783) (lf 7674593209172499939340) (lf 62128917192783) (lf 62128917192783)) (lf 2023639)) (node (node (lf 1187857) (lf 1135030260460388448) (lf 1187857) (lf 1187857)) (node (lf 34638441930791) (lf 9372081016405773746266) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 6936768493214165762080) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 5973155865) (lf 8412553067204515938358) (lf 5973155865) (lf 5973155865)) (node (lf 2072765) (lf 1022405086409916438) (lf 2072765) (lf 2072765)) (node (lf 57731139018789) (lf 1153030369411907652) (lf 57731139018789) (lf 57731139018789)) (lf 3375425)) (node (node (lf 6509830161) (lf 1144016568389894202) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 140752723509296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114734831) (lf 3252619))) (node (node (node (lf 1368199) (lf 1144027564110495822) (lf 1368199) (lf 1368199)) (node (lf 1450153) (lf 9372081009808703979598) (lf 1450153) (lf 1450153)) (node (lf 1080987069898670224) (lf 1153002877996924942) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140753999134904)) (node (node (lf 11879456909) (lf 819754093328646196) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 9372081028500401651824) (lf 135802505322647) (lf 135802505322647)) (node (lf 8389402715) (lf 1153024869706203172) (lf 8389402715) (lf 8389402715)) (lf 3178773)) (node (node (lf 1270064576834265098) (lf 981884780365381686) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228358193) (lf 1022418280818081818) (lf 4228358193) (lf 4228358193)) (lf 1071983720075411622) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 9298239979323086733370) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 124807187071036) (lf 14564270279) (lf 14564270279)) (lf 141303419117745) (lf 3539327))) (node (node (node (lf 1646725) (lf 138547525812308) (lf 1646725) (lf 1646725)) (node (lf 12282388643) (lf 1135032458745249876) (lf 12282388643) (lf 12282388643)) (node (lf 5973385237) (lf 1153030365788028942) (lf 5973385237) (lf 5973385237)) (lf 9445872513900345131196)) (node (node (lf 12013756563) (lf 1135006070465986612) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 124803965845516) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938767) (lf 882802290296651824) (lf 52232909938767) (lf 52232909938767)) (lf 3211553)) (node (node (lf 12684894363) (lf 8412724203990356328502) (lf 12684894363) (lf 12684894363)) (node (lf 13624713411) (lf 1022408385884373028) (lf 13624713411) (lf 13624713411)) (lf 614443) (lf 3162463)) (node (node (lf 15503515811) (lf 139646433132620) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 124807858077766) (lf 44535388872717) (lf 44535388872717)) (lf 2007267) (lf 1080963975053443126)))) (node (node (node (node (lf 1597573) (lf 123151745384453) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 1144040757645852748) (lf 12416589993) (lf 12416589993)) (node (lf 936862535504150670) (lf 6124994649384040972300) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007221)) (node (node (lf 1155211) (lf 1008926172358901850) (lf 1155211) (lf 1155211)) (node (lf 103916265447573) (lf 8486511200076538052698) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068054) (lf 1153030366324899862) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17249050849)) (node (node (lf 14429905047) (lf 9371954894725486215220) (lf 14429905047) (lf 14429905047)) (node (lf 4094124085) (lf 1022408384810631188) (lf 4094124085) (lf 4094124085)) (node (lf 141302345441441) (lf 972880879913992252) (lf 141302345441441) (lf 141302345441441)) (lf 3522869)) (node (node (lf 10403111055) (lf 1135009369000869946) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821732469624815622) (lf 124805710676006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974509) (lf 3391851))) (node (node (node (lf 565253) (lf 981897977390645326) (lf 565253) (lf 565253)) (node (lf 12819243151) (lf 9371927887421373104206) (lf 12819243151) (lf 12819243151)) (node (lf 62127843418129) (lf 7674674273965792755724) (lf 62127843418129) (lf 62127843418129)) (lf 17114783927)) (node (node (lf 5435957263) (lf 1035953267681312868) (lf 5435957263) (lf 5435957263)) (node (lf 34638307581975) (lf 9298194964217533874272) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 6936804522011184791584) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293449)) (node (node (lf 14563877015) (lf 100061195894838) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 1022418280549646358) (lf 8523341879) (lf 8523341879)) (node (lf 1099008066820260036) (lf 936857580453101638) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195205)) (node (node (lf 1843361) (lf 9371909862027747311674) (lf 1843361) (lf 1843361)) (node (lf 4899528773) (lf 1022421581366280248) (lf 4899528773) (lf 4899528773)) (lf 16040911055) (lf 3375485))) (node (node (node (lf 335889) (lf 119855827861588) (lf 335889) (lf 335889)) (node (lf 16174686353) (lf 1144031961552699476) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 7674521152677973508110) (lf 5839167571) (lf 5839167571)) (lf 140753864687800)) (node (node (lf 14027202705) (lf 9371765743541136310324) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 1022401787203895308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256205) (lf 1153024869840420902) (lf 6510256205) (lf 6510256205)) (lf 3326229)) (node (node (lf 1532059) (lf 1080963973643927606) (lf 1532059) (lf 1532059)) (node (lf 4228259873) (lf 1022408385615937568) (lf 4228259873) (lf 4228259873)) (lf 62129454243881) (lf 3342673)) (node (node (lf 125906229436579) (lf 1008919572671742028) (lf 125906229436579) (lf 125906229436579)) (node (lf 972891882211819716) (lf 1022425979815510078) (lf 972891882211819716) (lf 972891882211819716)) (lf 9445818464107209818288) (lf 1026919680013271092))) (node (node (node (lf 1384601) (lf 139647037456468) (lf 1384601) (lf 1384601)) (node (lf 6863008549520194945170) (lf 1135039055815114836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 78072305664014) (lf 52232775721031) (lf 52232775721031)) (lf 2089087)) (node (node (lf 10182836929063844724740) (lf 9298086853637220974644) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638710399019) (lf 1022401787338113038) (lf 34638710399019) (lf 34638710399019)) (node (lf 12913153249393756520526) (lf 972874282844225584) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178789)) (node (node (lf 10805747853) (lf 8486529194683838267446) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1022421580024102948) (lf 1613893) (lf 1613893)) (lf 1941707) (lf 3342687)) (node (node (lf 1384489) (lf 1135024762163740748) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 124808529166416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023635) (lf 102263507484730))))))
set_option maxRecDepth 524288 in
private def p25503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104273dc2f51cf528ce73f84f509e628ca73fca4509fa2a3a29fc61d1ae614fa32fc65f09ea13bc51e465f948a13ec551465d8cba17cc32f43ed87da02cc04a4e478976391a73ec6550cae052c17d4e7b85e6021273cc63905e6195a73bc06d004a079273ac05500ae0b7a739c63905ea045c16d46838cc21a0a738c60f0b2a19ce33086729cdf14bc72a4e6d867e0cf43f64e6b99ae32241438d089afb010c022861f1af939a62dc844b0849358e6b1836a9cab18d472a4dab8b6a176a341c6731b561a0a3abc7ad0ead399e27c86809ccb1f2435983689ba319846e886729c8711e47214e5d8c3e3972731c041008a398612d82349cbf099c17182c29cbb010c022826d05e20aba72dc201173d396611f831a9caf16e422585d89cab16d42aa4e538a5a187429f47898f5a1e22353c04b0d4d02a602580a88d771edc35d80668dfb1d7c0dc87350df9384e70980669c2b019c70a81d29ca3183c2ca8529055e0ab40e7831d0a7619cc3c387b90f89393e09e80849c9b124c0d74e2d9c5a12ba725c2f5010939263b286e18f761b82723c4bd010938860a38e208f631f0c3d885f08d7b1af40334e45837238ae71586e49c8738f40808e418ece1b663de86d89c7f137450a4e3d879212c271dc4d71521298653084e514052a4626e84db13d928d60718110945b28b427584ed09de28d2516ca2d148e13dc5484a2d89f213ec5164a8b946e13f45424a3f951613c451f4a2b89e613d451546c58d8a38ec50984d914e138ee26984d513e91b165518a0909be299a0abc1570d8938e60298057049538de069824c9c6b0cec4c748dd84d209ac46e4e33858a1f44391c7b90e4538c630b87b38f721ecc2f847698f6e1da2717c6f50d9b1eec3664e2d8ed238ae3db86f89c0b38ac7028a889c5713e427e8a3c9c530cf419f89389c4f13645124e258f7a1b12711c1491c43036c0424e1f89a621da70ec3dd0ca9386e06e80849c33028411b48e7864a0c844734e178d8a1ef437148a3914622840424a2f89f213ec51748b3916622d40424e158e021ae21c9c04707251af635e81010f461b726d3c0671b4e1daa709c6bb0f6e1d6a708c053049d1c0e3db87029c1f231446480849c1b034c0424e0b89b229da704cd6306d1381e0a580849c0b13ec5194e0384b616ec1264e0188ca0dec1d94dff8412074a6f7c66d099a132c2c28dee9bfb37242c54dfb82be0cac18b4df98cce0d046ec47618f721d826fbc7810eb137d60a5821f01be0212399c73d0e651e463d687909b6305840d547cb8cce0d046d847298762154a341c7cb0e52198c34185eb061137ce3318629067a1a0a6f8cd870f7d37be2ff86929bdb199c19d8db09b6714ac6d94deb8c4e16bc3404dc98b0e18142674d5d8732152a13dc66f0632357413d827d1b9137a637a86ed8f761bb26f3cda700cd1c9e3db87269bcb118c24447a1822e02122bcc7a10af1378e2db868a9bab167c1f58dd49b8f16ec12444d18cde182413d827d1b8e13423e0c66f02d2132c304831a8d5f1abc3e04de1885e17426efc0b50845377633783490b8a0c4c30086928d0f198c3434ddb8b661a1a348c5b70d2137663158684868b19bc13a83449baf19bc1a3831a8947191408f82de893b128c2ff849c9bab16e42c54dd387da0fa401a4dd19b6e373e33186270b5e1a0a2a7c52b0a9d373629785bf076219042ad479d869e1a323b8c5790f7e1f343ce46b18d621dc26e5c7c30edd37261f88dc787de00d222bc4570edd1e3e3c787d09b8b14c429980349b8718a427e86808ea71eb43a94dc18f821f0c3d346a78d4e1b340534dbf9ac21e926dec5ab1b77198c3414dad8cde36b26dcc645023e0b6a6dbcdab0f9536d630484a48f1f1ee43c7479f8f3e15e26d9c3990a9d0d161a283129b6309ac184448788be121a6d7c4650c8a047c25246818cc61a026d6c15f063536ae3e687be9b5303a40844da78f461af26d2c3750769071e0228215038e0792159c2cf05f50aa615485fb0565368e36c81578f7a1bda0aac465099503be0ab800b02a903b607780ed0c15368613783129ab309b416d4cc38c86356265dccc3196a084c65d4cc3841e08446614d9f8086050c0424d9d8c3e0ab21c6c52d0a620e326cdc217042a08ca6ccc66f0b1532ce108820d1965365e02b8219010936562e0824a9b27187c1584d9182fe060c15847018f7a1c026c7c21500ae071c0fe47458f761d126c6c6690b42188433b4d8b80f212fa6c4c45f0952121a0b7c5c7084d05b60b6816f006935ae232866d1ad613441f783b49b0f1f3439444578d5e1f3a228c45100fa115a6c2c11f03610eae1d580349b0702d41264d8185c60daa6bfc11f093d35f613782b09af70cdc2d2867d8cd219f26bcc1ab047e06a26bbc6690b4a0cdc30d86769aeb14b429f473b8dca1edc36846b38d661cea6b9c3db0ca935b6336846507d61322395c66d1ad51ad63318d72861b198c6b686b50f7e0c3439586af0f9e35ce34286870bca15a4339430d8616179c1864d718f9e35be3e1872a9adb198c39487cb061617ac342430d861a15ac3394d6b87d635a623284d09acf15e43e7879f8f861e7a6b2c37507a618741c74d638e6e35863e687ca9abf1ac43ea4d5d899e182418c4d5b899e11ac23680349ab314bc2e081fb0ab5355e31f86929aab13c41f18399081d) (q (ReplayFast.packedGroup 6 0x3aa2799cdbf0b993cc609e86510c9615541688f2f824203d4079860a9e5b0e6c36ac74f0da93cae2e082488dfb032437e84429e5309c413b82fa9e4f15240f64f2583ba168c2a047158a9207b41d0874f0e293c8e370810e9e430a8408444258e9e1baa20fc41f08491c6635c871904a939661ee80830102396278fc0df08b53c76041807f097d3c6e087801103d53c660b084ca9e2f1cdc1b54f158b96354a789c3c50d753c462c88613064a19ca787c26d1db936d6322811f1b6a128a786c6430b8207ec2aa4f0b8afe08ca784c5a50c4619f2089c13101c6120c0894f07906e13ec42e40f781ee182a782c0e302013c0e36d87169e0307240f24eff81fe002c04c42d38c3a1502165c2d30596182a77ec0e502011dee369877a9df71b8c77cc6d902013bde2618eee9deb002c04d4ef381c6040436b86e10f351bfe36086fe9ddb02247764ef19c4a1b3a763c0ff1d8e0442776c0a71dda1b3a777c0e702a6044437286f09ddb389404d4eeb82a61bb43614ee98c0e17f416e45e98bd217b4773cdbb1dcb35c41844ee387d6133a1d5c4691d96126c08e83aa9dc3086c0f24edf84ce0b8c1464edd8c720b6276dc1271daa039c36886e502213b66231845f14cd3b5e2f583089dab02340534ed397ea2e6c2a48c0c9da311dc08047078e0e1ae2767c6b90eee159a766c7350dd53b2e234849e9d7f03ec01a47bd87a61ef20e9c1c503a509d613a8ebe9d9303fc763c6d90dc53b161068de69d87165c1944ec184d20c7c1854ebf86860c6a75ec5a5065a19da759c6391d653aee0fd82de9d730b8c13382c49d6f2694216899c9d67187c75947298b7e19043944eb58aee0c42335c26d1b3918fe31f85c50cd53ace17886589d6309b417882aa9d5f030404e4329870614f2137c32904de0c626d0c3291b4123f647a842d11f936061928d809abb18946ae4ead8b322842755c08f00693aa60f185408c5f14ac31787b29d4f1aec3684ea584d60c2a751c71f0be13a860f1854284f705a413d4e9f866e19f2709c26f0c15111670984449d3b076c1194e9b8c6a3a4a74cc37907153a5e39e875a9d2b36dc3394e938b82154a743c3750765396632a861f05f539461eb86549c431ec43e74dff843e0bea6fec6b91bb31c4c0f54d6b840e1aea3e1c5970f8535760f182aa9ab715fc33a4d558b8a18cc3454a35885a34fa3d5c42d0f551f3623284c88f870e0c29c441f8b0a107a3dec375076d1eee3308e508f7319b46fe47b784b23a1a3dac66d1ab514fe296853e8f5f18b46ae47ad80b235aa3d5c5b11aa91e763228d7e8cd719ac3ce47a38cde39623cdc04d14691e6610f8e208f2f00f46ff42b3827a0aca3c2c6631bb114e6294853881ff00ec07f454b8a56152a0eac03d03a9075e01e81d683a700f40e94387807e0e1a1c2c03f07090e2601f8388813300e404c409b8072026a04ec0390139044e0268112822301340884115809a0452087c04d021d029602580a4814f012c05340ab809602aa0f6c04f03d907be02781ee83d7013c0f541038076040a0ecc03d03b107c602781f0820300ec080439d80a20e721cfc051073d0e6e028839a874301441d046858cc61a122a6c52b0a991e063e187848d7f1f3435f46ab8f461aaa3a1c7a30e851c463d187108e0b1e8c38246c98f461b22369c7a30da51d763d1875c8e971e8c3a547498f6e1e5a3a0c7b70e811c3e3db870e8dcb1edc37246db8f6e1b6a39ec7b70e911c7e39e871e8eab1e043aa45798f5a15e23c3c7ad0f551c763dc871c8eff1ee43c347358e6a1dfa3bac7350ee91df639a879a8edb1cd43b6475f8e6a1d7a3a7c7350e9d1dde3be87988e331df438c47138efa1c4a383c77d0e0d1aa63de86a88e7f1ef439f46ef8f7a1bba352c7bb0d491c2e3dd87768d831eec38545f18f6a17c235fc7af0be1019e36080668d731afc03346b78d72019a356c6b700cd005e35680168d571aac00b46a98d52005a3b7c7cf0f861dbc2634ddb8cc6376a184c66706110c4633383108617199c185430f8cce0c3a344c6630d11131e33284c68a7714a429d453d8a5214f2700c0591c0137ee3378dfa8d2319ac3484de38cd6378a6d4c0431b51369602c8da49b8716cc6e14d698cda35a20aac66d02a936863378da083fb015c0fe43b780b20eda1ddc05907750ed602c83b4876701641d943b980b20ee2347c66b0d1d1a36335868c8d1719ac34546938cd61a4a6abc66b1aad133633684cc899719b4265431b8cde0c6a264c66d0991133e33684ce8cf319a433c41cd8a6607322adc52f0ab5048602a81208213010c08445418a5a15022a1c52d0a85156629785588aaf14bc2ab45558a5e15522a9c52f0aa5079602281e48717011c1c54391808e0e421c7c047071d0c4e3378312862b19bc18a43178cde0c5a18cc66f0631151629685448cf719a433d46778cd219da33ac6690ce93a063308e809cef011473b4e918b36394a747c59f1cc537263368dc8871b011c1c64d65808e3592352c6a5002d3a361db853106f6182a745c60b01f63a22234c46708d200d2721c131007e390a744c587012a37126afccc91a120d9c67947598cc616cc20886891abe1d62743c0d301b2092c6c782349d0b17dc2fe86549cab14bc0fd8e549d07187429685410cae087473e4e818cca198c55b47298a5e1ca273fc3e3085a) (ReplayFast.packedGroup 6 0x361c184508d867a15a4315862721172564844ce5514d93b9e81585529d7b1a7475e45698ad215ac7734e07843e381a2abc5c10aad421e24a8120a10b1ec439082c2a1070b442478120a103081c29b81d5838a075283fc39b20fb003c053507b89661272768c5c708410e1607281311da100262cf85dc800700fc3a086bb00120e12000c0010006054a353c6f500161a9a83cc47b1fe141de1fe8eeca0eb15ec1195073808e03640428027071d41c631b84a4a0df05140a48190a0db09c401a506b86ea3fba834c0d308a5386e09d8e1aa0cf1a5c6f14e138cde384a6ccc5c50d1505966eb8d9902c705940b18dc4a0cb17e42ff8658988714c429786050bfa126c61cc3d50769306e6218c1b047e30e2831c61b0cf141863eb86869e7b1f3c6b78ea49a97163c79e4d458b223cda63ecc7d1a96101c6a2505f82a61bb436b4efb81c63bea82ec1970999404e1e38373080a404a782c1251e09416e36f876d0961416635d86d10149415e3688fec81f30ecc80483b681ef03e407b505587f641460449050a0a7022c77b50518172026a827c4c302a537666ec86e8a09b0dcc812504b880a4092824c509098613fa823c1c503d5411601f83c71bcd3b6e04680bb024e3b6c77784ed1f95410e011801b028a0f74042504187ae021281fc519037140160469004a07b192c32880ec82af055c04d503b87aa10641d950399bce1dac25750378dc61b6476850359bce1bec0dc50338b921142818c517037140be1ed838a9fff0f740a480dd20211d0e212839e822711e41b981130e860e223b3c1491ffd12b62568ef90ecd3dae7b581b8a05b0224052502b86ea0f4c1c5502987b612fa3bdc0bf0816142426180a70ef6140a813c08b013540560969014a04b0f041cd4fcb824e39140884efb824a3bec7e5502385a2408610c82faa03f02e41fb840b1dd94076044901b8172029a80cc59b0bb5405e1eb83b2a02b038c7f85013890a0e6a789c0511e25404600d80230109006600c802101090a8e15182970c15403e1e0840508853bfe7128efe858f0ff404d429580f201ec163829505f540361ee80dd08a5402e14b81e4854b042414c82a50c1540262df85549dfb04b477e50078816029a802c407014d1af601d86bca0070dcc2a4839ca00302241fb809a9fff010406a80849ffb105c20d858a9e130f7428d845a9c773bbc0a9805d0de61b2404d45c38b861a4a530c62b067e0b8c7048dba93d70ccc78446c59c761b1453084e109c627aa71dce3b0d893fee24181109ff3039414380fe9fef049c0738e45021d390609884770957040472084aa9b1701f46c54ff5840207140eb4ef3824a3bca002c74b1bce00141cd4ff387ba10647b884931e1a0ee27f8c1b91b4604027f7c3d907153fb604680a49fd70d7c1ac8ba49fd33fa45d2836717793fa61b1836517453f9e0498dc49fcb0bc47bd4fe380aa015c7744fe1816202527efce891fbb02c46e24fdb82b63ee60ae8dc496f73ee45bd8bbd05122c8a7ecc0bb16213a7e2d285f71d3d3f5e5868fd5833a2f727e9c2391dc208da7e8c5cb16d93f3e142812f01fd3f360928fcb81c6043a7e4c5fd0c0e06740cc82de9f8f08fc5864fb78a6e2df27d9cfb317de0f1c6004e5b9f6e396c5c44fc58512074a7e1c045008208e27e0c0c11f7f022c04c4ee18a5a14cc7704fbd819602f45884fbb8512241a7dccfb9164a0a0c58e4fb9850a0a1c5be4fb7841a081c5bb47078e0e07627dac03f007a2e027d9c3cf07962fa27d8c1c51c293ebe06080c915e13bfe36c8efe9f5b00ec01f8b289f570a847bd4fa98b961c625c6cb8d1766080c5cf4b8d8422081c5c64fa78dce0442593cb2708f22f727d2c0c101163e8e04c815782ae06e2222c40508893dee29685331ef53e8620c83b49f3f14dc5b44f9d824e04423a1c7430dcd3e6e028804d16893e6609e8f978bfa181424f45139f2e144c5b74f978a2e14545fe4f9596d211e45b74f9396be15245b54f9187b20e3a7c7c55d1821098613085da9f1b0aec59b45138a262db27bbc0431eed3e2e2fe8607069a0b6a7c4cb8916620a1c5e34f7f87b23dfa7c3c52d0a5e29e4540855d14f90c2e3e78d6f06153e160cc82da9f072f1c1b38bb29f032dec29b8bc09eff036422d4f7d81b2114a70ec5fd0bee3872728c5fd0bee39427bdc21d03c9302e30b853705192a2e33f8a2d15152fde5ba8bc906ce2eda5a5cbf71816120c5a54f7984b6176a7bbc0eb012237127bac5c51aad3aa63128ea8937713e427789ba937326e427989c09b4f369c2554f73839609fa7b8c13f092604827b7c375071d3db624b84990c153dae37b86d901fd3da610c81fc8aa3154432a4da9827236a27b3c2170ab13d9631a85529ec7015402981b089a318242684f61829a118c2634f5f8c5636ea7aec02f03c93af630d8ebc9eb716d42ec4f598da61bca2f1ce950d0117862f1857b0bc13d5e29587ae89a3133c1f884d09ccf18a47334f558b4608da7a9c17106353d4639987d71b753d3e19f8dba9e9b047c24e4f4b9b7615c41844f498ae60c1c3d84ea39dbe099c7514d739ae60e4a7a3c3991b8613f43e98757081d3d16136860a9e8718041554f4183c6168c11947818f021e9a79fc273020a0ab279ec55d0a713cee2ff865a9e7318e41788d589e6f184c19186729e6b36fc3404ea98b46))) (q (ReplayFast.packedGroup 6 0x18c44a7490182c2132c30481bf21ca429c0d590951b5206240c5822b213243823d7c5ed061215e413485ad120114f60b081bf21ca1ebc19c90a7212a14f487047af8642361c0b081bf21ca42ac0aa87910bda139441a89e714020cc4754908314361ebc50f50ef8b7e154a6aec3311ab943b6139860a88e31844330845f08e117b62b985ed061143ae8688ec111bd437627290dca1c342540b081bf005e055485181ad035602b487081210a46020422a50e98c72187c178865aa1cf14dc1c350e58082010c0c450e3879e40d2870c4bd0966048286fc3391bf53cee2fc8f3aa1b7436c0b3869921bb136c50550db89ca059a86cc16109991ebe2ae87aea1af0dfc6ba4b27964e2f8a86ac3472145434e2fd86010cb543160b3869909ca136c862434386861f02862ca0b1ed62682861c353218542e6171828e8ab7015c02c855a8e231c4437350b5818e1c627b5c32b1ed505a60b4826e86930d243e0508d8b8a1a4a7b5c16921713b260538e279c5e06e20abc08b0182055a6d1cec9021d2b5607280fe8f5303940968f6a8f1b368c0dc430f8eb61d041c341678d421a640b3830e8d7f16b42e744718a564312187c69f15ad059e34f8167216e1a64869892f063e09a430c8a251c4e2adc23886bf15aa42343e18f6d0f0615c42d68d87061e295c0a690aa8d7f42dc34c90d30f1a2b442d1861d0d7d1e3618f82690c322354469908d0f861e0c3c6877f1b0e1c7c3d490b506b60a3484a81cf219b09dc84c50b5863e09a42c98ec1061205342b885cd085e295c855c3eb099911c634c892f1c4e2adc34c847115ab2b442d1861d0d321afe46a88d30a82077484a44718d32263c17190b721a60cec512831f04d21864333852915aa1f0c3c1878d1b0e1c7c760828f029a11c40aa86bf0c622a7256ac8d511a6157456a86350b8215540fb90949c4f1a64713508d8aba42aa842c3eb1bbd3db630a8593216a1f0a0b3c69f02cd14f60fa8ebc82cf1a6451288d511a642dc86984d9156e3aa45688167067642120b3c3310c3e2354469816705c23cfc758907882cf2354469853d04ae09647238167153a3db4842c98f213a42527b6c66704d642120b3c66d0c3e18dc23281550f9a127c0b390930936161c1398f6ca10b185429488d511a6117c842453d8706185419890cd0a793ac61f883ef04e600d40ed82aa8f17187c758475583ea425229ec66d0b2608dc119908d012e073c52b853d085e0f8c3c5875507fd43361988f4115a2185446a88d30afe1f3454e845f219a0bc483c50cd86623d04568852911aa234c333898f04d6421631890cd2109434e34f89da9d770d3475d4db9869a36e2868c33b1d491e860d681ab015a1e82865c34d2195433e232860aa19b079c8479094a197047c0d5427984f200d2846c5c707d6423261fc5ad219530f661f83f51879432e21785cca1931e042e650c7869a428a862c62d0f65430e0b08deea11f09c484750c18afe08e285fc045008208c26abc5c5069f0d3c6ab50bd8e720da285dc5930b1e286267fc1db047133de67f847319ed37862d68de0a173132c3048318a16f057c1958d07868e0c5a676c637093d33066838ced06ca3302643c47b190d42d63c085cea16718d42aa50b183be00d21bbc377071542be0a28108a15b157456a50ab9e1a2b52854c38314493cae0fd8f2a9d77190c75d508da11a1322853c05500a606ba54ccab1153213dc5284e1180ae3842852c15f062d199633284610f61428e05a81aca143057c13a454f8f22153a6efc5c71bbd427e19f8f5e8bbf167c2ef4f438be63d0a84ec26d03b6426284dc62b1ac2361c6dd85711bd942660fa81cca12f1654307853aa12b424c0b684cb099a11b41f88034a12711ac1f784c8a10706fc0b084cd0996420c30481f7211f076c0e6508d8c0a162a843c15f04dd420e1f783f102da00d4082818aa0f341e430484c8a0f3133426485f908d60aac0ed816c8d1b1a64319868ca0ef0c8433987bf1b0e0cf43158ded0ae23a52839c7bf0ae2423a836c59f0b153a5674a8dba8d2b198c34a45b78b2216da806c12d20f112b609884ac854b050c152400580a200127f8c12d1fe11c561e287149e6314bc7984e8d80b23a326b3c62b1acd3f2e05c90769db7039c76d4f4981ce3f2a3bdc08d0ef5044e1e181129e8f142c80a49bb824e06e24dcc9bb137117a62d98f468aeb15d47a4456d8ada17a27afc5ab1ebd402e09f9082a00f0f648394e1b80aa386a7fcc12f1ff1401605f9004a00702fc80350018796400a7fdc12b1ff53f4e05f90009f8b08047e242618b3e0982776c0b91dd93c9e1038f268f5f16c43d74f6f827e421a7abc21d20153d4628e900c83a708040e94f218afa3f4a787c1431e413af61788f0e9d4316c47ab479b824a1e6a1e9c3d31edd0e361ed838c9d0f18947504e8387a63a1a6d2c3d31b4936362e380b5049d359e1a08f510f951a562958d671b9d09ce139906c8b6f3a547af453f8a7e29bc2c989ec8a7f14fc4d68ebd1b1914fe2c6886310c24254482831f04d21a5419b8a710b2a29ac84686970a7d12ae09884aa8a7f16dc319861d203214fc32b8e8304c639ea34ac6951b1b424c5384695a12a2414134831f13da165c5358d8d0d2a423284ac9ed0b2e3aa453550938b3227b2846d08d14e5419e3199066a12306f40dd8084a11f) (q (ReplayFast.packedGroup 6 0x2eda20ec5fd0b02161c30286070c0614bc2fb841c945317f42c085870c0a181c301852f0bee3a7c20ec6570cb646b435184bb0a363a34264841d145246746074a2982ce28a252fc55d1ed928a652f8a2909ee29a28d7c1a51d1146b62fe85f72357195c32d84b30d45466e049919aa35317f4303823f047a0b628d3c0e91d113fa67f48b6516c60d845b04f8b8b020d347c5819904993f465b98fd116c146962fe85f70cad468e29685310721468674f8ad7144613945404fe781e23f9a8cfc6a3233b059c7c3519b8b0207cc1254e0d87ba38328ccc29f05f5465e63d840d1a8546366a78d49080e3202838c05900aa1194838463d8c7a11948c6463b80de01ac25f45bd8b7a18ec2ad519587ae0f7420e51939bbe46248a643b387ae3dc42498031076546468c884f309f22a828c8ca8d09de2a1a8c7c62b067e397a8c6c05500b212928c5c84f109a00d2764c0891d9144961fd840b1dd941f60958eeea0830d941af8d149d6b0164820406780ce1aec3a786d120fa0e72188c4f908c6449475a83110f9e15c4344518987aa0eda2d8c62d0b6143b630f866d0b0e0fc4876453d8cda14f4267518788be18a42b64f5f8c4e1a222a0c46b08da15fc2a04f4b823e3aea2bcc5290af11dc629485950ee239c2772c0a1046136ce30790768d071a0c6d985e71dc936ce6dd85e50d051f561a08f5e8ee7164433947318faa1cc4135862b1e95188e2ce86228d631ac43ea87730e6645ea2d8c5b11b6546160488034a19f19b48675113867a41ce2b4911320e619ca8c1c61f008a010c1574a3f945a28fa2a0c3f10a8146060278fb08bdf17bc26349b7864226da320ccf90a6e33521d8c5bf076219040cf84268f5b35fc6d783d70f5945fe27289489d2b0c8419e8e94a2fb0cfc3c2517b867a3b5a6dbcdb70d0d3b5e34386850ae23b5a6f1c1bf21451a6e34d8de2a2f318ac344517789f6376a2a7c10b03ce153c24551758b561a1a8b9c14d098d45162ae8d3a9e9b037c22a4e198aba45126fac62b1ab1356e20e89d587ae0eda4e5c6370cb5270e6fa86569363167c70c499b9362266c7a689cb13aa1a7c6ad84d9138545c61f5914c9ab7356c4ea516f8b3a45b634e915ea2d7362c8a751698bfe45960b08ee2a11b0d4c319908c9e9b26c426f899a874b099c30c87b081b7047c32285c7016a0d340d780db22ca07cc8b38f4d093e0e94304824d0f320b6a8b3c149010a0f5c1ee841ea2cb0d346c640db816a171c06d824ca2c318ac7a749d593aa45844d851639ac2427a8b0c4e513353ec61008fb09e371b943878f1aa2bf186c33a515d8ca2123c305515b9a02321423c8cf8a2b30d7c6854d0782be341a8abc19d0495455607186bca2a30c848a8515384b60cc47a051519ade1abc6f6856b0ce50ca630a8328a1cf0f2c873511b8c52446a761c6151d8542ee31e868e8f8718543e1500b8b2242ea7abc0f5201507260e48f56940f136c2728a069ab705846ad514f87ba114a8a4c081229116862d08544a29b02d40b7514b89be28928a4c07908a9451e2d684370b9945162d485cca28702347775141824a3b1a89fc16103513b1e0718ec6a23f096c74e4de18b263782320c641223d44f612d824aa2771c8c2b9513984b6002275acd6f1b963ad27bcc59f0b763de289bc4370ba144d621d85930ba144ce21b8a20a1af435c1ff4eb59d6a131a476c43b11d944c627a8ddaa25f0154896c053035144862e39120a2570f4435d51299b76373c2d98a4ea24f16ec12d8248a24b1ccc3eb87310d62118c27c86890ade131a891c5bb0495448605a824aa23f0ec4252511d8b6613ec3444d5b899613342fc8d5aa23716cc27e86889ab309ac1a08d58a23319042da83a90aa5445e1ca840ea22b057405881ac8c4b04e409045418c4a1502889c5691d294436011910ca223167c2ed510f8b6a40622dbc5ab0b6d443603581089aeb16ac2d98a428ec735d48158e928a9f153c3b1510b82c242aa852c13d02413d4e19790a489a305c42688f5288af115c73351098b56399a877c64321dd188e31183350ced441e05a81aea20b167c11a51038b3e08da2bcc58f0af144061c883dea1ff284c522842f158523ee47d88f29aff19142328d7e84f302f47f6427784ee09e287ec16102a943ee05d81b8861b0cf418650f987de0fc47e1803491f7246c21788fa9d9b3b3427f50f788f6349a2a0c5450a8143d66b18dce9dcf16d47734d85869a3612773cee71ae943ae05a824691cb43ac4728325139d43ce230856d8cc615b26acc56920ed17b63338d6f0bd91cb62d585911d2917c61a68d588ae71cb42b9456d8ada17c43d987330ae71f447a5456d8ae615b2878c6650f9d43ae190831f123943966908d1708f23222870c15b01f541b62dd906ca1b717e425250c5893e127423383b48bdb17b43d8439387b20e4a6d1c0e3024a368a858c32f0689041e136810705de0ab284cc3db0725151602380450a8915068588540a10706cc0c34a1f8c7a286e2e2890186a61a4a0b3c6a102cd1d5626585ff0c1206fc872834d1ec61d5416c47af83ea092238fc14302110c1e38f87c882cf059c183869909ca288a29ec5870c150c1e0b386110b22431419086730f7e361c3e287c70d32198486d8161099a132c0aa90ab07c2117429e8901067217b43d7834d21d60c1c3d984e51402) (ReplayFast.packedGroup 6 0x153400c80af11891536541887f0a9923162978d8f0b02113c17a835706ca2c9c125819d118921e62f586a107933a1400cc653029600242f580af0bfa16042be852f0a6614c42ec85db1cb2087c06f81fd2022006473180351d6a2334091cba10a922fea004cc110ca630442f5812300121a8403b806f155621e2091c581043e08645d9812317ae0d941ab8b7322ae2f92091c5eb181a2fbc2be821f043a08d409181851661048e10c8b9f009e087c5d981ff079200fc2e4858102621c64893824b018e06745b9400997de30341e4803f0bd61724057852f0a6607f45cf804f15562b04004831d02460bec8cc8281053a2cc45c4813108f23ec443d80b70109048e02783c9007e0b84057852d0a5e048c0a38143027a2dcc5988b4d08f229e453e8963150607a415f90b51561002629780af0a6607f4560857d17ae3f0c0048143166211e45418163136d002600482fa95831604029913c801315f47e18581010a098c0048ee904652aae60887b78d3a17ae3db8e9f1ef60a0415085eb17de2cc460886a30ca6141460683c9026211e482d81028bd71edc74f8f7b053a01142978aab233e17ac5ec83211b4e15744668163133517ae296852f0bd52aae2968e9f15563e1c567838314452aae8cf8bf08f6f1edc74f86a30ca646745f78c0d08e621fc43d8a83084229a426e89f6918b3e5458d487d98222fc429b8b8a8f6f1edc29780af0a66087c0fe85870a5a14c46088bf117162e8429b8acb0a922fec7288e0f1bbe0ed2406ca9516e51ede05785fd0b0214b42be852f0a6230445f88b8b176e14dc4628acf1596172c7428c05029639643db8d971742092c2a48fa117f5113e5e98bcd08f22c9217ad1b7175d058e3038162842b0cec40640af842a02bc2fb869d0afa19d216ccaed07f62fa210ac87d1556085416c80af0c0e0bd417881791582113c7c2822717ae0c64192832111d5113e0378041089e1532560c2f105e6050c05785810afa2b042ee80d920220422560c2f100820b8412880d7158239ea17ace7515560854057852d05e60bd48038f85044e39827c2c5810afa177273acaab042a0b6405785810afa2cc45f78e61044e176c32986a1181a11e47238a729cc32aac020821505b22f5c192832105e205962c085870c0e15f447587eb02c92aae05782151fca15f47304a29853a08da47ccb5516ae0d9c5a8421594522aac10a8fe30c0e17dc73a82af1f0a01042108f8b125e246426e88f89f170b6410a8a29155639d47c44f85842a2aac7c1c57d046939d67f4857d030a08d271fd0dd13ed387630286070afa14cc2988235030a027c0be8ebe9617027c11c4a5191a620cc272887a945302bc12d8f8a8a972c0458483631615085610a80451fc602bc2c0857d0bba3b841118a50842b24a410a854a925317f42fb865a8a9702bc16c8b730bfa17dc32b85d71f050b6605785fd0b0e181429785f710fa38fc32b86a11cea387449484c90a95085602283dd1fc617f430380dd0292021410a8a2905b124a605785f70bfa196c49480451fc63e141988a509f0b0f742fe86070a5a071c16c82dd1cca066c7c949298bfa17dc05786570bae14b42998f8503ca071c2fe860705ba0b640d980451fc63fa41158f8f12513e162fe85f7015e195c2eb86071f0a0cc41564f8f8bfa181c16e8fe30a6614c48cd80f100693e160d982a71fd13ba6022857d046e078406c80849c3b02bc2fe85f71c7e195c73a85d71f1602bc2fe85f71c7e195c73a85d71c3a196c1c68f81152a0d9c73ccb790a6e2ea273ac5810afa02bc12d85dc9ccb14bc2988493076d392e5bb85371729391e27084e313ed173655e852d118a173271fc57d15563f9471f8041046938fe2be80af0b022aac2ed86a110fa15342c08e388a9b10842a64e1d8afa02bc2c08aab0bb621f429686a1157a138453c4e0f8a5a232446280df043e17f430386030a5e17dc1ea8e0f1c0e3e647464da78a5a232446285810b0e181c2be832102ca274a560c5fd0c0e14b43f588c91cea0c9419c8ab19cca39c2555c25b015d058e0b1831890fb02bc2fe85810afa17dc46a88d310fa17642ed8e790cae387406f8e4a85b717f430382db04763ba254acf9f16b92946178825b0c0e17dc1568fe91f0a3cfc525c17f02e63a22514c19b05b924a608d91ae90fb02bc35088d311aa21e621086c48bd742b456843df8a5a14bc1ef45cd89ae1084555454d8a9a135c71f454d954a138c505454b9582135c55844218a6614c48d843df924a157449441d18b5216b452840af94520bd47f282f105e63e3c28282e1234217f42fb80af0842195434f81670b1e16042be852f1f0e2a0c43d887f121a21f453e887917123034192860f1e2216a40e887c70f8a1e243c887870e3a14e42e685cf06fe0f24214825104a608d42f5854d0a96079c1ca824b07be033404245eb8bd618b414781311b4d108632991b3182102be17985fd0b02161c30386030a5a14bc2fb88c511922b2c53c81671d0a12ec2598e471d1a2a545fd8399149611340578420851b09a4191828c9f1f3e3c74f86a2a36f2c8423c8ba8a36b15f42fb81830cf93e3e8d0852d0a5e46d455e8f8f158146d65148c111d0a14b48d98e9f15a213847c351b39fca2e2c29b838d17e146c60b68dc89f0b17f4303819d1f0946b67c18b729edb06147444c0f8b96)))) (q (q (ReplayFast.packedGroup 6 0x1c943be8b690f6e2c3405c8aed05061c5a3ddc2bb056e2d0c0cd8bdc85071df45b4870917020174102828306aa0bac5ee82bb03362d0a3dbc77d16d21c943848b8100ba081411f8bdd056e0d541758bcd050e0604594477d86ba02ec7e38bdc8e131c245d48749818e030c1b08b6915da1c5e0c18bcc8e13088c1128bcd15da0d8c1aa80b91fae2da22d4c3671751159e044852f0a62400c80d8be90802103461c8be68a973a345f3444581c22d6c07280e716522d0c02182e780aa3a2210ac0bb018e2c1a0b1c57d161502be0218a4a80132cf40748b208007000c19c85811c22000c0b18445042a0ce41738e9f001202bc2c0852f067623ac4ed832505c62ef42a58249049a2e8c6c7835f1c3a06645b1444580060ce43038dac87bf01441df80cb07ea1112173ce9f00060ce405785810a5e0f7c6c782e70491152e29689d31d3e276c30785950a5e266c128825b13b215742d485cf1b821dca1efc0090c0e17dc157918300060ce405785810a96015c18383df0499152e00486070bee0abc8c1800306721604127805307bf04147ee41639d3e058c173c25b05cd058e057852f131214b44c2800300121c5c0b1855d131a0f7c34e898e87bf02bc004800302c61c5c3f583de82c72f1c1ad8bb2800702bc00181630bee14b44c280090bfa19641c68bf1129e0e0c4b1441d96460d9c5904163815e000c29789890a5a26140b1855d131a1a744c786a107bf25f405787fb0ffa0f7a0b1c0af0006058c74f898e82c702bc001852d130a16543078163063a39c43e38789212e14e40e7841d015e14b44c280090c0e17dc7c487bb11bd1076057818515ee0ff44a74163815e000c3fd87fd17ae0c840b1893a87bf135c21089748007000c38b43078a5e14cc10b81fc82cb24345b140039d3e0b9c35080031d3e096c351400382ca00242c086071c720c1c3f3800317ca0f7c125819d23590f7e05780090a5e363c8d6819b1c390b9e004841c8007059474f83070a9602bc30380090fce0f7c3a48a790ace000c2c08e3905ce2efc3db818116c5159e00485fd0bee23247da40038c0e00243f383df14f202bc3a487170bfa14b42fb856700062e8c109865b071a39e45d483cb233e231c2e486a11d9e06dc55e4567801217f42fb865b071a06042968cb3101a2d845ae8b69118e0f2c0ec87090e021df435b82530acd0f7e38b83df125a1a84723891e8fcf460c3f3400386ce031c1088009000624bc5e083cb14f21fa41ef871894f3002405786070bee1d24157492f8bfa17dc464c38d0cb5000e2fe80090bee196c1c685811c7200245e083cb030a05ec2108ae916ae437404582c707fa000c36347b78012049c0968b3f164603a40d081a500863db23a4c5811c721814303852f0a6614c43a4454b9d3e0c1c49788d30b0238e40b280af0c0a181c29785330a62152c3a4cd8f054e092c12480b1034a068c75f454b82ca3a7c183892f11a6160471c80090c0e17dc157818502f604147ef43079d3e0594183854b0656276a2a5c7b70bfa00242fb83070cb6099c0b2831d05c62efc2a58e710f8a1c74605838d1781152e296854a8e2f00248d24093808614cc298809301d600d2183c7b700120b8c5e4800905c62e8c74f88c90bfa17dc351865b0b920b8c74f816504ce0c74004852d071a2f0453c8619060e42a4568430787960844171826722a21ce41b580c704aa1c5c3a483070acd29e65418a79060f39c41838c0a919300243db81bf17ee1fae350919c8f6f0b8c0048bc68a970d1c4e9416582ca2f2c3f588c9168200245de87b70342066c0d28b591fd22d942a5808d047602ec5c880a50da21c0c53e8ee103a62df253ec6070bee460c15582ad044a469a464c009177a02bc2be852f0a660aec5c88d9b03f91fae00482e317791ede02a80570f6d0596004852d11920594011806b1cee1fac0848b7a82cb232474f816511a624bc18f816313b505961928164936f2cec5a6854916892326057852f0bee002430382ab1b1e1604464805304963a7c12d841c919323240048607230617dc79f8dc50b0e249604f8fe0921b3e345af48c98012181c8c185f7055a03ac7dc47b796820aec5c847938102020c17d45cd8b9a2fca2f5c12316d5173660085491731048e5af854916e500660918c108013468c00c800907930a747bd4009803217ac05785810a5a15f400488c907921e4c10f85db0d3a1a842e68ad087930f24329852d001229e44db856588e611ec596444f87960f445f54009879200240578aab1c96006449287930f6e113c2a483c50bd617242b24793828646622b2c52f015e2aac7258e5b14fa194c2b2890d0f262e0436081c503d924962978009015e2aac72587b7089e15242be85eb0b02087c2ed8a7d02ce01b434e8924955714bc2998f68936f2ca423b8bea8f6f17ac1e486a107921edc02c89258d8a108445c8e4711a521e61da8be6889f2f9c29b8b82803317f42fb80190caa113c7d58878847315f411c4879889e17ac34e88790afa08e40bc88cd9b921b122a6c2fb043e08ca227c5eb0d3a006400486070a5a17dc2a682b1119a113c492890d17022ca4144892f02cb1f9c1908164921b14dc486492595a20c94492490d970e11e458e48cd8a5a2a0c53c890d064a3edc5e6454d8bd6096c2a648c595da2bcc23c8ada8a9b17ac34e804510f2) (q (ReplayFast.packedGroup 6 0x2f04097809d01fe1b5c37685810b0e14bc29881e5015e2e5418382db089e46a4586811f069e02340a98bed232628b20f2c1f116b603940488bc1025e027407f86dd0d922ea40f288c715d907965d480911782060c1b08bcc813b07c45ad80911782027409780fd007617f430286070c0614b429785330a6217dc143828517022f3402282ad03ca39dc0e3822b1752020c5f78b9515da030c0278fbf0d8e1aec78987b717ce3e8474541f1812203f430385f7050607c4157829d1e4107c60f88b690506024407e857d055a05dc11b429d83e21af2141c1f102ea2da20f8c09117820d741b38bdd175208ec0578b94813b084c5f7409197e202445d4809d16d2031c096828300762fbc10881f116861edc6f3876b0ca62fac23b8515096107c60f886d91e0a11dc14e471784223c4a04ec717013a161c302857d0bee05dc33e84c90d8a113e2908bf081231c5c0f886d9089e2bb40208091044a05f45c08bcd051205d45b4812d01fe03840718dc500aa2d0a227c1f11c4a1f9c227890d1619113e227871703e21b640ca8b69025a03fc071819f16851f9e38b80c101722da40ca8b0c889f1c5c1408f7b17020a245e6844f01821af60bb8b68889f07c471280990016113c3298bf0889f0a047bd8b8117de08341418beb089e04c423b86bc8e2f1c5c3f38b6903e22d6c072809d0db216042c380ff026204945f58b4307ba3d4473280b5084d1c5e0f88e2516b61c5c57688c70ff62ea2463c0c31f7d1fee3f38b690502051c5ad871715da07c4712821f05f63efc05c8b0d047a3f223f3cb5b0e2e2bb40f88e251f811c5e5ad80e5050607c436c871716d204b407f82811ef62e043fd88c70fcd1fee04e852f0a620ef40308bef0f6e0f143fd8be70dce0ed4369840108323b545864283809e0a0c5558b948e2f232438b80e503e21b6407f828105123dec5c048c9828e027406c804103e21c04098812517d62d0c1ee8d971c362e5410e88eb17011f9e5ad80e503e21b645b4812d01fe0a047bd8b8105122f343f3822717511f9e01d8b69025a031c35d86f917da06e42878bf1053b194c5f5409d83e21c0401d829d172a013c3dd88c91752080c04e8b69025a2fa4384c7e71f661c6204ec1f10e020a745ca87bb0db2389404e8aed02ea2d6c8da8dc9070a1c24362409d812e0b6404e490d81120262464c90d161a2324576808903e21c0414e8b950f76389404c48c9921a2c340f88701053a2e543dd804f1f6600ec1128b81040223240be8b5b011a060c5b4812d20b123261128b81053a2e540f88701119124360f88701053a2e543dd86d900a624b45c0890d16d204b44978041011e37140708227179a24ee14480fe925f0a745ca81f10e021eec496890d16d2389457682d91d5d24b602981f11c4a01147bd822505022bb477f8fbf024a2d6c7f38b42921b07c4380829d172a2e0447588c915da07c4380829d172a1eec712817716b60b6481348eb830623267e28bcc8f772fa406580c501922ea45768b69030608945e68fc517010a767d98be9053a032c05f8ba9047a2c3214ec29d15560b445a1812505060ad401d8de70dce3f3214ec7bb0dce1b4c14e8ba9047a2c348168aed044a2e04463c20d17dd0a7655582cd17ba14b41048b81038e0a741ab8bcc83e31b8c0f887bb8f762aaa0f8c1f116861b8c3cd87e917d91fee5a1852f0a620ef45f783c517ce0edc3a4c47d0f35152e1de85fd0c0e180c29785f717d60f0c7cb854a83e307c45ee88c917521d2457688eb1f8d1d2636781f117ba23245d48749077a087c09e87fb05f62e54027870d007608945c081c5040207b45f7854917ce0f5c1ea8beb17d204c446386b691d71b3c43cc0b920591d2643c821f027a0154042819b034a01045b48b0d15da1d2481648798a5e14c403e80d101be035c5868be915da4074200840710f123260f88bdd0b0209440d2824a83e30ce42c081f104911f9e2e58bee83e30ce42fe858103e21a4c00141f197e2087c19c813d0ff62e54027870d007614bc3f38bef05f6194c1038beb02621adc4638be9119236845f3854903e2237e1a0899a919314bc29883d51b1a0ed2463c6070bee03240628b6915da08946c847fb8ff62e523fec0c903711fee3fd820717dd1fee15a870d1fca411c5c047e988fa14bc2988481090a2fac4ea8be68f770b4415a8fcd16851c9602782070d6d0a0e027804d172a0b445a140af8e4a0a0c099812916d22d0c02a80e9033202ba141c2830f761fa4102804f0ff6089457680390d6e1ab471286c103d6003404c47fb809e2e047da81c51bf91eee3f4872500860814027858705760adc5a18bdd00aa03a46e287bb034a068404a8b69161a2d6c11281330e923fb47da8ea68fd308145f887e716860aec3f38b4300ca01841de8bef1f66113c1e280df0bae146c5f384590802106458680a91e361b423a4c0bb1f8d1c963a48b6905c20ab439282bb16862ca45c081c50bee04bc7d68205009e17f414187e70d5a1b040f68bef0a922f9c3f487eb87ae196a3f4c52f0a620edc732847d17d62fb428790388fcf2fbc3dbc3bd089e0f143bece6517cd1d2617082ad0f761c92156c6070bee088c1568ee08e4b2ca409782051702071414381eb0d821c94175470997d6147c5f84283840a1c245c081c50e922ea43be828316d21b043dd81ea8507) (ReplayFast.packedGroup 6 0x89c5ea8b91179e26365178549154d075e02e805f0a5a03fc36b86dd0dda1c147fa81d716a62e740068a2f02a51aa6004808f12fa014c0208dc501c208f4112805d169a2e7c5c4827916621aa407f86dd0e0a074a354cb31044a2e24144822717ad053e003803f0a5a14bc0e285370d52053c5534215842a04424c4c373073525f6004808f00a601046e286050c0e042c07d823f12fa0384004823d00a6017405b8f9d021e11f40488989057e0aec5ef8bbf1ff6087c0a18e0d17c526260708b93172e0ae47fd8b8f1736087c821497d801208fc0c28053047a089402f86e90e2625f44c48b9306b22e424c4c2250082017c05b82bf05762dfc5df81c5043e050c0f6808517ca0f542a48bde92fb1c4c4be835916fe411c5c9497d9722411c5be48c99bb2043a10ac6e70e960e6a004c0c7042a23240648bad0012014c020808f1b8a038402e800712fa11ec5908f7716aa2624200841917622eac28584c3090a3b340884989818e03245d6800712fa11cc5d783dd08f62c84464821500a63ddc004852f0a620ed45d88bab0c0a161c2678b55021617f428584c3090a1294542851b176d25f606382151192002408580530082023c6e285870c0a181c2be85f712fa2e9c0d18b5501f6133c5d884c3030a041433e8ba512060c94533497d9fd625f40c28b2092fb042c302860701fa4382004c0530082023c6e285fd0c0a181c2fb8009167a024c5aa853d176225f477e86d70dda130c077811b034a255c19d8ba692fb014c020808f1b8a002423d800692770844109820d12762e8a4bac3c11bcd258e1e28de6929f2e341128e5a927715f45bc8a291ef524be3f583f91f3524b600681ea921b16042978533043207f46cb82cd01be38da475cae31f562ba213cc05504f1232606380c115cd1fee09a812716911fae028804f172d1fa67138fec8fcf03247ec47bb867a266a3dbc23f16cd1df65b38b5d047a2d7c0708b1b0c0a181c59b80fb057e05f47918b650dae24ea384c34100051a5620084f51515159e577840d15e9152e0929154888b130c2428eee87f30b445554007a346001a1f9c5950c1e3742173cc11181e301216cca2b151502765a5809d08fe12045a2409d97ea12145a4409380aa03c42274007800e2ca404e8b5b012605cc5b4409397da02745ad8093161a001c59480bb02f22bb4044856701333bc404c409d813a082c173877d01262c345f684c305b218142c3814d099e02340038b290b0214bc5f484232006102c3bd86cf13ba28e42d786ef035a06141fc83f301de0ce45e683030d290b665768093029a1114586808d17da130c2b38f5902a5024e5f6854b17d2024c064870881270b645a187e900a6001c594809316b6082c2828f490e131df45b442d98a962fa40298007165202741058505008603a46e28bed010e023c57682d9018a026c365875f201e2f9c1eb8e648a97027410582e78a362fc204ec20b0a0a2fac3be8b69026a1edc3dd8b5b013a2d0c2a580e70e120444375876d095d02760038b2905ce010c02a80e91b8a023c586877d16d202ec3dd8b5b041614145f5813503721bd43668ed508021edc5f68c43081a0272173c7bb0efa2da40038b2900862bb406087e7168603a4173800716521df45b48aed01821f9c5a180e90086014c7ee47e78f762d6c3db877d16d22fac10585050e123d223ddcbeb0efa2da409a820b0a0a001c59480af02f22c3457680bb01123e8a3dbc77d0a46082a3bec1bf04151c2623e848301391b2628281b88d7b03047a4460381ce04422d4c0531d550a762eb8f1e84f303a46e2420b9d3e07c62c3860509921b120f2c50b137502be0298092813b2f9c048c52f0a624622003c00701222f0407e820f04162ea41568b80800f02745f48091178204bc0038b4301c6079457681f101fe1b74057870501961eec5d48b9505b60c1a0f8c09117820a1c1428b8104562f320f2c0071686038c026809d17d202445e0812f01fa00ec06280af01fe0a1c5c082ad0e122ea2057c04d01222f04097803b0dba3ecc6f34007813a2fa40488bc1025e00ec02a81e503e21b740578007161a012c35b8e2504f22e041438ff901fe2d6c070829d089f14cc2988041230909e604e8be9015e0794003827916190a7657682d920a109e604880fd055a2ea40258bc1025e00ec7d48bee800f02745f480af03e21b740f2805501222f04097803b0a5a09e45d48007170201147f38b5b01ca03fc1408285038e2f345ca8bef04561c945768e25118d001e0f886dd013a2fa405781e501222f04097803b050e03fc00380111c2909e60488bc101fa0ab45c08ff9033e2d6a057c0911782032c05f8ba9161a02bc13c41f1813a2fa438281f1019602fc3dd8ba9161a09e611e8b9483e302745f481e501222f04097803b0bfa17dc6f3805117ce1fac01d809d17d207940488bc1025e379c0288be7000e14bc29883b71cca11f45f58bed0a1a39020f2c3bd079a0f043be8bea813b02445e0812f01fa181c2fb81f116b6039404e8281055e03fc15686d717521b340f282791619079604880fd0c0e17dc04e82af055a2ea45e0836706b63f545b4409d81222f040f28b690b5207945b4809117820a7404e8b0c853b0d7411f8bdc813b07945b481f116b603940488bc1025e027407f86d70d9a0a0e05d8fec83cb07c45ad80e50122))) (q (q (ReplayFast.packedGroup 6 0x1df202dc00900b62d845b78b1b017a032c0718b0116da04745b584830125016e00b85870c0a181c0ba91b5099e03ec055805f015e2c4c241805a815f11f405f80bd175a2ebc04884831755017e03080af00b602f47cb805e80b72c1c587805b1f7902be30280610bfa0e54250805f017a2bec0718093162502ae02085330a6216a2049c061000e11e4256405f800e0dfc5d78b2105ea038c2558a5d09ae296200bc017018602ac0578f970122017c5d58b3d175e120c049800680bf02bc055805f1d0a17f42eb8e9f14361a8a057c0ab002e030c05c80c500122db45888bad047a2e645fe8b470bfa16043028607033a2f8416f8195057e2ffc24f869306361204499833d000502ae2c380ab1bbe02ac00b80c501862eb405c8b11047a2e64029800916da2d1c02f80b70bfa160430286070a5e17dc057807707ae1734089819d1fb62f8416f853d057e194c5ff84a50d1628b44b74113802e03140618bad01722c4411e8b99168e001c296852f17860b6c15d897f12920e0c4ae40af847a2e640298149168e001c296852f0a620ed40578e07010a2f0c16d821b05762e1460085cd0a6e25fa057cbf3168e17f430286070bee286c0ca8bff094a000c29e84850d2a20ea055c05f002e030c05c83dd015602bc583811d0292044a057c0170172017c0558215023a2c5c1ee8059012214bc29883b5162a2bf41cf82db16120c1c58282bb015e11f402e8fdb20a62bfa057c0070a5a011405787f4873f11f40a4805d016e001c2c0852d043e381c6cf804515f635b45818ec70a6e0a0445988a305f613bc1a780028713001c1bf85371c963e0415d8b38842b05241ee81138bfa181425284be815f14dc58140ab802e030c05c800916022d8408e8009047a17ac5b98b6b00a62cdc1ee80b7000e0dfc2fe86050a5a14bc5b884a5090a2a4c4458a951c0e086c15681451c19017e00b80c30172031400480070a5e017c05780ab0a3a024459b8b0116c22dac5b8823d090a0ff42f589fc8157031400480aa815f02ac2fe86050a3a2c0408e84a481572db428f8c0480bf17f4302849f002e030c05c800700be02ac003852f16262ebc11e809d1da60ff44fe40ab813a024e1fe847313d1017e00b80c5001202440df8b6c80b73e5c0484017802e2bbc05b85fd0b02161c302852f0a62016c24f83d7076a02d456c8423017a017c573408f811a02aa02fcaf90bae3c2202dc5870a5e14c40488ddf0775005e56e85fd0c0a0e5400b8adb01c62bd4252805b090a001c1b9839500122b842fe85810c0a181c2fb814f0ace2b640ce81950d2614f434a800280b7121456d80e3000e0dcc0048ae106fe053c2028af10a3a2314779401795ba023c003837315ba005c57880bf15b202bc56f80e715ea10140a7401780122b84021800706e62b7402e8061002e2b6405e8ae715ee05cc56f80e702221b8c37386eb0e7e1d2c3b6839f0a922b9402b8307042e3a2416d8fff05c22bcc47584af0a6e439c26f8388802f0024570800706e60e5456e85fd0c0a181c2fb80af15be039c0a7840115ea129429e80071ea2130c579847314b100260308007018202ec004805f1f5e2b6411e8af715ca047457783730a92005c56e805b15be039c049839f084a3e72049c11d15de023e2428af480b7001c08e8aef06e602bc56d8af5090a1d0c3cd40178182017c0048faf15ee02ec56c823d15ca0474577854900b6014c7f3801680b7001c296852f008a22f429b8ae2802f005c021827900be030405d80b115b1005e060805f15be002405d8ad9047a2b947d78af7023a2bbc2a48053000e17f42c086070a5a14bc841822315c614dc00b88bd047e3714575831b1336046c349870912fd005e02f80c1001202ec56c823d15ca2b8c0e280071f5e2bdc56d80e5023a2bbc2a4837300b6018401f8087002e1aac3a786f320020e7c0a984f715e9017e064805f00121f9c1138bd1047e0d645f0405f8012089405d80070bfa17dc0478b17160614dc049821500be015c183823b056a044c1fc865a82272c4c58781b3000e2bf40898afb1eee069a02fc0bb011e024c587800700122c5c1128b030a6e018402f8b050a92158c3ca87012101085605d808f01262c3c0038009162e14b41128b030a6e010405b852f07ba085457e81d7160a152445f8e0705b62c2415d897e842b0f7410a80070176023c0498b0f06e6002458b852d044a2c0c29b804100c202dc2fe852f00aa04fc0428217160a1524524844f1efa115434d874d162a000c27e839e889f018402f87770ac5085604780930b02161c21341d780ae0c1c70382da829f017403082148127001c00480bb011e2c5c1128b030a6e02441ea81d7162a0164003852d1ada053c0498e6515fe2c4c261847314c5053e0d981a902b6113a08ec41903ad023e08e80530082023c0ad8dc4823b014c020808f1b8a002411e822500b617f4303852f12fa02d411f87a30d52075c0a7811d14362ddc5c18b7f000615243dd414f81c2001c2c386050a5e2cd459c8b3b168a26dc0e283731e4e266c267814f0e19075e29785311871047600386a90a6e023c05a800900a601046e2823d0bfa1814303852d0a5e17dc13c811d0a7a286c048800303ae2cbc58f898d1655075e04785fd1436000c30385f70c0a14f4003853700a601046e280e1047a14b429781d70512) (ReplayFast.packedGroup 6 0xcfc6de87d10e46463c0f385548037186c33482350c6a170429780730036007403a80771e1a154c17d8e7d0cb61a7c25f848d0c160c6c13f4235846a05bc4654235846a0bd60b787e4846b08d417a831f02de202a17ac235089e189c7478041024618540b788cf1016163c2ae833d04d215b42b9877f08de14e211ace8f024601040398075046a0bec18d8043008e233c3fc855d05c6321c6874235889e048c020807300e201d403b801f1bd61f4c3c490b1119e15743e1882c83af37ac41341658b3a457a091c045008e059409187de82cb0bd4243816502de230a0b2c44f00e601c403a80771e221efc6b0909f09561fd2020c165008221cc0eb8e5d0fba184c03a807300e201dc00f844f1d1e21b42d585910bc6189c19341d79cba1f7418e8323068a2012020c07500e601c403b8165003e113c020804503ae204c2cb8e8f0b4a0c6c11a886d100a09442d5833d0d0e1f4c3c385cf0aba0c9a0ebc1d710c90cce0f38e6e82e301342a5416582ca0114023812310c905963f9817106660594402433386360c1c43987dd064a39c20b2c44f00820114747886d0b56163c6d9887302ca1694199831d046a1f741288a6082e3113c3df8d61095a1fcc8be8861073e13d4279883710b20fac232872b02e20ec440288690682373a256c7bf1ac2113c3f9862b1e9e113c2d385ab0b6616bc436883710d239bc350844b0bb217842bf823d084512ae00f8f0d1bd622f2250c5291c61121e74788c088f316342ca85910a8a2302227d08d14a20ed630d8d7a865b0e6424343279e1a21a218dc32d02c90c1e1938d7c8133022405c809920590bd60228047024718742a1401f9aae048c04282f510f60c6c17a8123010a0ed400f885d09f2216200fc01f060d0ed618d80b505ea0d340918085023e36140d78161037e0e7e42e84ef10c10c6e17a8123010a0c6c7838123010a007c1cf8daf1e1a0ed21cfc31b05ea048c042883709fa216218dc2f5024602146ab887a85eb048c042801f1aae0bd4227831b1e1a0ed46d7839f10aa22e427688ae873f0e7c44d84f5107d0c6e259831a889f0bd408f834d016a06bc0df82f5016a36141a6811f035e048c0428d57089e11e425087cd0956137c26c889a89572084277881a894320cc26f88b888f315fc1f5916d08f220cc26c88ae88f311e440d84e5115511e627784d91041113e22d8ddf0afe05dc7e1439f89de13ec421431b8c8a047c24f90c50c123aea17ac123010a0bd440b801f1aae20cc27c84fd1036203c183d1711e1a0eda17ac123010a007c17a830706360fac786919286370c6c0eb84e511210c6e0eb8d5706361394469431b83ae13f42728850860f355c183831b115e220427e883e86370c6c27c84f710a90c6e1cf8894860f3c3400f91930afe18742a242f5869a048c042801f1aae3c341db82f506360c1c2e380b5049a094422784f309f2226c45088a51cd216bc52f88a6889f136444043078636355c09180851e1a0bd41838881073f13ec41d431b82460214786801f076e45c4183888707063a3c44588871076011c22a888d085e4512183cd570246021478682f50082011c27e8849108e0e0c747884d08aa157469d83fb18910bd600f83b70086010444a84d9115e45c442a84f1117206fc0b081888563191430f826d219d075e31085a082df0cdc0b2c5a51f85048e6ab805300b2048c0eb885702de0d340b241d780b2355c091805700a601541a681af1b6a225c27881bf1175059602b80530b0a093a091c05300aa048c0b2834d035e3d8c0eb883d09f2058442041d789ea13f40df888482cb016402b80550c8a1294304834d05bd048e02b80530b8e044e1a6824e815f020c04083870a6a3d74084405f81a6017a049c16b04fa375a02fc3d50832115202dc0bf2089005e00480070c0a181c29685f7002e016c59b817f02ea060c58c80fb168211ec0558afd017a2cf45a682251672364429b8fba80b7005c00480070b0e1814303857d0bee016c0bf8179030a2d4433e84cf16ca0c6402f809316da02fc1fa8b0101560414057899f06021eda057cb65064a23c426d88ee8127002400b805b02fe017c0bc8b5101262c0404680af00120174048847d1dee2dc2057c01700b605fc004817916a2017c0498b01011a01745b5844516e1024e2968225000e0dfc0bf880d0c0e05e40c2831916ca15f42fb867d0a5e08f4055811d0bd604144cd892106462b2202fc01700b600240bf8607030a15f42fb867d0bfa14b42978b61017a032c5808b6d015604740828b6b00be024c7d581c705ba0594091917f130d024e2be823280bf15f411985fd0c0e14b42978fab038e0b740b285eb12b9016e00b80410012001c02d817502fa2c6c23d805f16c202f458080531fb5017e0048b651636005c003837f0c0e14b42fb822516ba0ac4049405b80b6005c004800706fe181430380fb0156017c58080bf017a2db45b083dd044a203405b80170082075c0048b1b000e14b423d88671df6381c0b2405f85ea005a02dc01700b6017c057811305eb46d43028587099e08560df86c48227002402e800716de2c6c580847901c602fc0808b6d0dae3e5c04886e11ff62daa057c52d044a001c1bf85f70012181c0ba817d16de2c6c5ae8b65056211e4049c289101a241a02fc017044a002402e86050c0e02ac07d8175047e)) (q (ReplayFast.packedGroup 6 0xbae15d82ea8553086c10f82a88883187c17b865a8873110421f843913bd218631c88609233014c066808492270ae46d149118a2e33f2487ccef197a0d7467a490d86ca333a483c2511abe0d941b08cc48397072c6c78d9291d704f416881208f1b012c62e4103825a1e3408148e180a2258a469c0f1024122062d18e5290f7220443d48cf827e12fa3a4c6e10e9212fa334c5050cda19a436242d785ae3dba36ac407200a1b54345429b8c3e0a6c30548cb99ba080c67748c9859e4292033c04b080e0f0403348c5827e1eea461c7bb1d25230615f800c895b0f0420284ac917b22f41fd83f5189522f669e83fd18a922ee8c6840b080a31da0b8c47b02e122e61ec845a8ab718d42ad48b38a5a168c2c548af8c5213cc34247e580a61f92455c213007604bc78943c781b20f64229430f878e0c3c22148a7877e0dcc2038fd3073a1d3e3a786ca914b038c7ce48a3829212fa2b3c269063e184c2b3478f8bd2172c3c748a18b8242ca44dc3eb22e23b8c1bd91928397072c0fe4897999a0ff461a489591ae09ac4704891937e13ac4e444b1879a12c2446c55d141d222e22684490109221e2bf857b00a601642134881910213bc279890e9103245427c891090f7247c48c84eb122521ce30a853a86370c6c75b89cc86370c6c4cc8437132121b631b865490d3067c0c347598c560b0a355c0a30eb10b6651682d90d562a92433c613064637d2432c4630915218630f82f10cad21762e38d8290b309a418f83088fbb0fbc3ee43159e7a1f5213ec07905f505ae13e816b0629215630c8269230d21468c9834d0e9a07d46c644a184d21282426c4f309f22a8a089c1fb0225212619e8dbb1ae23b02423c21f043a08c2421c0e31f9d20fe09583c3090612ba41dc33f1ac645f22c6c3230b1920de0738152906714b430e860a905b09b4155400d84063c6c36880a5001600344644829828a40a2413c2b90229208620580a8822716fc05a8112903718d430e86568c370f5420c90688ab7186c6d58f5b0ab61954183c3dd060d205e2d78f5e8e77045439d901c87db027c0ae83ec9027191c238480f81b21152405c3d908a920268a48522900b087417d47ff8d423de23fcc6a10b3e395a3fbc6151a951fd619f911a852300f401d82e304ce186414847f387c6164c21783fe8f1f3a843c78dc28fdf1a646aa447181da42ba15ec76108be11c415e848a8fdb16942b047e9864a0c84470401b803624323f3c01b1fb509e600d82788fcb006c70647df80363f9a210c01b08411f7600d90ec8fb7006c84847bb80363ad206dc01b01b51ede00d916684ef006c13b44d1803613423dac01b1d611e8600d87a08f63006c84a427b803609ea3d1c01b20f11e6600d8e1a84e7006c13947958036381a0b6c01b02d90eae00d83aa8efb006c7654469803611a23bbc01b1cf51dc600d8e228eab006c3cc474d8036374a3a1c01b1b891cfe00d87b48e63006c6cb4035803600d2042c01b01091cae2d8878f22351c56294861704ce1ec2386cdb70ee51c26094810e8e0318dc8ae450d80a214320ebc3cd03ad079606081e48cc319843b843118c520c4235cc03d23011aae2828a3e88df0e3423743b1885e0ec202dc04b00b51aa62ca8db2851b184c146469b86821cc234ac5850aa903fe09280fe8d2703947e7468b877e2622091c3d7024519f61009046820f187c08346798c3e384a311c61f1e7d0aae30f82aa8beb17d42fb85f90be60a92310c61f1b21178e2bf90f88b37166c77345cd82c21d522d4c33f2135169e10387148b43400c2888e2681ff038c07f450d819225d2256c12501c612142568fa683af14340eb459799920d74684458d8d5e35bc1348f370ad60c222b3c6292225158e1f58ed08ac3186c33e45538aa6135c70f455390be1384456454b9176138443f4545993a101c65042af8c3e0aba29ec4851e9114e605d87e8895b1b4c3a5907e8957082482342998432050c14c82fa891b00e406286b8890f08741508f5d1e1d11e601c80b90d590de61ed864b07160de4152446f828a0f6c25f864b207a0a94233838a85e70bcc76e40f78c92193c07b429d87ba0a72227c0c1204d0ede1e383cf1a690ec61f185ad081d0e7e1cf8ccb06b633121cfc36722b10ca601e8ec4864f04ac088431b887610bc4d142f580360bd2183c01b13850bd6703865684ff06040bd81a6846b166c16941d7826212042578e490f3505be00d80551c9d048e2498f7100620eda023c2b91f9901167b883b3083203c40d640438c361a7c33c40419c5a06e201bc59d0c361a7433b401b8082113c0218037008a011c00d82811cba3a3c743830702de39b409187f9119e230c405862b213e16ac2c7826b0fa61f443eb87890f0e1c8c3598331217e0aa4416825105c20ca43e185d106de0b0c1628561087e049c8c0412380360c1c7478e5d0c3e0104227861108f2048c40490770fed048e00d844f1cba0c1c73680471d0e010409187bf1ac2427c3f687f506420cc40218045217e0aa412882e11561048e308877309ca0c843ff40778d3a188a03ac0b5035101ce31583211ab101c670486868037048c00d859500821854227807300e201d403b84e50fb60c9433987bf1ac23a3c414909f0fde007c78681d6803b16ac2e7401b85ea08d4747801b119e007478687f8803b18d42e0844f0c56) (ReplayFast.packedGroup 6 0x22fe027804d1675225e037806908b52036003837f0a5a2d8c59b880d112e22fc5af48cb91962d8c0948b369197049c0998b3e88b31164465439d87820e7474b8446918302f44604b25807600fc6464a4799fa33ec6348cf90daa32a247ec22f0b151df624e80590ef917ce2f985f9093d23ee2058ed4914f0c6c19e85a4897312e425b80848c5b0cfc3158e3322c116d64ac833f14e515ee74f857a8b4b291c592450d8a1a23ea2bdc5a50af6229c2c5450d8a0a143447e427d80f609f2196c62d0659156e34e85b50ab52da60518e7e96cf10b4899453b8b1e14ea22bc46308ad28c65b384fb09f228c25b3ca3b09fa2a1a1d6c3e70f1d097e32190ef20120eb412f4b658c520cf45b2911a8bdf13ec2f74b6596ae1f3a57ac52b15e917be1f385ee96bb38a471a43a78b7e0e9c7b24935827a3cba358c33f126917be35885ef06152d4e21491168d2b2d4c74d41f983f21a522a7c62d1d7a153c79c4b5b8b7e42ca3e0c3390f812d666908c970902348a5abc45f09412146089885096ab09ac89d875895ef184457b4b539d062202250c61909411a1e318826b0f65177e2dd825b0bbd0c2e19e830b0d0d2d460d682b303512d362cb8d1496970b646914b498b520b8c78b4b478b02024421345898afe16142ec45838b0616242114b458c02195a5a1c5f90bfe195a515ca2b19e91166102820f19b501e6040807908b12d064c984e3136905663768158967b0f641bb4b398afe16142ee4b35965621dc59584df106116762ce867a965f16e480c8f90965b18e44864b2b89c2138c40a4b298b223ab258bc0e520be2b524e1cb17198e270c65f4b27a08233cc1ac8cf49623175c3514b0d8172295641b8f591da91c2615c8708937311fc1e184ae912326e44484a47948e2952486c61f1e891ee611487b88ee7391c8a58a828bdb0aac7a186090fba133a22bc5ab08ae131a13dc7ed04f51286134831f0bd910be33384a084f71b1413d8b0d162210bc36244b18c221dca217c6a302c242ac2178b211992348409a84511a3a0f34064903100821be43b48b2508a2347418d8d211aea0cf43148dbb0f9e1abc258861109ca1dcc508442f951e2b1c5228a331b861f4c3c38d23148a2b0c50984511bc210bc4864b25948e2b12586cb110d462c320eec1dd04692c8e1a6897a96430c844d684e513312bbe17c8aee963f434c1554b1d8422379a58bcb1706ae0d5465a4b1799820d8465c4b1196221b1258ac66d1ba92c463d8802f02c2132c0c58b110212050c79d4b118b3e447a586cb0d16212c4e31281a885bb18e416e476f87ce1dbc88e4b1199a614546a84b0d8a0e142c6684b0b8176389c76a4b09a2a629aa583cb0709c2138c4f94b079442137c53f4a55944610b452a4b05800e0ff41fa8af09607273419e8ac49603327c652854919252bfe6a48d530a92339a57ec3dd0bb92bee00383cb077e2fe22f8c6450be12ae655c8383142122d643188b507062092399c73320c12be60298059083d097e0fc803484bb097412f808495ef184c4824af58cc6189c7108dea95e716ec056824c95df0bdc04244d1a0e21342576c2e310752bae08f834d1e7122fe15d89468033006445f4ae9880a169a573d0511de221e2068c05301a12b9619b8ae295bf26644e084d91359291e56f8a47086e279a571d0fd0d892b865708ccf0a16353a570c5090a2e334a56fc43b148d2b7671588a495b714440dc4ad18dea1bdc3708e251dea0442386c0e71f39168606485a0871b16ac3864379871a0de2413c12d15a1156e2ce855a904302fc4104479824e209a100c04b08f1075610081d4853b146c14e47df80a61f7a56cc59321ad0f7e01f83de8f430d343d047a386621e8a568c0c11d911ed630f87b4948f291c2178a14945728ac69549078aa6241a567ce9920561292565c5f321b52b2667a8c95057233ba487c1a1073f0e7c4874837811a20da3fec5170ff92b066a78f151a0514ee864853a803b36f46df801c957b14c429785870b02356a558cc3d07f60ff46864a4b9496311c1fa8c5094970fec1fe8d38912f292c44b4aab84b2095c0424aa7817e02e46284a959e6a1742549c63f0c4929461ee8a50917722ec8cb918c951705f417a4a7d817e032c6344a7987ba3d3252fc0c3018a33f2528c0d308a9292e1fd83f5186505c60b88b369493052c25f4a3f9b16274a4c6c6330d1d23b604c8c7a876f0edc81a898d11d928e67179004945f341466d854919f528ae2e58d30801b02f400649218cae03b41524907904a22dc26e889e85eb241c49040d781ae0bd2346c0e5201917162e2868c9453187c14f86569437321423d8cf893fb0afc6d146418c8234124eccde902a5191e31986471b31034606882f493a70f7422d49c98a2e438a4e1c35b196d18960748624937f1084362478d809a1e324c6c3b7131a40d2480c13f11a5191e2e286471201268e10d8f01038e3b724c7c2290b15229e2bf82368af715ec11b43b987ae0ee22f5c0070bd62c045b68b6b114e2b820e8c5ab03a126361e583c51a6526260c48227031523b66a083bf1a751e36028878c8a1b172447d843711d90ede06481b90df21bec35d850d076d25f620685a691b7152446d488d911a28324bac3f51419258e02b82170109257680e8ed5185924ce02b8084924332f4679836319dd247e68184811929))))) (q (q (q (ReplayFast.packedGroup 6 0xdc4f9432f8a2627fc28b869f0a59010e19780428a5b144c6bb89fe8a27145c3f78a01216e265428989410a5a01ca289c517069a144c4fc84db13d110765289149083914b630889e88a2f0ed44ff89fb09c227a2289c81902c21ec40df81ab099a161428b85131b51145e4c487ae8a27206484e87b0896f0cf450542ab84e20aaa238c14d0239115e09580e3206e1e6a213c5990b2a285a210c6110c1e29d220ec2bd03510fe60af90d487d30cf435842ab83b60aaa16fc79d0c12191408f834d222a0b7a1efc12d20690b7e23481f505bd0ede30e85a30ec50b9617282070eb10e2619e831f10a90dfe1f488508007000c47e430d800624d214dc00305350bae0018b2c85cf000c4c742db80062c52165c00312190b260018920857b000c79742b1800611c2157c003102503de00180f6855b000c16542a580060ac2151c003219d0a7600187008533000c836427f800619e213cc0031ff908e600182a28447000c152420b800640f2076c00301d907c6001858a82e3000c30541638b7644e2016c02d00660fbc39f411d89f2115a075cb2f0bc102be190830c8157096c579409d823e17c200dc081003500660948018812b12dc00b409185920a62033c6310579010609a8040809702fc0334049877a02ba00dc0831185006610282ea802f17cc436400993de0fcc4f8400781be0f743ca4003841606fc048800900360a7400480190c0e000c04e82ab044a012c02b809500b22bec003803f0092015400b88cb0d6e1aec37c8e2500a617ac3648b051d5e209428b8af0813b000c00480190096015c04a805915f6001c01f804900aa005c46586b70db244347f1805900ae0154303852d0a5e0ab41578b7b0fb21f843f18389136e2f1c5eb88431661012e001857d0ac2108402586c4812b02541098207171d02565e38205173d012e0488009097a12ec555401b8bfa17dc32b8019801202442fe85f70ca6052c10f804b1f5602541ee80df00360c1c3dd800706fe14b4297887d003102560488653000615f42fb86770b0202540258fab0012161c11c81790f721b1204ac0910ca6001c1bf804b1f5600fc29785330a62141425989d5125e02541788f690c4a396c5ba801702e20eda04ac0910976012c3298009000617f42fb90af221a03ac06b818c8097000c00486070096364c112819080970024048814b1bfe3b840018653068a15f42fb8677000e0dfc2968bd916662e2c43e88e70512248a004c0910012000c3298fe88013000c0b18b74800702740018e9f0155000e2978531012203ec4ea811d00060a74329809d030a088c282817b012a08f472d804b11960b6c004880c809736a431281a51d790026004804b07f102562c3809504f206a20b8c127169d047608e857d22be02ac04e411d813a02440bd81450bfa17dc00184bb01a2089c2c3809504f2195c5148dff069a09fa04ec09101f6027431d8e9f137d0276001809d01220a742c386050d3e13241138189160a1f9c418881509b6207204ec09101f604742978531012203ec4ea80030096088c00385fd0b0215f42fb8505097a12ec04e8afb0bb2195c06f801b043e05bc72d801703e205c458d41f1802e001c01f9035025a049c58c409d8122000c2fe85f70976034407d85270b0e2d1c53c400383e2024400180fb0c76027434e89be813b024407d8003013a362c78481f1812203ec001811d8c7615f48af89be815705ec466409d812202742be85810bba000c74f86470d4502762be85810bba000c8af82e7160e02ac5374003812217f42fb81f10006146c32b81850239000e2be85810bba027404881f102f63724282852f0a6203ec4ea83df0ca61a648d68003157a061449d8427083a3f445188b70884f2f0c5d18bc50b9628c220ec13306ce0fe40288baa87f3001c1bf803f076d0f7e2be85810bba07c40bd8dc922be0b9c0c28b05079327cc5038a2083e302440f8851b0ca614bc29880fb13aa001c1e48b6d16362d8c5b08fd116d62dc465d812f07bd0f2604881f10ca646b4003851b0d4214b4297841d08f60f2458289f313de15744f843c9812207c43298007083a146c04e850502fa1a3447c41f18bfa17dc32b83c91f0614bc298809101f6275429384bb0afa16042ed8587229a203a07dc4b315c902ae003852d1571024604889288097012c11e87ea812302ac7d5809102f605e411c40918122372474f86c48157024407d80ab03e245bc44b87e682c72edc1b28bd881f702440038513015603ec582856513d903ee003852d116a10842be817d0ac21b12055cdc90122062c19b86c4813b00245b680cb16c1024649480ab0b0202440d083f90fbe093a048c52301563e5c048809d0fce001c296881910b60e0c44440ab925202ac07d818d053e36a46bc80ab01f604767d58f8281f7148c0558fab0a0a06140b182791f2e024457d912d0a9a04143a140ab9252062429185810316089c0558091023a3e5c1fc824a81573a14350818b044e181430380ab01f60fe42138581034a0922213ce850c0a181c350818b015603ec1fc82270b02092a055c5870a461604055842701b21154037809f0e8515367d581430afa36a42a6857d0ff60b340d3823d04651fee3fd8017129e22fc58747fb8ff62cda587c007007e40d46f38b6f0ed62cea025c05100962c3a59dc4731c792cde5b7812b166d) (q (ReplayFast.packedGroup 6 0x1bc437986db0da61a4c677808f0816103467e8cfb07aa1cc41234045995202340728003037a060c61d80b9224a130c67e81530de21bcc36d86d3070a25746808401229d003e0cd8cf502e632a40cc8c691a0605fc0c08c3b19e6130c05c830101de1bcc3698fec8007000c0078d01026a1452007c003001e32545dd81bf197a04cc0968cef190a03a40228003037e32f40998cef001e32540968c8501d223246d4829f164d011624a8011891e088a001c00f192a14145dd85d91a0204fc0df8cbd000632a46818527033e31a405d90fb0dea1b340d0801111a602a4200840d19f60ee480b864306f60b2c022839e8023003c64a8003195206840df8cbd0bb234046818505033e31a487d86f50d9a02ec7268cfb081a02a2001c1bf197a003c64a85050be6340c2618011161631a40d28cf50126000c0dc86f50dda1c2c077833d0a05024e28281bf197a176468080111616024c6344003997a030461d800f192a06945dd84170836000c5934011880217646808011012712cc0078c950bb234040df85f31a06130c0f781a519ea034c1ee813f00aa1164090802f0f623554049839f0e6228bc2ab896f11be2a6222cc00f192a176468085f301a606941ee80550eee06fc1cf41ef8926405c0188ff2802310042ec8d011a06130c0a681bf197a003c64a850518d206b404690fb081a1bd467d86ed0d82124c1dc83b302a6151c15a82d5059e004466d845903dd17ce0df85268bb306fc25385248a2b06fc65e4501834a2c9a007c1bf001d12d60b98c8488af40ac67c441982e632a2007ccbd024e01342828d030a4a149c007841918d2115c67c803f096a32140a281790fca30ec0ff80c1206a0f2c68244b581c640340608c3b02fa068c5934457883231a4280850508ae12d456e8c848a0311f42428cfb06ea40ea25acb3d024e2eec0dc81e5187605f459390990bb222ca22bc41918d2049c0a281790fca30ec0ff80390182079437d902b19f623846824419824e02ec2c586f50dee1b3471282451876022480e82c7081a0f4e0a78cf8848b049c2c586f50dc202ec0bc8c851e8e1e6c50d8485029f40ac67d400f9952039c65e8d030986003c61d81e501162762007c505197a32a41ee8d03001e130c1228ca9197a042c1e981aa801f130c4078401001e14f452a8cfb083231a2007c0e7024e02ec634805f19f61214222800f029d0f4e68185050896167c6d583b919f614f42ec9110848b340c282847d096a3d243868edb0bca1b8c3758c690dde1cd407784ff0a02100419e8cf5048a0984528429d94be022c04dc3fb1dd6026a0b7c4c3011641f206ccd0101b205e4642829d18d202ec0b7429d833e340c64a848108ad05be680815f01b205e4642847702fa33cc28a81b302060a041448cd50a4a08b433d88e481b3340428a8135036630ec06081b90dea1bdc3668e2501b2340c292816f18d2022480e82c70802103467c845119f60f4c8878da484ab3a0c67d416f8df21da40cf8c95107e186c67d40d99a0204d428a80c103721bdc7128cfd079a41540208c69033e247a022c14b07ba011405b80c1017617943988c3b18d2087466d817902fa067c0d18cd5190a33cc64a8cf5051227f2022c3dd02b6057c0d98bbb0be632540d0819f1a0631a428585f70dea1b3414e8cdb014a02240548c3b081a036467d816f008a07fc15a8254853b23ac1688f73053917de0dc812d164e05ec64245f38296056c08485f1824e3214681850b1e8e06e450d86f50dc22294242906b19f517ae3a486f48bcb032405d8cfd0fca31a22eec24319b5176e64281791875176605d824518d116d62da8a6309ca2aa22dac4dd1c150dde1ec837717760a622caca7d11f5162e28590fa8a8b15146304587850a368a102c205040e34422c0c4b30d4206fc292457d84760bd22b2c4e510bd153606490e28a7f0fec0ab406180c206e2199ce010995095636686c1125a02920efc0e7057e043a0b2c10b1d7101de03b90b7135901de03b816514e101de03b8959211a077c539416582ca27ac4824077a11a0594482807713d61a8c430407780ee29cc34b80771aaa29ca03bc25b02ca241419885bb02ca241412a807712b243a42cf8afc80ef077c03b425584aa14fc03b4255867a01dc1908165120a0b84178825512b229b4315833316a914fe0b289050a7e25640efc6a9051e077c535453f820e43a404e84be851f19c436242558cfe01dc0b2890505e216d41f98b0880ef0594482807714e105962b2908d14e605946bb8a7082cb0594537831f0a9a3c420b2c56502ca29c41408af70b920c7c134853f1e6e1f143df87c90e3a361c359857d12b20cec1718d811d4a3b7c147825506d115f618f828115ee159429f863f14e60cf46e890888acb0a0429f908d14e615941da831f067a29c457b88671ba2422a2b2d08d0ac30ed4351454d867a1efc6b0854c84ab082406382551e063bf2138c6370545077e19081df0f7e3584138908d14e615362d48dcf12b23c3453641df83be09c619e908d14e5077e84683210a7e19c44318a730ce617942f38af70ae61c8c3d8909d03be09c44ac8235039a29bc35181e7062a1d640a682e10a672d0c26545319b0e358419084fb22f512c619084b08a5f164c61f452d8176032420842df896606fc16f451788ca1f746b4425fa1de016412f4335866a) (ReplayFast.packedGroup 6 0x102047c00f197a0a0c36686f5026601fe2c58d02808b050c00082fa80731b3c37786d10db6003c65e8bb9176a321409680e51dfa2b547fc815102a6118418f83a5067642f2007cd03001e3254000807f1a0205240228ca9007231a402980cf0fca1eec0428cfd19f60f6c2428cf920261cf43bc80ea807301fc680800f192a000401c848519f601641eb87da8073028c022807f1a0200e41ee83db07ae291a01cc0010fb601140078c951952039c03f8d010006016467d840d01261b9c01c8cef011e2922049c6d30e964074802868b187633f41448cf8811f003c02c8acb008a32a400181550986210444f88870cea154a022c4b5032a31a40228cfd081629f403f8d010292003c64a80010006049407184ad19f601641eb87bb0ece30ec80e86d10dca044423e8d8a808b065c0ca807f1a02052400080dd07ba011203fc08f195205cc0dd807e811f003c64a848101ce0c9c37186d90dde02e40478c3a80ff065c0ca8c69001e32540008c8501c6075c67e80dd01260116499824680030004007826080030ddc0f68c85008a0004680813700fe32a40cb81a1034632f464a8d0318d2120428780bb03df391445241ed800201fc65481ed01b3036465e41ed80fe1062000c07f195201140008c3b02ea05f417082f48003000402281ed09263254130812903dd098664a807f19520114170819702e605dc5648c850b0e33ca0f7c00103da340c2498c9500fe32a402282e1197a03041c581a318d202242d08cfd05ea05ec2f841ed80063c72098c0fb1e3902e60bf8385190901fe000804500f6020c001807f197a04cc05c8c3b1a0604c430d8cfd0a22055c1fb8456826332f4045800318d2168467e84530802142c58540b9808a01fc65e8133029a00040418d030a16130c05c813108022c2c05a8c688263000c44c889d140607fc0418f7d146e33f4218842b206902e6855833280ff011400780b9192a01fc634819d19ea1c2437186d90dde023c61d818302fe33cc3498c84811f02e40a6808e80ff0114046807f1876340c0078c9500f6020c0019125098633f40f78b0c80ff003c64a8129030605fc6798c85050a2c5c2618d02800333ec03f8ca9000232f4022800f192a039c01c813118761b8c3778d03098607b40ce8cf5030603bc1808cf28263011467d8001197a01fc654800f192a04a4681808b088900e60078c95025204442428d028003000461d80c1007201fc0228133195233ec0ff807b0106000c0988c69059e33f422984011daa1b447898d048263000461d807f1952022c022813319f609840988c9484c301140d982e104c10b3e51c87fc800300046bb82ce80030114099807f195233ec02881ff0106000c26090ab1efa33f448883c101921ff481a86f50dda0002167c0030d8901fe67d804505c20b3c64a8129077201fc5458c3a80ff01141708cfb059e325409483b9197a058403f807b0106000c06083fb19fa17c422d817b006e1b121dccc9502ea06540cb8c3b18d22b24681840d090a1cea1c5c1b306ef0114170839e859f0114170800f121d0b2e028803f077e40d2130c1a5073d01fe64a8d03197a0364022812905c2121403f8c6903460e7a03fc07f0106000c05d858b0bd62b442ed41ed98d202340228c95025204c2047cca90116023a075d04919f61014681404599de011465e81ed04c233f406480eb043a335401e807b010601fc3988cdb009e07fc0018bbb122240d40938135025a32546808c8501d211bc2fa8cf90c82150c4ba426183da020c0018f7d00f6020c001826108b50a7e0bc8ca884c316e4130428980060ddc7bf40eb9a0a000c1e783cb078a33f467c8cfb078e3dfc1ba80ea83db07b468141ef8802114a0f6cd0503da0f2c1e28cf919f60dd4041838a83db07fc677807b010601fc3988cdb009e087466a803d008a32f461d80c103da07bc285903483df32f40018bbb00ca049c09a812d192a340464281a1059e0694074846f1a0632a43128f7118d233e423e8cfb145e0a7c206874f074107b667a8045197a30ec060821d19aa00f403d808300fe1cc466d81c5009e34140ff8003177607b464a8127057e07ac36087130d5a1ba41e883cb1f9a340467c846f190907b60ff807b010601fc398821d19aa336c0e2803d008a32f461d8cf503de31a40018bbb033e32a41448135025a3404642846f01d233e414f86c70e1e07ac0f682b51ee228ba14fcc3b01160304163428983fe01ec041807f0e62087466a8cdb038a00f40228cbd19ea07bc6348d030182341400182890df206e428785111a0233f405a914e8513013c38786bb1e2607ac0f683d119f60ad42a381231a0107be0608cdb009e341404480a50da21c3c0f581ed056a0afc2a38a2f192a048c680813522550116022819502ea31a404c8c3a808b02e40078c9500f6020c03f873119b632a40f781810306321461d81250116340c02284c318d2054c0ce86f119ea1b940ef41ef9952003c64a821d19aa01ec041807f0e62336c67981ef190a0a246d180ff057e1b5c67a86ed033a340c63484c3106d07be0bf88468263111468140b9801e325407380e3096a32a2049cc85077a0f741ec83d51a0233e48ad8cfb02620dcc206847f07363be43a3408f9952413c681400f83360664634800f190a04ec67a81931952340c072808d037a0114679830102a2))) (q (q (ReplayFast.packedGroup 6 0x224c35088d1037e11c40d4414b90ee134c45b4027876a009c4568025166a22da013c027029641c442f414b804e0ed40a58077004a217a0a5c0210a0a01ac02c805300aa01bc43f885b097e13d463e8545102a120c51a402789c2009c2728824804f0ed4010805900a6015401288b1037e06a40a6815f100e009c83d8882804f13f4057402580a601540df913e8047016402a907a8043014c02c841f00460084012802710ae214c0a58845029e21040a886a1231505460298059083e20e40298059083e43f441e86290c2216ac2c88e951ed6200a0a7c05300b2107c26d88388297014c02c841f10a6138441c414380ae014c2a48c67080e338a09ec05900a6351c63f84071a9904de44784a910dd03ae0b3887e81b30bc416e40d38b5a44da049c61f04e605c2048c09101262392048c0b901a60c7c04888f681a702e404988e5019f267c26f89b48173024c47284e30fd1024e18e81bf1e3205840c6818b08da42ac08490af0102149429186a1101d024626f890a80ff1fa447b40618e5e1f4c76b4049841e084c2e7404787ca0472008c0e902423dbc008404586c2000201cc04f1ad5004e1fa86fc801f3cb476a40038dd61b843b686f500c212ba000c003007231a40238cfd0c3600046808013192a340c240800f197a143c0228c3b0182024c67d4047800234041e6800f197a14640228c3b0182004c64a8d0309020102022c04500023404009891e808b0004680800f197a004c64a8127008e1b8437a8045007231a402386e70e96000c144861b19f233ec34584011ef21142023c013192a003c65e879b0e1a0a7c642404599fa032481f4001801e32f40238911001e00e463480010fca05140a58cef073e321401c8c690006068c6548d030c36004c64a800f197a33ec242879b22821b8c14282871c4a33cc0228cd4808f004c64a803918d200040248cfd0fca05140a58c8519de01fc0238fcd19ea0aec2ee407f8026325464280e319de003c65e86e30dc21b6437a8fcf19e601fc0608c3b051205f46548a1b1df901fe0098c95001e26ec65e4049801e32f40098c95024e03240248c8503de004c64a8049190a003c65e80c9007231a403f81a319ea0d74677814b1a06049c001848519f606e41eb85ea80ff340c0098c95009232140078cbd0192000c65487a91fee14f47a48cfb08fa0f5c52482e319dd0126681803918d2003c65e80491952068c0674049828a003c65e8013192a049c001804918761af40ab847d07ee20a467c40498026325401c8c69001e32f400080cd12321eec1ed8cfb19f2121480984250e19004e01c8c69001e32f40008d0300fe321409c80910bca1f9467e85110026033448c87bb077a0f6c67d8cf9080a0dcc1fa830f08861bf4320875b02661d0467782a10091004e01c8c691a06067c654800f034a01fc6428091197a04e400087e519fa144426185e519ea000c5dd8c3b0a7e0fec14e80650266113c0098cef0d8e1b0c365846f0e821bb43af877519f203bc22184e906b20e1c182840908061982048c03918d2340c0cf8ca9001e32f468081350a1e024405c8cfd079a034c61d815700820fdc23f83d281a7340405c8cfd079a024401c8c691a06003c65e850f00fe32140298003008211f4549818504f502e6048803918d2340c0078cbd0a1e01fc642813900a600040698085077a0f5467d847f0081024601c8c691a06003c65e850f00fe321409c80530002000c05b80c9010a33f41ec8cf908e601da03fcd03001e32f400180fd00fe03240608cfd18760a240488d0122b6143c03b4091801e32f4000813f0bc901fe03f803918d2003c65e812d1a06069400081b9073e143c288813d1a021f9467e407f801e32f409680fd007231a4681819f19521bdc37c86d90ed23bf403f8d0122b6143c4dc814e80ff00e4634819f1952003c65e86d91dfa03f4001813f00fe03ec25f83db143501fe0078cbd007214046344039812200e4654800f197a02ec03f81a1192a340c05c817b02fa321461d850b1e8e209c50d8401081a03ec12a40b9801e32f401c8ca900fe068464a8d03048a003c65e8039195201fc68181a1192a049c2c586f71c4a1bd43668091017630ec0c88089224a407416380b919fa103467c83dd19f61244567407f807232a40078cbd00fe033e0bd8b2680ff321403f86f50d9a00e4654800f197a2c9c0be8879187501fe0078cbd025a01fa05cc00302f220a461d8cf901120b1a048c0391952003c06c4039801e00e40a680a3035101161158fc1187500e601c800f197a0a0c36686f51776011405c8d0301d633bc04881371a0204d4067413781d217d47ab82d702e103ae36686f5001e32f4099858a819f143c87d40b9801e053405181ac808b00e40078cbd05061b4436d8c85025a2b541408045073e023e09e9022808b003c65e8283190a04b436886db15aa0a0401c800105aa0acc6778ff919aa071c40d8d8e8073003c65e82830d9e1bbc36886db011a028c0008cdb048e0d4c1a68045190a04b40728ad50a7205440a98281063e33cc01c8c950566340c67784eb0a1e13bc1718d0101f625a201cc00f197a321409686d10db62b5436786ef01ca054418f8efd0c32054c23086e517722ed47e682c100723a8a022c0a3048e0d3466d800f197a0a0c3688703011e33bc02282810542074c66a40938786) (ReplayFast.packedGroup 6 0x295a146c4e104f5074e846828d04b60c1c48d8331076a114435181d2860f096c14690b7139a290c1838b29076a114479b87bf1ac2423435181d3158a2c0c6ba91771b862a84546916101f635fc4bc428d84a2096c85b830716520cd44ef89990b5a0b4c3e387870ba210e44ef84350b5a42dc4cc881f10462c84594828d128a0cec18787390d5e0b4e258827a851b2ca44ef86bf087210d42d690b71332207c4118b211e1a223475485a30a1a18e430e82d31e6e073c3e287c90e3a1acc146830f05c2229c323865a866b03ac183430f86d20db4099804920690c1e85b83b504b611441288a131586273c87f8a451bc2164c33385ad07c61e9c1878c03060e1e7c18e82ff03a60d4c695430fa11a1a8a183c3b5216e273c68e8227060208fc695833d1aaa2b1a0e9d0b7076a096c12881d31a3a2c845098ac3139e2b1c5228de10b560cf43d28d2b1ac2458459141d384b6094418d85a5114e43fc6ba8b2906421a0c68a8221047608fc66f8c6f013202fc62080a5044a1b4466b87030e1e19f453081d2860323b462a42df85d206d41b5424f8b8207ec6618f4b049e0ebc058814a85bb1f046dd42d7a06a04d40938de485ab18dc8d542cf8966148a002c0c9080a0012160c0c913910ace072809b8116031404d429f88da009a14ecf490c590a3e12d834d220a071c8934237898208dc4fb83b521ba2892144c3b5150508de26c823683d707ac389848c846f0ed426e8a82813f027c11b428789de13ec4ef428589aa09ee1438277801242344fb85ab04ee264c13d88ef1e221efc6b09161214224fa13dd08d13ee09dc13d426182c21eb2004c28704c223bc00489e9216e264c2b3828513ed09861308993066a27d413b908d13ed09860b4908713260a144fb8261050f0ed44fa4285a0ce27ca004c009143e27da004c9f3216e00244c9427ba10e264a13bc33d050a1f3c6e789f1050e27cc13b827b13dd0a1e19e82850f9e373c4f8909f05110a16190833d0d5e163473888ef1d5227ba004c28504ee00248b789f480130cf41908008850b0a144f7828713e6156c4fa827b8d5209ea143c28513de0a1c4fa86a905133c3449f42878c6a0cf42e08f0d0aaa24fc0f3862b0faa1f443918e5f13d623ba142c635076d09ee72a893e84ef187413b89f10c6a166a13bc33d1b9e1f3c8b789f50b1a454c4774273869a06fc22580db2146377c0ad81ee84c3098412a84dd09ae01dc19e83210ce209cc05784f9079227a418a8247127d09ce12a84dd067a0c8433884c307920e34754860f13dd098612a84d704bb1ffc03b425584ba0954533425d866e09543f68a6684ab0a3c85b89ab06420984534827312ae097412a890284e742dc4d5826114d21aa44338a631d52240a130c7ef051d097685089ab0ace091c52c4255a10e26ac19e8ea914c60fcc3548a651e1a255a08ac1271c8a0452076c26b0611024e076871e803f007c0494247803e0b7a122c01f0a2d07be00f837e805b007c0164007803e001a0f6c01f0971075e00f8aee8377007c13d41a3803e17b20c2c01f04b905f600f8aaa81af007c06b417b803e222a0b8c01f10a105b600f830682af007c3ee4151803e150206dc01f01b5053e00f87b68297007c13b4143803e178a09ec01f0f6904de00f87a0810b007c3d8406f803e1e8a035c01f02d901a600f83aa80b3007c2344057803e1dda02ac01f0ee1014e00f8754806b007c3a64027803e00d2012c01f0109008e2d58a948043163c70c401f803e00840df912e8043008400fc01f00d201bc22d825b0b7638e2010c0210d3e007c011806900de14940bb867b0b3a015a011c51b00d5008602c80550042008c83d88928047009426d802310b5009602c805520f60094441402182be00940108629029a06fc8538339004e13e423186850f9e372c26383e5106202bc4004027915a159440e402180a6009c029813700421a742a588d4826f014c34c86970041014e6aa805280db337c15d8d0880a735dc02988d480d701a4037916f22be015e443845480a720d4272887e8043225c00fc05900a600840a7801f15f222ec42b401f803e05440108d77120d007e010801f02a235dc09b8830803f0544010813d02860164029814b0ac6164c2d5806b00d2016402b806d00de211421d8ce51a86055c12885d10f4a358484f87f1003e330c6f5884a82af16ac02b80531b2a091c42583391b9e152479941518042014c02c815115f222ec40841518042054401284dd0ac905466bb805900a62be445d88528287050c57c884e829f00846aa414b8042050e0298059117504f601085de826f2cac41280eb89ca01da013c69901d50086010869900a6016420f8027108a0ed459a40278042016402a813d028604dc2788647093a009c4414137804204f40a1814b026e10dc32380591a7e014c63c80550a8a127463e812b0906220c8a18161195d04de035805900a601bc454863d097e04dc63e414b8d2e00820a1c89f004f0584013413d804204f427684f7143e221209ec0210b7a0ed402c814b029e10dc69f84d310d6050c09e414fa0ce234426d886e82972a4445b402786a63d8a010c3b5004e0084260890680430ed4013814b00b20154010907b09ba144a010c3b5004e008407584f707ce014c02a8dc30f9e372c0df8f610351052e01083e700a6015446a814b0046)) (q (ReplayFast.packedGroup 6 0xa44308da9191204b40dc86f50d9a046c0188375007311ec68b403180f2005480b89d504be021c05980a718dd00a609f8079001e33245ed8625120204841d98123191232ac018802901e603d42df863516b61ea44198f31003e071c73540119a32003c66480a5000a348469283c5007204b40088c8910c236a201cc0051a4201e40078cc903721be401c86251202033201ccd2510c236a4644803b115600e468482d119bd0296064805f1a3900160078cc9026a129c03c80151a46029487280a91a320f0c23f89b90eca1dac3a2875d07420e6c1b88fef000a3472054ce830f7a35942a88b5a814b1894046ceb31b5101e65ed8079011a346424c8497015202948728da901d2187c1118658814b348c0078cc900f2348428780a500ed02a605e808d801e332403c8d21026a348c287847d002a0f0c25787650e8a1a2c1cd8d1706e2023423e801500f234841e1800f199204d4691850f095e1d943a283a10ed61d74002c0c9000a111c2af8d2480f3003c6648d230152142c03c40a9823e004203cc00f199202a468e805f0152347409f8015001e332403c84931a32125424780f119562c2c07e8c6e80f3003c664819f18de02ec03c40a988fa124c0548d1881e32f6c01d803d04523222054c015001e332469181d10dea1d14826827920490296052800f0a4d02960078525001e332402f850500f311f408f8079002304fc0078cc917b604cc0968d090022322203cc015001e332469181b90dea1b3438584ff098632ac0cf80a918dd00566918015014a01e42498d19081a31bc06ac19f019901e6007852500f1029603c8505001e332400a8c89025a100469180d5033e31bc05d840d1a323a0c87d8d170dea1b34806800b0149035600a80cd801e062a03cc015191210040078cc91a46035408c80791956061c07280f11a3a0324202840b1fe234646378e83019a439478e88c481e3322402f83c71efa3fc41ee90e480f303542008d23034203c40cf816118de2d2c205863f0d22347403c8120823303540078cc91a4614442878d1d1a420f7446740d5802a10040078cc91a46047c06a85110a1e347469083dd1efa08b44348c6e81ab047c08c800f19920054644812d0076348c03b80d5092608b468c8c6f080a347402f80fd8fca06e40ff86fb11c2349206ac63721ca03546b2865481ab348c68c849b080a119c046cfef1a39017e06080bb1882017c63740159b52187c00a8eb310da189200acda9027210040078d2317b6005468c8405081a347463781a50fca2d341768010802b124c80b83b306f60baa007c1931956348c261800f1a42141c00a8155037e047c0cd896b1a2a42ec5528341062e2702028c17f188100560c98cab001e3484691819918de023400a8050817b40ac68c40519956322407283850986417a00ac19b033231bc09d8d230c4a06fc0bf81bd1882449468e8ae707fa345c1ec88b9004a114c0c281f321d5003e0df829b07ba1e6406e816b032632ac06a8495092611f409d8d230332066c6378d15045a003c64481550986071468a8d191a1207544b18f671a4a337c15b854912dd003e63780dd07ba346407e8015000202f400783c51a49005668c821f0552258c02a8f671a12349466f8e6b056e236a007c03b18de02340ff8051014e003c36880150d7604bc68482191a4a169c66f429b832632ac06a84931a3211f46918d1d0782066463780bf0daa003c13ccd17031f0dc4817416b823e035609d8d23032605ac09081990c7e31bc06a8c891052345c0c78c411f96407c200840d1a3a2d2c68c83dd0665063e0b58193027604840cc80d502fe322206acc6f195603940c780d504f218fc6558b4b005a405c68c80d5011a348c827914f0de634743699004831f03f40c742799e3a053a116cd23080210341d98d1882d703d40c98cab1a4606640cd811b02d631bc68a84cb09860fa43bd82171a3903e61eb864b061a0b44156837b01f108a666b829b1b5108261e88d2483ab0d6c00041c5843a075202fc229016a167c02f8d19038a00041168cd7041203344058a5108a20b2c68b4229838a00040668bdb04f208a468b8d251ef2084402f8a5108a23464165cd210a0a06fc66480c7026a0b2a114cf79101507160668bdb044a08a466b827904b608f4692880b00be337c68b8d19038a420437f8f26857f325c6648d0902660b8c08741df833a065468a8cab057e077c38884aa83ab335c10c8cdf038a013c692808300a6000401e817302fe32ac620808b118e1b1c36187030f2e42040ea82811a2e14d46d48c9701ce1a941b8838e85cf05cc0aa90630d890906120825509ca2aba120c4d909ba29ea02ac21b00a9085e1ee851d1145074e10b805483a3032456d400f881a003a004c25b08a20ed40e9908d0d46074400483b504b6138c56b8a5309ea10b46a7423f8b6613d42084009876a2884270800883a307441da825b051a28944f284f516ce353a0e8c1d1216e0ed426f8b4083a30ed40e887a7048210ec6018c070b2608fc69582e707c61e7c17f83051a3a32c40bb8ae085cf0cf42718a568483138c18341d1887642dc1288de1226a16ac0e889a91e1a08fc4aa833b1a5508fe21d8c09076a094411f82410602089c1738d1d07c20c3c3d3913506420c1a187c43b1806164c33384e3060e1e7c1818cb102ea2b82183c5ab0b5a) (ReplayFast.packedGroup 6 0xcc40d140c78b6617ba061c64505450306170831d06c6270a05ec9c319820d641af8cea8177054426640278b823a6c85983a303ee009a05cc0d30e2e451a059c3f1004d010e0218983016602e2021c04322de260205cc97700861ffc4c04043808642344c24043876a02e4021893711b2260c05e8d448173256c1da898301721efc2589087126d010e021897701660ed44c1404381761f3c35788d91e22010c4c140bba1be02ea05ec7bf017316ac6b080bb06720cf449b80b912da134416e862912c902e66b080bb067a24dc19c8f530172260a05dc5ab1b9e36ec4bf862912ca43f44b691770e52254205cc4dd128d02be0a680ae816713844ad405580aa377a054c211040633a200bc347002d029e26d84dd04f500c60a38804802f005c0ba8316802f005c01880a70a3e057c0c640a7802e00c425e83450462029c0544031802e41bc6ee910300620d1411880a70d4602a60af80050631029e84388048137000c04d8000802f3d5411880a72206005c05980a90a46377401886a305e902ce86983128153065c8698318802f37748818031002e02a432e85210d4502a61188f55014f005c0e48313032e0c6204fc6351b1d005e00b90d3013d029627284dd04a9005e6ee8f55046219bc0e483130632068400b80f71e1e064200bc525002e06ea04fc15f0631026e1b08d12811b0eec880408b8a920e72044c4db04ed01e61c183810e0d01b604a81d680bf199c3434057867e0b9202ac0db03dd01461a08314809f0bf45ae40138c56004a020c34d049d00fe198809e807319c405c4037837e0fe2018c66f0af500a62c88426803701f400d401386822d52008c0db02e1003e32682ae800b17ec5a24003801e00145ac8011001e34840018477191100460028c9700063bcc644400f8016004466480a50a0a001464b80031912038c09281b90dea1b843cd8d23090a40340078d18802306fc005c005192e348c0188cab0022002c68e80031912038c0928013199204047798efb0dae1b7424286cd0dc234641eb80291a121c2415d8d1519be06740e9859518dd00c60018c89000a325c0058d1d0022348c0098cc9032a31bc05f84ad1a320f5c0cb8d1501c604940808efb0dba0ae40148d088027038c06485111fe100460018c8900220f6c01c4011801634740028c970006322407181250022228c23e81110dce00a400991408053001464b80031912049401d804d00a6000469280cb079e2c72009c005192e000c6448125007601346848e6b00aa0004065820f1bce0f3c6924011801634740028c9700063224071812519921ff437a86f70dc21b643cd80ff08fa292415f400b8016000c0c5800b1956001464b8003191204940088d15033a31bc69184c3228611f410b401187ba03740a48025000a325c0018c89024a004400380570e62075c402800119be335c46081df18dd00460028c970006322468489131cd6086c0ea400b8026418c00580111ea1004e005847d000a325c0018c8901c6049408886e10dea332483183dd002631040f28d2280273df4008cd6d0d89002e0058037147d002e6918005192e004468c84850015004610b80031912001464b8cc90a16004402f90148023000c644847b001f40ac68b400b9a46000c6448005192e085c664850b1de62a3c0b084db1509000e001800b000a325c0738029001e004c68b400f801e34740088003000a325c0188d2116b20c9a018c51d1051004e001817f1882022c0148005192e039c01886c30dda004a018c005192e0b1c02e80c3021e04446798b59001e34740018005192e0f7400381d300d900a637186ef000a325c073800302fe3104045801382a6130c691400f800a325c0078cab01ce000c69184c302fe026c6204011800605cc65580111a2e11f40028c9702fe31041fe8d230116039c2618e3a802311f4001801102e632ac009851d1a3a348c01484911a32101482487790e7a063c825402980220f6c0028ace80270b9c0014011800601440028d231a4211f40018c9702e605bc655400f82e6000a005c1731955000e6648d230a163324691800b0006418c5718145000a325c09384bf10520ef41eb83dd1a2e346468e84050025002e001800b1a46001464b84851a3200446648127014a06e437d804d001e40d40028c97009a2f6c69282130652342466b801584163c3a008c03f1a2e41ac293400f9a4a0f2c1e78d1720d63472005c005192e332409380a503721bdc71286f50dc2000c5ed8f49022a3e7465580e1001605e462082c71a2e0de46848479057634542be8cde800700145ac8d211992001464b812700061c346558179188203041048040800b01e4002862500520232002c0311912003c66480291a4204d40088005002a035463790fb0d4e3fc2018c00f014a3322014c011000a01e400a800f199204fc0148625120204846448cab01c204b45858ff118de032406381a51a3a33cc68a80070b2d00a60088005005212ec03b4029802201e40078cc917b600a416880570ca20bc466f8d25016e03e46d4804f040e346464483c500760f7a014c639002200140078cc91a1204cc1b38cf30052187c30e8da9191202940818ff11cd603944d181a1195500a60078cc91a4605b406880d71a3a31bc62080890b4100460078cc90a16348a002c00f1992348c28580051a42003c66480a50022)))) (q (q (ReplayFast.packedGroup 6 0x7c36b8cad010e05620e1c5ff0072187c32a41c187ea34aa0c0c31d030106c66ce80e5001e41920c0c623027a2d0c264417380720c74037c02b0c4604f4037403986420c9401c84dd00cd017e294805e828316cc6f9412f8b1a1f3c1918ed71be21ad2094c577017100e601c88e281eb03d403381290ffe06ea094c4df019d03d603384e509c60972070c1db0109019e13d812f09b6265c885812f01c2136c4cb8067126226440428f1902c217fc07a84cd03f2266a07ac5ff0bf20cbc07a89a11b861f443b084fd025e136c4cb832d094e03c2070c141025d019e03380e12216265a070c089025d019e13d899101c204a44cd80f5134237ac3e987910fa204bc26d899721fa0cbc1cc80670b61038607a80e11341050626d90fd132d038627d899709fa0382094c635025e09ec26d89970b8215540fb808481ef184413d40f5825e355434c827b09c22662078c65b00561952062c66d1e32442c0b085f90bfe11b40d580d710120482058c4e504a9026e0ae825509ca282a00cc267217100560798560801f003c0e08d8a801f06fc00c8015001e18cc2e18008801f05cc00c800f036218946d4886101e21582007c09b002a05cc062823d01ce19b4042908f001d026e00a88a307ae20a40bf8217030222040048487016a4304768401580320604058882902fe085c0b9801501ea026c59c84cd01cd026e2b08533013622f48c88a2281eb17242b080c58a66039a00ac8290ca617840008003002a0d5c5154015917a08c45088669002902c60b98def01cd022e1568a15004f03ac0e34019830220a40ce817f0162095c15181410502085c4518f1d077a0f5c0a7823b04a217240cb819d03360ce407384c120ba02142c480270386081400c80c504f603dc03b401981162b9c43c8ab10da21b3c36687270dde03d40948019106e08041098ca681eb44941fe8c9a811703d46128c291846307c6108509017e102c04540f581ea30dc6298c4d090a25f207ac821017e102c3688a550e4e30bc00c8c2a818b031460b8c15183a304c60c848515d103163c680c503d60cbc27280f4818b317c62c8c6318ba316c0628509080a022e1b9808a83d712146358c7518e63194094821303d508163c68a4b055e31b460d8c6118ce31e4094820503d70aec0f542af954e2b9c6138c3118a2313c2038a5482830504084802f010a039a151d06701610a7e43d82a7063e224212bc0b101ce41742bf858515fa228a058c14102fe02c482e80850afe00bc67f810882a313840a240b18162191c2b040b1833a02c46aa814102fe20a478e80250f76053c1ee88bb05b222f456089e28163067412b814f001102360ff815509aa04ea040c2430162073400f402b810200ac178864f0c9219b404290fd061a423c6d88243227d007e336829f003d014e14785d0805743648468081010a009c2bf83311d39009e0408649212619b4042802b003e05441f5864f05f20bdc79482a3005e194c02982af004e0232157c521055d01fe1da807e842b0ed410a42bd876a0b52120c3b5048102461da809085730ed42da42b7876a44a2027c3b5009d0abe1da8b10855b0ed43b942a9876a43fa153c3b511c90a6e1da884c851f0ed48054285876a3b6213ec3b50cbd09e61da8e8084ef0ed4519425f876a2372127c3b51c5109261da8e04848b0ed455d422d876a20ba114c3b510e9087e1da898684370ed449c4211876a25ca107c3b512cd082e1da89a684130ed447f41ff876a2b0a0f8c3b5154507be1da88e883cb0ed44e341df876a2a220eec3b5155d07561da892a83a70ed44bd41d1876a24720e4c3b5157d071e1da8ac6838b0ed44a941bb876a273a0dcc3b5151d068e1da8a1283430ed4522419f876a293a0c9c3b513b506461da8a9a831f0ed44c54187876a2b320c2c3b514a505c61da8a2482df0ed456b416d876a275a0b5c3b5147905761da8ab682ab0ed45594153876a2b4a0a5c3b5122d051e1da8926828b0ed44f2413b876a288209cc3b5141104d61da894c82670ed447b412f876a267a096c3b51439048e1da882a82330ed45544115876a2862088c3b512c1043e1da8a7682070ed453f4101876a29ea07ec3b514b903e61da890a819f0ed44da4093876a289a047c3b510e1020678c80810c12193c324866d0126058404280cf031208ac0e68219011e2d4412181aa819f0ed40408161099a16140428609028e060c0df80cf069e1a8c0ee828e81d30ed44cc8a1311e6159c50a40cf900a40840e640c3876a033a040d08d076a193c324866d012602043518161037e062a040c1630ba61754040866d03e1020604086a10d2e193c32983eb07de0fc422980dd04fa052c06181ba81031a8434b83b50f261a8c1ec8e910ba6175c04081c701d103de1da877309c628ca07ac3b514662a72040c08101060bec866808481e70bc407883310cd502ce1be846d016503c607882a7020e43a425f825b0b3e16ec57e40f185e20cc441640e9869a0922073c3b50d8903960b984ce81a7034c12980b88183134c1424059869a128c0fa805902ba02c46c240b9886e104420780b920ad02f64e180bd01820d741b38cf081c343f419740d7827e0af202fc45f0c2a017a06ac61915e903462ae87c30f02008203dc08300f61152024c5d1026601242a640238c5213f401140cd8c6e0912065c2f103b6) (q (ReplayFast.packedGroup 6 0x2932040c027003e26f419e8dd11e1a2a5a03ec027003e184433987bf1ac201f404084db048e2a1a040c02709b6370c51d407d804e184406d90a100fa136c31489c51d2a16bc0898aac80fb009c26d8a868053009c2cc806d00f61fbc03f807d21fa0d0c19780291d5226741c488f480fb281c013407b8fde01ec013910b21b901ee0b387ef00fe01f40df81610a4a149c1ee807b026d01fe0df807f0cda442c0b090fd1e3217e42ff808102ce149420e85268103009c30884e5129601cc7b5899c80ff009c26d80270c222ad44b88073216e271203ecab509b2288a036c02709ca284202dc63704fe09bc22e9172804f009c02d400d837e0d340064027a1fa009c02dc1550206136409d402782c201b40c780271aae05ba013c19100b613cc013867f0a0a1584036818f069a34ba02dc06d031e0d340ff8de3004e0644314806d031e06142d984fd0d1202043e987d10f9e1d5c3b08d6f010605b403e834d00fe1054051808703fe06fc0d3805b021621940aa4087832218a40c284fd004e16cc34487d10ec201f46c48102810701b413a818e804f01b419e80268103079c0c8806d031e1cac0fd815280ff01b40c781910aee21640ea826d0206117c245810b01b101f6036818f03220e541cc8cc302a501b6036807d02de0d241a585c5011901f6036834700fe064403e815509f219fc2b0833f1a5d01fe0c8807d02aa13e40368631037e057c01b834704de375c0c281d504ca18042d987f507ce0b8c19f87d30fa21d5c391918f058a079c08581a7014610541ca83990ab2054a03ecf6b00db04ec036819102de01fc0b6807d03aa02040aa84d9020502061a08161221601ac0818185030e446c02f87d080ff13e427e81552216061203ec3410f0a18c41a087cf16ae040a036c7ef03fe040c26f813a80b705840d6405981f2012e0a5804589b204ca018c55d0489009e0c7827502d9003e0dd833d038d0036136809d023e1914251805904320bbc0d784a5093e02b43dd40078002003c622800d063a2c9c66580071a5a34bc0138199032a326465684810256231c70b8602804f0264638400f801a0c745938ccb000e34b400f817f02ea322c6568477070a1b7c3ba8d2f0a0e130c273400d808a342a005cf6b0ffe039a004c43b086e0512003c1bf001203744e9800907ba03740a48731000e01fa004c00921fa0852004c027065e003400786530012052478e88a304f60f6c01880670096002c03c82f1003e013c87b8c8a8097060c0bb804b066203a2025c06704f6012c19e82ac809734ac6458cad188a134c15940319b42428417d4027801a009c329800902923c7445183db0062002c0258da1068a0bea025c2150122007c178824f0382349a013c2ad004d00c60c188bc801b194c325868f00130024329800b01f6362c0048653001603ec0c1864b001a06740a481b300623c7419c82e1004a1eec17d83dd07b622ec1668351117a15644f390f513c100c632982f703ae1eec1ee83db117622f44ef815104f500360068149002f0e9c39484be801b00240ce86530ca2192c00580fb001a04c40a7400d80fa037414a841f0b063a32004c653001a187c140831d033a06f40cd81971aaa005c00781d701060f741ed83d7029e0bc400d81cb164a22ec0188a2d00b62c0402580a90012000202dc01f033d012e0258c8f1906315c05f8a548097450409280ff090a1b746a18c7700b634da018cce71902328c6488d5315fe353c6a48207024a012a00bc00d037a066c036400d8ca600340a4834d1bfe0002006c1bd04a206740a4819b010e003c00b809100620ad41a882cd053e32446408ca319ce0494006403180624084040401784a20c7400b4087833605240ce809503da1cc410e8081863a41d4125407f9b8e0674891407980fe0c7c033406f8b9215846a7406b81763c6201dc2631361007e00f831d1a0d00e614688f280671364033401b8c6a006c32a401f803e0c840528066803f423401c831d003e0d641ab8355006600ec87e806b01c21e2a035c339037e031201dc0330ac2000412c886102c2033401d81d7007a39648b48450807b4214004403b8c4604f46628005036100ce336803b0056188c019403b84b6000200fc01f064203d2019c13d0531007e01c831d003e01bc336861f03020bc40b080cd061a17fc78c401f864200e418e817303020bdc17c82f10066058478c86090bfe11ac01d81db0166249400f403b810200ec72c802502fa3b9201dc1610982421401d85f3063500ee6588c7b01de02643798c550da618841418cce806700e4190817303020bc43368325063a326401e806b1a5a04ac01d81050542088c66c86351d5234c44cd83d100f23da4019839100ce349c29b84e5135d01e669882a119b204148478ce102861ae42a480e5016e34a466581d701920f54695403b9a5a04ac178866d0c3e322c01d80ff01c61b6403c8297047209c431a8d311336363c1e88ce10a921c9469480b70f7a075c69383d500ce390c21e8d2a80f3187c18e8d930c021952035c61f0c963aa41648d310472322c66c80ff041a1b7438281d90a6e35cc693403d809a00e41908181064a0c74232846b00d60a840e18cd9001e40bc0338ea9007a332c6938d31164e049c1068537000e27444d78d2b087e01e2035c46b0bfe18242608d931916076c07f80e300d6) (ReplayFast.packedGroup 6 0x5409a803f063a01b4033869b1bee16a439b833f04d618ac2b98723006e08b4091813301ea00a472f82df06d201f40db81e704061c6404c8027224204b405181450b5e13d4219812680db00dc005403f80f2421c01b8079002a04d419f862b00ce02cc08a806d0d0a1f4401d832f00be09ea01dc07f00fa08cc0f08e9d007e00ec31b81ed00f607f40568027034a1df203dc61f016e02640eb809e80db00d40d184ef09e601b203cc015026a04cc07a8037006a068c19f822d024642dc0338079005216a400981b7036a1cdc0f3807d06d2448401d82030e3205141de843309ea114c68d4037806a19fc01b8085014a341c0334037802a04d484f87d70d661f3c6b787d10e461f4c3c38757006a16ac0d1833f0c56048c18e83310266099c72f8a6105be079c12882530656019c8908569109221640a2857709ea02e200ac0350cfe00dc046801521420d340338079067a021402d8401016a217463882271dda311202dd033001234aa01bc0372142019a01bc037065e0054099838904f500de01b8627013a04b201bd0a1006a068c033833d002a04cc041809d069a036c0a282b70fa61f3c3ab8d6f01d201f412688590852028c2bb823e802b00d407383310cfe0a9400a816901de000c0528066806b00dc09a805b065e00bc09c81bf00f6019c3148505045a048c01a813300f209a419e80cd218e05141f381410fa61f5c07287870d663c3400e878f025900d601b8135069a016c197802f0272118c27c826d1e72427475e8e73023607cc0fd812d0b5e153c1cc8145016a171c0bd8035084501ee01b90a10269016e01b8247026900de15a862b067e01ec19790fd027203540df8037028a13ec02d911c806f01ec19780d5037e43f409c82b5067e18ac394812d1b761f4c3e787871ade038c01b8067014a18dc259805b059e43446f6842907da13142ba802100d21834792811481c701ec06e832e81ab16bc2d9812d0e52051203dc33f005e04e403d815f019a09ac033407b81aa00bc09c84f9037e0ad419f862b028a16cc03d911c81ab0ad4017813909f245f405f85ab01c6035409940e3856a0b8c133833f213e18b4085802f037e04e427c807b00ea03360a6815f0622019a03dc05b065e118c3eb86b30fa21c8c3e98791026a0cfc315822d024605141f3807b01ca053406680d5026603d472f8eb9021a3a6c09681e90bd23a843c782c106dd035613d87d1026a09bc033805f1d520452066c135065e118c3e787d11d060334099827b216e3a1c033805f0229033674181350c56198c38a88810229016e3e887230fa61d5c09a833f0c5612cc02d813304ce397c75c81e7021603340a283e70a462d4c24e40cd89663734676812d04f6117406a405b81ba12cc3e7867f0c3e016c0a285230186038a02dc0dd04f611842598dcb026a0cfc31583e700b6019c13580a50ada11d41988d1e814b0bf400f8079014a3aa409a909f0f9e1f44315826b04f60454294861500be1994036c32f00da04e2052c2fd00f2007c18e878b03c6045417e80790c3e0cf433f801f014a427c6de81350c520bc4071832e814b09ec17e8079003e19fc3e880a502720584066802f065e023402f88610269029613d86150a520bf403c867f0cc6007c18e84c108c2039c10a80a5026a09ac31587b2814b05c43c581cf03c60a3c08a80a50aba3c3409640a58c2a16ac26088730a761e0c2148d61059e442405240d7863e007c26c80c5a16e033a022c04501f1027e32d809f163d021e7ba808c801300240624085811a000a017c1bf21fa021401780d7221619b40b08f19035606a42fc86090bfe090c0e68121211e04241588523010e1492090c161031208ac0c540d78cda02140b08f190bf218242ff812b0242148c09880d682430214017910b02620484043c0d9010d04c601585cc8257149c29283dd01ae0d3409b81f505e5049e1cb8412806300c40e440a5865e029426c81de824b019c1348894823f01f4125410587523a4a081c4e301d503fe08780cf085e03e2068c3e507fd010e021821f026a034408840c3889211340eb4049818606ea019c03303c900762d5856906da0da4024801c802b0a9400a40fb867a13d409740578b2618ac19f8dbd0fa21c8c3e987870b560d9409385d1003a0f3c21f8057206903d609a82e3026503ce0a582e30421009e89180268017002c013403b8076009a077c0f3004d03a60b1802681cb1ffc01340e38b920af2070c273004d03762c0802681b317248a440cb8b12009a064c2db004d03162e482a8815702ac01340bf8ff2009a05dc235004d02de88c80268167454c01340ada24e009a054c299004d027672a8026813339bc01340959c06009a046c5c90ac1021e3508026810716ec01340818b72009a03fc59f004d01f612d802680f713ec3b74029863e00a2035c341010500a619f8b48804f00a40538026805301fc7b5807d00fe01ec014802702c226cc8618a8100d61084039407d810200a40138a5b136624242b3807c81071c843918d6f0fa21f2c2b8917880f701ec040d0fd00fd01ee03d807f8052095203dc02912be01ec014807da11a2a0203dc02914b600a40138343010a26cc2b3816101962422036c161019900a601384e100da1fbc03f80270c22007c03d80290ce61efc6b0807d221643f41a180811b86269419e8f0d1ba2))) (q (q (ReplayFast.packedGroup 6 0x9c10840118b560a74028400d800e42dc0028253007e42340048039038e06ec0e981d1054e16ac12f82e3005201441c4829c800f42dc128803f211a00e41a6885d000e0234007805a800f00e400f802f04a20d34795885d216e00140048039000e00341c481e504160eb44cd400d829608241d68146800f00e40178009048e0042002c039210e007c00287d1213e00fc003824f03a6373c017821f008e084439491770389001e01c908d04a2421c198803f069a0034046800f000e0212006c251069a217401c801f000a1f442d5802f0036003431482490d0100160028331210e094401f908d007200c4046800f010a0d34003403184a200140df8331069a0bc405e401b805e002401c800d0023009c0ef40058efe01541988251007e002401c8f410006001426c805c800b00e4198825100063d0430f803f211a00241c187c31d861fdc2e581cf046241d47858097014200440df8621011a00c400d80048023421c01c8331003e093c7a0828f0006187c01f908d0022023401882f50037006c0eb4011805e004405a84230892018c84f87d30ea603440ef872903b9018e30f820f03ae12cc4e5401180220ffc3a88d61213e45d400ec01d042101561288039003e421c01c824f0c5236f43e987530cc6002422f847d0efe0cc401f8f410006136402e85290c2a0e0c76187b3039e09941188d930c4205e431280970fe601d402a405d848a00bc08c4055834200bc0b540478b56427c1088e67041d00ce0dd802f0065010601c801e807f0024016c4df0005008e2b7857704d20c7c19e8733061100860e8918f03a5007627d81c48013002401c80f9011e0084049802d01fa007403b90b7019e007c134831f09e210dc2d686291b860c2c19e87d30f9e1f5c2b487570f0e35bc359802310b20b7c1298128803b03e4049802d01fa00bc12a83e7050a14142d68229011e1fbc14486291cce1f4c3e887d70f0e1acc85b80cf01fe0c7c134833d003a1e3c34a8100805b03140168a1f051100b6134831f0b5a023c19e802d00ee13d4898806106161f3c3eb87570f0e35bc359885905be15ac2bb80d2805b0cf418f847d0a0a00bc0df825507ce13ec0639177029a1f44391802d21960442016c33d063e01843ab862b00523ae42968f48804300e400480f9211a0a242d58021037e00b407e87290202189c85b80cf063e09a419e88490ae6053439180b501b606a40b28110805b00e48468289004200bc12a84f9001203e400180d7007e2bb40168110807f4234144802f04aa16ac73387d10ec213e431485050452023c01f806300ca017416b403f805e095484682890006011c0a682850b56399c27c83e50fa21d843e987530c5206fc2828fa5007e042c6d484890312062c253822f0656148c07f84290c3a2b6201fc1bf00e9008603b910b01820952004c0390012024c010910b04a9008601c9087019e0024049908d05120cf4060807700421e946b091091b9e03f439481008043000c0df8331211a0a24754810f016a00b401080fd008e0534589818a804306fc39482cf020210a40104009807200fc004908d04aa0444144909f09f61f4c3ab87870662000c1d88de10a5e0e541288f411d3609042ae82b8801300e4200802f001201dc819908d003e13d4037403f880200e401f8255005e0a940049033211a007c13b806e807f16b401c9087019e0f9c01f804105120cf48bb87d305e209b484380cf0cce35740878579060604746dc80fc80831fbc1a88087131900fe846803906620bc43c59087019e0a2404280c7037e05341a6818d044a02f201cc0a7007202c4001402d869a06fc01690c68077040c0014039800600bc081402da20e36340ad802d00a900d603480c3055500b60f9811702f5009e26c8002803f4234001801f09be0a2200fc003211a071c017815d09b20a22008c3e307ca05aa001c011000642340b8401782c2044c44d4015866200ea008c003211a09ec00884e1142900468468003005e38fa001c0030016004419c8dfb0005004613d80150c22000c00b8f6b0021005e26d80148023000c00a801f0b6e42844a140038022000c03380150cfe005c0178027065e18a427c84fd096e277400f80e101ee1cb2013c011048e000a00bc03f002200bc03380150cfe005c4ee84b7003e04bc6ed88f10f9e1abc738827b140a12c4059401780060d3400881bf00ce005405790a28023019c19e800300220cbc00b82a501cd005e00a8067002e04bc01c401780da00441978067002a009c5078dcf0f9e163400b88f2804f0104001401780060a9450180db050d00460018027002e13e427989df140605848b2802d08da004200bc015000609ec31486850fa61e24033812f004e005c27088f2802f09ec23e801504da0bc407783311aba1384083878b141a277c0e79097111a005c8744027802a019c88d87cf0d5e0b4c00a8067000613f4097847d051a03bc47940038006019c00a802710ce00d4479806d851a005201fc0890029009e001812500ce235c00a86130646159c19e832f20e6189c4a48027128a037487e8f1112861efc29887291279009e00a8567065e03ec26b893d1ada250a001c0150cfe0cc40138035128a007c26b80850006250c336802b006f188c09e80a8806b009c00a827b005e136c4a1402780ce005407b8072802b00fc19880350346) (ReplayFast.packedGroup 5 0x36127800d211a013a006d08d03250026073800102c243f478c84cd0bf217fc065916b0ca9001e0008009000e2bac00a400780764234004861f0002002c0e381bb001e06e400681d3004e446c0d08007003618d4078829b1bf1009e000800b0376002403b87d100be02cc122401b801a006c6c780258002008605a801d8106047a00dc001001201fc03e83310465003684681b90002002c00781c700120d3404e8ebd0392079c39581a1000e43a2004d08d00ee0004005800d0076071c0dd800f03a206e45b2862916ae068439087cf0036027400b8008803742340e380010042079c04c81c9102e032414d4011a11a022a006c001001601dc008809d01b6098400d801d001a2b7a00ec4db1229003603b80010016004404e80db04c2006c30882a7001a09a419e90730b1a189c3e78a9f22ee290200dd08d038e06ec00781d1039206840f882690c3214ac31390f122390046000800b054e003400881bb03a6074412f90fd211a01dc30c862b0002002c00781bb21e607c2008c0eb00050036846823721fa026a004c29b102e0722003c0010102001c00483eb232a12fc451813f016a44fa004c0e7000f000405f40058516179c1494001808242dc003803f0072000400d81d08003003401f8009007200cc19e8011004e00fc01c81b90c5236f43e98787000a423404680010b5607c400185930ba210a401e4011867a00bc01381df000618a46de87d30f121f441988ea900ba3b0c02f81cf0f160842006c039001200fc003800d009600440df803f059e00a406c8025085212cc01c8009000e00342d580051d520e4c0298cf70f4a358484f8aeb0039009606f8429096618dc2d5800500723aa48748441004a014c08287a522c6010a014c01107da0cc40df8637096600d41674011807e00e40048007001a009c0f8400d805e11943e681d10c6e055a003c03f211a002401c8281000e4284006802f012206ec007808510aa2b940dc400d800e428401f8009007200340f281f10712091c0ef400d804e0022003c0070b56001401f8009007242dc0e9802f042211840df86190502093c10d825f07120c7c107856d059e189c214821f0e5207148bb84fb07ce031c3e987d700e21d5c35982e9082214e41b640078b56001401f8009213e0cfc171826714c21f443eb862d0e3a1acc026829106de015c001400580824234006802f04f2001c85b8005001200e4008821b03ca07bc84f826708c218643e8862f0e46266c8c781e71141004600280390022003400dc02f00b1004601c8007001a00bc00480110052006a008c009063e0e2401c8007000a097c006802f04a600fc1b380110037)) (q (ReplayFast.packedGroup 4 0x160088017067a00ec0038013000a134c07c40058026003401d8009000a005c0008007002209f42698023012602741a6801b0c4e03a404a84290d55004e0008011001a00ec0048005002e000c31b8007029605ac89887cf013a0d3400d82550c4e128407480ab012a11748a7861b0935002600280db0005001600b800d0076004400380050012004c26981108027004c17180448027001c00884ef0f0a1f44391862b04be0b0c0f3802480130004004821101e6004c0f38020800b005c006803b000611f4008800704fa00140a58009042203cc0b5883b0c5601ac75c85b3036a212477782211acd00160008011001a00ec13e8017000611f4003801909a602ec07c8111039e0c7c31585a905c601ac75c871b1de6001200bc03b0091003687e80028013024418f814a8007039c0018103003e03f40068009005600043368331006d003600090b70122004400384f3003e0034067833d00c2027400b875702021eac049400d800242dc0488011000e13cc00f800d004e1f4c3e887cf0eae1c8c6b780cf01f20444076918f0ae2079c064801d16d2024a013c8af000d007e01680068037006c0ee4019803e001c26980f90126044408791310b660b8c133862d0c2e1f44779871d00320c7c062400981ce442c004401b89a60402007c00101c9) (ReplayFast.packedGroup 0 0x3c000800b000e000c5758004800f000400280150005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25503 : (runProg 6 (evenMask 217) (s25503,get4 s25503 0) p25503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h102 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s25503 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4376 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),(R Z5679 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,(R Z6666 u116 116),Z1977,Z1977⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z172 68),Z4590,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,(R Z5785 u106 106),Z1288,Z1288⟩,⟨Z2196,(R (R Z7035 u64 64) u111 111),Z2196,Z2196⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z462 u14 14),Z5372,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1450,Z6042,Z1450,Z1450⟩,⟨(R Z2424 u15 15),(R Z7681 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3489⟩,⟨⟨(R u78 Z690 78),Z5495,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,(R u117 Z2742 117),Z3763⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4486 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z5703 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2026,Z6756,Z2026,Z2026⟩,(R u121 Z2977 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4626,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1328,Z5819,Z1328,Z1328⟩,⟨Z2239,(R Z7280 u111 111),Z2239,Z2239⟩,(R u124 Z3307 124)⟩,⟨⟨Z543,Z5403,Z543,Z543⟩,⟨(R u32 Z1504 32),Z6122,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2500,(R Z7762 u64 64),Z2500,Z2500⟩,Z3574⟩,⟨⟨(R u79 Z743 79),(R Z5531 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1790,(R Z6446 u64 64),Z1790,Z1790⟩,(R u117 Z2784 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4524,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1164 87),Z5733,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2050,(R Z6847 u64 64),Z2050,Z2050⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z345 4),Z4678,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1361,Z5846,Z1361,Z1361⟩,⟨Z2295,Z7435,Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u68 Z583 68),(R Z5445 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1566,Z6194,Z1566,Z1566⟩,⟨(R Z2608 u116 116),(R Z7821 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3635⟩,⟨⟨(R u78 Z799 78),Z5559,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1825 4),Z6502,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 (R u87 Z2845 87) 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4562 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1221 86),(R Z5761 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2089 57),(R Z6914 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z387,(R Z5328 u102 102),Z387,Z387⟩,⟨Z1394,Z5970,Z1394,Z1394⟩,⟨(R u46 Z2360 46),(R Z7604 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3422⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5471 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1617 32),Z6302,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2678,Z3719⟩,⟨⟨(R u86 Z901 86),(R Z5658 u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1871,Z6578,Z1871,Z1871⟩,(R Z2910 u116 116),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4406,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R Z5685 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1985,(R Z6672 u64 64),Z1985,Z1985⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z176 1),Z4600,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1305,Z5794,Z1305,Z1305⟩,⟨Z2212,(R Z7136 u64 64),Z2212,Z2212⟩,Z3237⟩,⟨⟨(R Z490 u106 106),(R Z5378 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1469,Z6058,Z1469,Z1469⟩,⟨(R u46 Z2456 46),(R Z7696 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3496⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5502,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1736,(R Z6394 u116 116),Z1736,Z1736⟩,(R u117 Z2749 117),Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4498 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1118 86),(R Z5716 u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2030,(R Z6762 u116 116),Z2030,Z2030⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4636,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1335,Z5826,Z1335,Z1335⟩,⟨Z2243,(R Z7342 u64 64),Z2243,Z2243⟩,Z3319⟩,⟨⟨(R u4 Z554 4),Z5411,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1532 78),Z6138,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7781 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3589⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5541,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1799,Z6462,Z1799,Z1799⟩,(R u53 Z2807 53),Z3828⟩⟩,⟨⟨⟨Z88,Z4534,Z88,Z88⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5738,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2061,(R Z6861 u116 116),Z2061,Z2061⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z352 4),Z4692,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1369,Z5855,Z1369,Z1369⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7452 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3376⟩,⟨⟨(R u68 Z590 68),(R Z5449 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u87 Z1594 87),Z6214,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2623,(R (R Z7831 u64 64) u111 111),Z2623,Z2623⟩,Z3645⟩,⟨⟨(R u65 Z845 65),Z5565,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z6530 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2859,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4570 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R Z5767 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z6981 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z415 65),Z5338,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1406 32),Z5986,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R (R Z7632 u64 64) u116 116),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,Z3428⟩,⟨⟨(R u78 Z635 78),Z5480,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6318,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u53 Z2721 53),Z3727⟩,⟨⟨Z926,(R (R Z5663 u102 102) u106 106),Z926,Z926⟩,⟨(R u117 Z1909 117),Z6606,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2920 57),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4472 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z5689 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2001,(R (R Z6710 u64 64) u116 116),Z2001,Z2001⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z206 65),Z4614,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1312,Z5801,Z1312,Z1312⟩,⟨Z2223,(R (R Z7171 u64 64) u111 111),Z2223,Z2223⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z515 u15 15),Z5383,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,Z6078,Z1473,Z1473⟩,⟨Z2463,(R (R Z7730 u111 111) u116 116),Z2463,Z2463⟩,Z3503⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5521 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6410,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u53 Z2755 53),Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4508 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R Z1123 u85 85) 86),Z5721,(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨Z2034,(R Z6776 u111 111),Z2034,Z2034⟩,(R u57 Z3015 57)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4648,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1339,Z5831,Z1339,Z1339⟩,⟨(R Z2268 u60 60),(R Z7387 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3337⟩,⟨⟨(R u4 Z561 4),(R Z5419 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6162 u116 116),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7796 u64 64) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5546 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1808,(R Z6482 u111 111),Z1808,Z1808⟩,(R u53 Z2818 53),Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4546,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z5746,Z1182,Z1182⟩,⟨(R Z2077 u102 102),(R Z6871 u111 111),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z366 68),Z4716,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1375,Z5862,Z1375,Z1375⟩,⟨(R Z2347 u111 111),(R Z7482 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3385⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5458,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1598 79),Z6234,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2659,(R (R Z7847 u64 64) u111 111),Z2659,Z2659⟩,Z3671⟩,⟨⟨Z879,Z5573,Z879,Z879⟩,⟨(R u4 Z1838 4),Z6546,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z2883 u64 64),Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4581 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1270 121),(R Z5772 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2143 46),(R Z7008 u64 64),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3158⟩,⟨⟨(R u65 Z424 65),(R Z5355 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 Z1424 124),Z6006,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2406,Z7643,Z2406,Z2406⟩,Z3445⟩,⟨⟨(R u79 Z641 79),Z5484,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1659,(R Z6338 u111 111),Z1659,Z1659⟩,(R u53 Z2729 53),Z3739⟩,⟨⟨(R Z942 u23 23),(R (R Z5667 u102 102) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 Z1917 117),(R Z6626 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2929 57),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4480 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z5696 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2010,Z6725,Z2010,Z2010⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4621,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1317,Z5810,Z1317,Z1317⟩,⟨Z2235,(R Z7264 u64 64),Z2235,Z2235⟩,(R u124 Z3296 124)⟩,⟨⟨(R u79 Z526 79),Z5396,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1498 u85 85),Z6102,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2472,(R Z7753 u64 64),Z2472,Z2472⟩,Z3550⟩,⟨⟨(R u79 Z736 79),(R Z5525 u102 102),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1782,Z6426,Z1782,Z1782⟩,(R u53 Z2761 53),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4516 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 (R Z1127 u85 85) 86),Z5727,(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨Z2040,(R Z6826 u111 111),Z2040,Z2040⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u4 Z335 4),Z4670,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1347,Z5839,Z1347,Z1347⟩,⟨(R u124 Z2278 124),Z7425,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3352⟩,⟨⟨(R u68 Z574 68),Z5429,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨Z2581,(R Z7805 u111 111),Z2581,Z2581⟩,Z3615⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5551,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1816,(R Z6491 u64 64),Z1816,Z1816⟩,(R u117 Z2835 117),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4554 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R Z5753 u106 106),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2081,Z6904,Z2081,Z2081⟩,(R u124 Z3101 124)⟩,⟨⟨(R u68 Z373 68),Z5321,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1389,Z5954,Z1389,Z1389⟩,⟨(R u46 Z2353 46),(R Z7538 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3413⟩,⟨⟨(R Z624 u14 14),(R Z5466 u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u32 Z1609 32),Z6254,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R Z2663 u116 116),Z3686⟩,⟨⟨(R Z890 u22 22),Z5583,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1857 68),(R Z6566 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2906 u116 116),Z4256⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4585 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1277 121),(R Z5778 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R Z7024 u111 111),Z2151,Z2151⟩,(R Z3207 u110 110)⟩,⟨⟨(R u65 Z431 65),(R Z5362 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1436 124),(R Z6026 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2413,(R Z7666 u64 64),Z2413,Z2413⟩,Z3471⟩,⟨⟨(R u78 Z683 78),Z5490,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),Z6354,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2736 53),Z3753⟩,⟨⟨Z958,(R Z5672 u102 102),Z958,Z958⟩,⟨(R u46 Z1938 46),(R Z6646 u116 116),(R u46 Z1938 46),(R u46 Z1938 46)⟩,(R u121 Z2933 121),Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),(R Z5680 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1979,(R Z6669 u64 64),Z1979,Z1979⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z173 68),Z4592,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1299,(R Z5788 u106 106),Z1299,Z1299⟩,⟨Z2198,(R Z7067 u64 64),Z2198,Z2198⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z466 u14 14),(R Z5374 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1455,Z6046,Z1455,Z1455⟩,⟨(R Z2425 u15 15),(R (R Z7686 u64 64) u111 111),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3491⟩,⟨⟨(R u78 Z692 78),Z5497,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1729,Z6374,Z1729,Z1729⟩,(R u117 Z2743 117),Z3775⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4487 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1113 86),(R Z5704 u102 102),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2027 u111 111),Z6757,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨Z281,Z4628,Z281,Z281⟩,⟨Z1329,Z5821,Z1329,Z1329⟩,⟨(R Z2240 u111 111),(R (R Z7291 u64 64) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3314 u96 96)⟩,⟨⟨Z546,Z5406,Z546,Z546⟩,⟨Z1507,Z6126,Z1507,Z1507⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z7767 u64 64) u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3575⟩,⟨⟨(R u79 Z745 79),Z5535,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1794,Z6450,Z1794,Z1794⟩,(R u117 (R u86 Z2786 86) 117),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4526,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1172 87),Z5734,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2052,(R Z6853 u111 111),Z2052,Z2052⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z346 4),Z4686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1363,Z5848,Z1363,Z1363⟩,⟨(R u46 Z2299 46),(R Z7442 u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R Z5446 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u87 Z1590 87),Z6202,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2610 u116 116),(R Z7822 u64 64),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3637⟩,⟨⟨Z811,Z5561,Z811,Z811⟩,⟨(R u4 Z1827 4),Z6510,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2846 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4564 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1224 86),(R Z5762 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2095 57),(R Z6915 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z389 1),Z5332,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),Z5974,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 Z2362 46),(R Z7620 u111 111),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3424⟩,⟨⟨(R u78 Z631 78),(R Z5472 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1618 32),Z6306,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R Z2690 u60 60),Z3721⟩,⟨⟨(R u86 Z908 86),(R Z5659 u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1874 53),Z6582,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2911 u116 116),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4414,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5686 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1986,(R Z6678 u111 111),Z1986,Z1986⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z180 1),Z4602,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1309,Z5795,Z1309,Z1309⟩,⟨Z2215,(R Z7144 u64 64),Z2215,Z2215⟩,(R Z3258 u111 111)⟩,⟨⟨Z493,(R Z5380 u106 106),Z493,Z493⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨(R u46 Z2458 46),(R Z7704 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3498⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5504,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6398 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 (R Z2752 u85 85) 117),Z3782⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4505 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1119 86),Z5717,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2031,Z6766,Z2031,Z2031⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z4642,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1336,Z5827,Z1336,Z1336⟩,⟨Z2264,(R Z7361 u64 64),Z2264,Z2264⟩,Z3323⟩,⟨⟨(R u4 Z555 4),Z5413,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6142,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7786 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3591⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z5543 u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1802,Z6466,Z1802,Z1802⟩,(R u53 Z2808 53),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4536,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5742,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2064,(R Z6862 u64 64),Z2064,Z2064⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z353 4),Z4702,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7460 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3380⟩,⟨⟨(R u68 Z592 68),(R Z5450 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1595 79),(R Z6222 u111 111),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2634,(R Z7834 u111 111),Z2634,Z2634⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z5567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),Z6534,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2878,Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4572 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1248 57),(R Z5768 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6985,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z418 65),Z5339,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u60 60),Z5994,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2402,Z7633,Z2402,Z2402⟩,Z3430⟩,⟨⟨(R u79 Z637 79),Z5481,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6322,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u53 Z2725 53),Z3729⟩,⟨⟨(R Z938 u23 23),(R (R Z5664 u102 102) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1911 117),Z6610,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2922 57),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4474 u102 102) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5691 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2002,Z6714,Z2002,Z2002⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z212 65),Z4616,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1314,Z5802,Z1314,Z1314⟩,⟨Z2224,(R Z7226 u64 64),Z2224,Z2224⟩,(R Z3263 u111 111)⟩,⟨⟨Z517,Z5389,Z517,Z517⟩,⟨(R Z1495 u85 85),Z6082,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2465 46),(R (R Z7731 u64 64) u111 111),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3505⟩,⟨⟨(R u79 Z732 79),(R (R Z5522 u102 102) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6414,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u53 Z2756 53),Z3793⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4510 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 (R Z1124 u85 85) 86),Z5723,(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨Z2035,Z6785,Z2035,Z2035⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u79 Z322 79),Z4650,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1340,Z5833,Z1340,Z1340⟩,⟨(R u124 Z2274 124),Z7399,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3339⟩,⟨⟨(R u4 Z563 4),Z5422,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u86 Z1544 86),(R Z6166 u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7797,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨Z758,(R Z5547 u106 106),Z758,Z758⟩,⟨Z1813,(R Z6486 u116 116),Z1813,Z1813⟩,(R u53 Z2820 53),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4548,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1202 32),Z5748,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2078 u102 102),(R Z6872 u116 116),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z367 68),Z4730,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1377,Z5864,Z1377,Z1377⟩,⟨(R u46 Z2349 46),(R (R Z7487 u64 64) u111 111),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3386⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5462,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6242,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R Z2660 u116 116),(R (R (R Z7852 u64 64) u111 111) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3675⟩,⟨⟨(R Z885 u22 22),Z5576,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1848 68),Z6550,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2893,Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4582 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1271 121),(R Z5773 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2147 46),Z7016,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z5356 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1429 124),Z6010,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2407,(R Z7651 u64 64),Z2407,Z2407⟩,Z3446⟩,⟨⟨(R u78 Z679 78),Z5486,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),(R Z6342 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3741⟩,⟨⟨(R u87 Z948 87),(R (R Z5668 u102 102) u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u46 Z1926 46),Z6630,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2930 121),(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4482 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z5697 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,(R Z6728 u111 111),Z2013,Z2013⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R Z250 u14 14),Z4622,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1322,Z5812,Z1322,Z1322⟩,⟨(R Z2236 u111 111),Z7266,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3298⟩,⟨⟨(R u79 Z531 79),Z5399,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1499 u85 85),Z6110,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2497,(R Z7756 u111 111),Z2497,Z2497⟩,Z3563⟩,⟨⟨(R u79 Z737 79),(R Z5527 u102 102),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1787,Z6430,Z1787,Z1787⟩,(R u117 Z2780 117),Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4518,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1160 87),Z5728,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2044,(R Z6828 u64 64),Z2044,Z2044⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z339 4),Z4672,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z5841,Z1349,Z1349⟩,⟨(R u124 Z2285 124),(R Z7432 u116 116),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3353⟩,⟨⟨(R u68 Z577 68),Z5430,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1554 32),Z6182,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2582,(R Z7806 u116 116),Z2582,Z2582⟩,Z3619⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5552,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1817,(R Z6492 u64 64),Z1817,Z1817⟩,(R u117 (R u87 Z2836 87) 117),Z3866⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4556 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 (R u86 Z1212 86) 87),(R Z5757 u106 106),(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨(R Z2082 u102 102),Z6909,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨(R u68 Z377 68),Z5322,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1390,Z5958,Z1390,Z1390⟩,⟨(R u46 Z2354 46),(R Z7577 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3415⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5467 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1611 32),Z6262,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2665,Z3691⟩,⟨⟨(R u86 Z895 86),Z5586,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),(R Z6568 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z2907 u116 116),(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4586 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1279 121),(R Z5781 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2154 46),(R Z7026 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R Z3208 u110 110)⟩,⟨⟨Z436,Z5366,Z436,Z436⟩,⟨(R Z1441 u96 96),Z6030,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2415,(R Z7672 u64 64),Z2415,Z2415⟩,Z3472⟩,⟨⟨(R u78 Z684 78),Z5492,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2737 117),Z3754⟩,⟨⟨(R u87 Z961 87),(R Z5673 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u46 Z1939 46),(R Z6650 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2934 121),Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4382 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z978 4),(R Z5681 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,(R Z6670 u64 64),Z1982,Z1982⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z174 68),Z4596,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1300,Z5789,Z1300,Z1300⟩,⟨Z2207,(R Z7117 u64 64),Z2207,Z2207⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z5375 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1461,Z6050,Z1461,Z1461⟩,⟨Z2454,(R (R Z7687 u64 64) u116 116),Z2454,Z2454⟩,Z3493⟩,⟨⟨(R u78 Z695 78),Z5498,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1734,Z6378,Z1734,Z1734⟩,(R u117 Z2744 117),Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4488 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1114 86),(R Z5707 u102 102),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2028 u111 111),Z6758,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4630,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1330,Z5822,Z1330,Z1330⟩,⟨(R Z2241 u111 111),(R (R Z7292 u64 64) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3317⟩,⟨⟨(R u4 Z548 4),Z5407,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1513 32),Z6130,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z7768 u64 64) u116 116),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3581⟩,⟨⟨(R u79 Z748 79),Z5538,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,Z6454,Z1796,Z1796⟩,(R u117 (R u86 Z2788 86) 117),Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4528,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1175 87),Z5736,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2053,(R Z6855 u64 64),Z2053,Z2053⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z347 4),Z4690,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1364,Z5849,Z1364,Z1364⟩,⟨Z2308,(R Z7443 u64 64),Z2308,Z2308⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R Z5447 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1591 79),Z6206,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2611,(R Z7824 u111 111),Z2611,Z2611⟩,Z3642⟩,⟨⟨(R u1 Z814 1),Z5562,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z6522 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 (R u87 Z2847 87) 117),Z3876⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4566 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1235,(R Z5763 u106 106),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6964,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z392 1),Z5333,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1399 32),Z5978,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u46 Z2365 46),(R Z7622 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3425⟩,⟨⟨(R u78 Z633 78),Z5475,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1620 32),Z6310,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R Z2691 u60 60),Z3725⟩,⟨⟨Z914,(R Z5661 u102 102),Z914,Z914⟩,⟨(R u53 Z1879 53),(R Z6594 u116 116),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2914 57),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4418,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z5687 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1995,(R Z6682 u116 116),Z1995,Z1995⟩,Z2946⟩,⟨⟨(R u1 Z186 1),Z4606,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1310,Z5798,Z1310,Z1310⟩,⟨Z2217,(R Z7151 u64 64),Z2217,Z2217⟩,Z3259⟩,⟨⟨Z503,(R Z5381 u106 106),Z503,Z503⟩,⟨Z1471,Z6070,Z1471,Z1471⟩,⟨Z2459,Z7706,Z2459,Z2459⟩,Z3500⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5505,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1761 u102 102),Z6402,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2753,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4506 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1121 86),Z5718,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2032,Z6767,Z2032,Z2032⟩,(R u57 Z3013 57)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4644,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1337,Z5828,Z1337,Z1337⟩,⟨(R Z2266 u60 60),(R Z7369 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3327⟩,⟨⟨(R u4 Z557 4),Z5414,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u86 Z1535 86),Z6150,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7790 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z5544 u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1803,Z6470,Z1803,Z1803⟩,(R u53 Z2809 53),Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4538,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5743,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2065,Z6863,Z2065,Z2065⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z361 68),Z4708,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1372,Z5858,Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u111 111),Z7462,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3382⟩,⟨⟨Z599,(R Z5452 u102 102),Z599,Z599⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z6226 u116 116),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2635,(R (R Z7840 u111 111) u116 116),Z2635,Z2635⟩,Z3649⟩,⟨⟨(R Z859 u85 85),Z5568,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u4 Z1836 4),Z6538,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2880 u64 64),Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4574 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1265 121),(R Z5769 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z6989 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z421 65),(R Z5352 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1422,Z5998,Z1422,Z1422⟩,⟨Z2403,Z7634,Z2403,Z2403⟩,Z3441⟩,⟨⟨(R u79 Z638 79),Z5482,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6326,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u53 Z2726 53),Z3732⟩,⟨⟨(R Z940 u23 23),(R (R Z5665 u102 102) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 Z1913 117),(R Z6618 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2927 57),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4476 u102 102) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z5692 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,Z6718,Z2003,Z2003⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z225 u85 85),Z4618,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨Z1315,Z5806,Z1315,Z1315⟩,⟨Z2225,(R Z7237 u64 64),Z2225,Z2225⟩,Z3292⟩,⟨⟨(R Z518 u15 15),Z5390,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1496,(R Z6090 u111 111),Z1496,Z1496⟩,⟨(R u46 Z2467 46),(R Z7740 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3506⟩,⟨⟨(R u79 Z733 79),(R Z5523 u102 102),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,(R u53 Z2758 53),Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4512 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 (R Z1125 u85 85) 86),Z5724,(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨Z2036,Z6787,Z2036,Z2036⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4652,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1341,Z5834,Z1341,Z1341⟩,⟨Z2275,Z7423,Z2275,Z2275⟩,Z3341⟩,⟨⟨(R u4 Z564 4),Z5423,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1545 78),Z6170,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2560,(R Z7801 u116 116),Z2560,Z2560⟩,Z3613⟩,⟨⟨(R u32 Z777 32),(R Z5549 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1814,(R Z6489 u64 64),Z1814,Z1814⟩,(R u117 Z2833 117),Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4550,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5749,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R Z2079 u102 102),(R Z6873 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨(R u68 Z371 68),Z4732,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,Z5868,Z1384,Z1384⟩,⟨(R u46 Z2350 46),(R Z7511 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3390⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5463,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1607 32),Z6246,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R Z2661 u116 116),Z3677⟩,⟨⟨(R Z887 u22 22),Z5579,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1851 68),(R Z6558 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2899,Z3885⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4583 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1274 121),(R Z5775 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2148 46),(R Z7020 u116 116),(R u46 Z2148 46),(R u46 Z2148 46)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u65 Z428 65),(R Z5359 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1430 124),(R Z6018 u111 111),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2409,(R Z7659 u64 64),Z2409,Z2409⟩,Z3469⟩,⟨⟨(R u78 Z680 78),Z5487,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),(R Z6346 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2734 53),Z3749⟩,⟨⟨(R u87 Z954 87),(R (R Z5670 u102 102) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u46 Z1935 46),Z6634,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2931 121),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4484 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z5700 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2024 u111 111),(R Z6729 u116 116),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4623,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1325,Z5816,Z1325,Z1325⟩,⟨(R Z2237 u111 111),(R Z7275 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z532 79),Z5401,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1500,Z6114,Z1500,Z1500⟩,⟨Z2498,(R Z7758 u64 64),Z2498,Z2498⟩,Z3566⟩,⟨⟨(R u79 Z739 79),(R Z5528 u102 102),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1788,(R Z6438 u111 111),Z1788,Z1788⟩,(R u117 Z2781 117),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4520,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1161 87),Z5730,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2045,Z6831,Z2045,Z2045⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1355,Z5842,Z1355,Z1355⟩,⟨(R u124 Z2287 124),(R Z7433 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3355⟩,⟨⟨(R u68 Z580 68),(R Z5443 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z6186,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,(R Z7807 u64 64),Z2585,Z2585⟩,Z3620⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5555,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1818,Z6494,Z1818,Z1818⟩,(R u117 Z2843 117),Z3868⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4558 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1215 87),(R Z5759 u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨(R u68 Z378 68),Z5325,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1391,Z5962,Z1391,Z1391⟩,⟨(R u46 Z2356 46),(R Z7587 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3417⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5468 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1612 32),Z6294,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2667,Z3692⟩,⟨⟨(R u86 Z897 86),(R Z5655 u102 102),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1862 68),Z6570,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2908 u116 116),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4587 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1280 121),(R Z5782 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z7028 u111 111),Z2189,Z2189⟩,(R Z3209 u110 110)⟩,⟨⟨Z440,Z5369,Z440,Z440⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨Z2418,(R Z7677 u64 64),Z2418,Z2418⟩,Z3475⟩,⟨⟨(R u78 Z686 78),Z5493,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1703 65),Z6362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2738 117),Z3756⟩,⟨⟨Z967,(R Z5675 u102 102),Z967,Z967⟩,⟨(R u46 Z1942 46),Z6654,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2936 121),Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4392,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z5683 u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,(R Z6671 u64 64),Z1984,Z1984⟩,(R u121 Z2943 121)⟩,⟨⟨Z175,Z4598,Z175,Z175⟩,⟨Z1302,Z5792,Z1302,Z1302⟩,⟨Z2210,(R Z7126 u116 116),Z2210,Z2210⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z478 78),(R Z5376 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1464,Z6054,Z1464,Z1464⟩,⟨(R u46 Z2455 46),Z7688,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3495⟩,⟨⟨(R u78 Z699 78),Z5501,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1735,Z6382,Z1735,Z1735⟩,(R u117 Z2747 117),Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4494 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1116 86),(R Z5715 u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2029 u111 111),(R Z6761 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z303 u15 15),Z4634,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1331,Z5823,Z1331,Z1331⟩,⟨Z2242,(R Z7330 u116 116),Z2242,Z2242⟩,Z3318⟩,⟨⟨(R u4 Z551 4),Z5410,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u86 Z1531 86),Z6134,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7775 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3583⟩,⟨⟨(R u79 Z752 79),Z5540,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z6458,Z1797,Z1797⟩,Z2806,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4530,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5737,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2055,(R Z6860 u111 111),Z2055,Z2055⟩,(R u124 Z3084 124)⟩,⟨⟨(R u4 Z351 4),Z4691,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1368,Z5852,Z1368,Z1368⟩,⟨Z2321,Z7444,Z2321,Z2321⟩,Z3375⟩,⟨⟨(R u68 Z589 68),(R Z5448 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6210,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2613,(R (R Z7830 u111 111) u116 116),Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u65 Z840 65),Z5564,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z6526 u116 116),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 (R u87 Z2848 87) 117),Z3877⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4568 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1239 57),(R Z5766 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6968 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z398 1),Z5334,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1400 32),Z5982,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),(R (R Z7631 u64 64) u111 111),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,Z3427⟩,⟨⟨(R u78 Z634 78),Z5479,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1623 32),Z6314,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2692 u60 60),Z3726⟩,⟨⟨Z917,(R Z5662 u102 102),Z917,Z917⟩,⟨(R u53 Z1885 53),Z6602,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2918 57),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4470 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z5688 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1998,(R (R Z6702 u111 111) u116 116),Z1998,Z1998⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z202 65),Z4608,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1311,Z5800,Z1311,Z1311⟩,⟨Z2219,(R Z7162 u64 64),Z2219,Z2219⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z514 u15 15),Z5382,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1472,Z6074,Z1472,Z1472⟩,⟨Z2461,(R Z7710 u116 116),Z2461,Z2461⟩,Z3501⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5508,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1762 u106 106),Z6406,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2754 53),Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4507 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1122 86),Z5719,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2033,Z6768,Z2033,Z2033⟩,(R u57 Z3014 57)⟩,⟨⟨(R u87 Z317 87),Z4646,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1338,Z5830,Z1338,Z1338⟩,⟨(R Z2267 u60 60),(R Z7385 u111 111),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3331⟩,⟨⟨(R u4 Z560 4),Z5417,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1536 78),(R Z6158 u111 111),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7795 u64 64) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z5545 u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1805,Z6474,Z1805,Z1805⟩,(R u53 Z2817 53),Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4540,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 (R Z1181 u85 85) 87),Z5745,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2073,(R Z6866 u111 111),Z2073,Z2073⟩,(R u124 Z3091 124)⟩,⟨⟨(R u68 Z365 68),Z4714,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,Z5859,Z1373,Z1373⟩,⟨(R Z2346 u110 110),(R Z7478 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3384⟩,⟨⟨Z619,(R Z5453 u102 102),Z619,Z619⟩,⟨(R u87 Z1597 87),(R Z6230 u64 64),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2639,(R (R Z7841 u64 64) u111 111),Z2639,Z2639⟩,Z3651⟩,⟨⟨Z864,Z5570,Z864,Z864⟩,⟨(R u4 Z1837 4),Z6542,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2881 u64 64),Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4576 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1268 121),(R Z5770 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2141 46),(R Z7000 u64 64),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5353 u102 102) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1423,Z6002,Z1423,Z1423⟩,⟨Z2404,(R Z7642 u64 64),Z2404,Z2404⟩,Z3443⟩,⟨⟨(R u79 Z640 79),Z5483,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6330,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2728 53),Z3735⟩,⟨⟨Z941,(R (R Z5666 u102 102) u106 106),Z941,Z941⟩,⟨(R u117 Z1914 117),(R Z6622 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2928 57),(R Z4322 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4478 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z5694 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6724,Z2007,Z2007⟩,(R u57 Z2955 57)⟩,⟨⟨Z228,Z4620,Z228,Z228⟩,⟨Z1316,Z5807,Z1316,Z1316⟩,⟨Z2230,(R Z7256 u64 64),Z2230,Z2230⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z525 79),Z5395,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1497 u85 85),(R Z6094 u116 116),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u46 Z2469 46),(R Z7747 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3547⟩,⟨⟨(R u79 Z734 79),(R Z5524 u102 102),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1771,Z6422,Z1771,Z1771⟩,(R u53 Z2759 53),Z3795⟩⟩,⟨⟨⟨Z35,(R Z4514 u106 106),Z35,Z35⟩,⟨(R u86 (R Z1126 u85 85) 86),Z5725,(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨Z2038,Z6812,Z2038,Z2038⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z334,Z4668,Z334,Z334⟩,⟨Z1346,Z5837,Z1346,Z1346⟩,⟨(R u124 Z2276 124),Z7424,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3351⟩,⟨⟨(R u4 Z566 4),Z5425,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6174,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2576,(R Z7802 u64 64),Z2576,Z2576⟩,Z3614⟩,⟨⟨(R u32 Z778 32),(R Z5550 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1815,(R Z6490 u64 64),Z1815,Z1815⟩,(R u117 Z2834 117),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4552,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 (R u86 Z1209 86) 87),Z5752,(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨(R Z2080 u102 102),(R Z6900 u64 64),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨(R u68 Z372 68),(R Z5315 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1386,Z5871,Z1386,Z1386⟩,⟨(R u46 Z2351 46),(R Z7530 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3412⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5465 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1608 32),Z6250,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R Z2662 u116 116),Z3684⟩,⟨⟨Z888,Z5582,Z888,Z888⟩,⟨(R u68 Z1853 68),(R Z6562 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2905,Z3886⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4584 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1276 121),(R Z5777 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2149 46),(R Z7021 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3206⟩,⟨⟨(R u65 Z430 65),(R Z5361 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1435 124),(R Z6022 u116 116),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2412,(R Z7664 u111 111),Z2412,Z2412⟩,Z3470⟩,⟨⟨(R u78 Z681 78),Z5488,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1692 65),Z6350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2735 53),Z3750⟩,⟨⟨(R u87 Z956 87),(R (R Z5671 u102 102) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1937,(R Z6642 u111 111),Z1937,Z1937⟩,(R u121 Z2932 121),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4485 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R Z5701 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2025 u111 111),Z6751,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4624,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1326,Z5818,Z1326,Z1326⟩,⟨(R Z2238 u111 111),(R Z7277 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z538 79),Z5402,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 Z1501 32),Z6118,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2499,(R Z7760 u111 111),Z2499,Z2499⟩,Z3570⟩,⟨⟨(R u79 Z742 79),(R Z5530 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z6442 u116 116),Z1789,Z1789⟩,(R u117 (R u86 Z2783 86) 117),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4522,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1163 87),Z5731,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2046,Z6833,Z2046,Z2046⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z341 4),Z4676,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1358,Z5845,Z1358,Z1358⟩,⟨(R Z2290 u106 106),Z7434,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3357⟩,⟨⟨(R u68 Z581 68),(R (R Z5444 u102 102) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1560 32),Z6190,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2607 u116 116),(R Z7820 u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3633⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5558,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u4 Z1822 4),Z6498,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2844 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4560 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1218 87),(R Z5760 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u57 Z2086 57),Z6911,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨(R u68 Z379 68),Z5326,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1393,Z5966,Z1393,Z1393⟩,⟨(R u46 Z2359 46),(R Z7596 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3420⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5469 u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1614 32),Z6298,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2673,Z3696⟩,⟨⟨Z899,(R Z5656 u102 102),Z899,Z899⟩,⟨(R Z1865 u116 116),Z6574,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2909,Z4290⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4588 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1282,(R Z5784 u106 106),Z1282,Z1282⟩,⟨Z2194,(R (R Z7034 u111 111) u116 116),Z2194,Z2194⟩,Z3211⟩,⟨⟨(R Z461 u14 14),Z5371,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1449,Z6038,Z1449,Z1449⟩,⟨(R Z2423 u15 15),(R Z7679 u111 111),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3488⟩,⟨⟨(R u78 Z689 78),Z5494,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,(R u117 Z2740 117),Z3757⟩,⟨⟨Z970,(R Z5678 u102 102),Z970,Z970⟩,⟨Z1947,(R Z6662 u111 111),Z1947,Z1947⟩,(R u121 Z2937 121),(R Z4374 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25503 ok25503)
