import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s32032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 12550758539) (lf 95663954509870) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1022405086678351898) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 7969786158045244817434) (lf 16040911055) (lf 16040911055))) (node (node (lf 13691617418) (lf 229383) (lf 13691617418) (lf 13691617418)) (node (lf 132503030833321) (lf 112162668904506) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384979) (lf 1130507972423172152) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 990910676015448096) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 126450682986503) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 136354072559706) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401054597152) (lf 6936696425724523053070) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17114718399) (lf 990900782423916606) (lf 17114718399) (lf 17114718399))) (node (node (lf 2617548835) (lf 125351037141020) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 1135043453861691476) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 7010609506107596963860) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 12685025453) (lf 138550143057966) (lf 12685025453) (lf 12685025453)) (node (lf 1712209) (lf 1022408385615937568) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 990899680496353306) (lf 16175177961) (lf 16175177961))) (node (node (lf 3288604689) (lf 102263641554998) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 8855419042361449857082) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 138003474776124) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1080990361923141637) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 138553901154406) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076771388835266596) (lf 7969840194643703595022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 1044956073788506192) (lf 3514795) (lf 3514795))) (node (node (lf 15369347237) (lf 131948912312348) (lf 15369347237) (lf 15369347237)) (node (lf 7047028805) (lf 9150621013826612281444) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 6936696430122569564182) (lf 1941675) (lf 1941675)) (lf 3359035))) (node (node (node (lf 204817) (lf 3482023) (lf 204817) (lf 204817)) (node (lf 97318524510375) (lf 13690830902) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579089) (lf 1022413883442593828) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 7674638256163890004000) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1080966174210916410) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675520901268) (lf 139651667968076) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1794139) (lf 124809335324742) (lf 1794139) (lf 1794139)) (node (lf 16711884985) (lf 7010609521500759752752) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888236565) (lf 125351036895260) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 8855473095452583051340) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 6789095454835348815892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227925)) (node (node (lf 3288670247) (lf 94563637575724) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022431474152505358) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 990893083158052886) (lf 8389501029) (lf 8389501029)) (lf 3211591))) (node (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 6443139126) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1022431475763118118) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7305766425083811184672) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046451145187332) (lf 16107044871) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 16107044948) (lf 66524279136297) (lf 66524279136297)) (node (lf 16913244364) (lf 5682272792713718054926) (lf 16913244364) (lf 16913244364)) (node (lf 14020088513050675347516) (lf 7674701319752812838968) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269903) (lf 15435874332) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 1135024762163740756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 6789140490831622602772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211553)) (node (node (lf 12416589993) (lf 918828888426643500) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386436) (lf 138003474448404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 6936696432321592819738) (lf 1957999) (lf 1957999)) (lf 3424597)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 837765194645454894) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551622) (lf 1022418280818081818) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9372026984762097385646) (lf 7674674281662374150170) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9961448974183116652550) (lf 6442680327) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8855234388183685070992) (lf 119859250413626) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384919) (lf 1022435875017654328) (lf 14564384919) (lf 14564384919)) (node (lf 8121147447) (lf 990893084097576996) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155865) (lf 1026938369496236039) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 15435874400) (lf 103916399583387) (lf 103916399583387)) (node (lf 811075) (lf 7305649321597894688782) (lf 811075) (lf 811075)) (node (lf 17114800369) (lf 7969885260326791331908) (lf 17114800369) (lf 17114800369))) (node (node (lf 12013854883) (lf 139646433132572) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 9150611998930776129622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 7674701299961603538964) (lf 892971) (lf 892971)) (lf 3178801))) (node (node (node (lf 303109) (lf 3228009) (lf 303109) (lf 303109)) (node (lf 15906218149) (lf 8412634127599762243630) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192783) (lf 1022420480244023328) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145137) (lf 6493992592248802672672) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715087) (lf 119855827861558) (lf 10805715087) (lf 10805715087)) (node (lf 12685041829) (lf 9298239979323086733370) (lf 12685041829) (lf 12685041829)) (node (lf 66526963769369) (lf 972881979761164350) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 990895283255083046) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404368996933625331722) (lf 11543085084) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16980091067) (lf 139654083887216) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 990896381156114446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211529)) (node (node (lf 88858040197222780681601030) (lf 1080989262411497500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 124805308178464) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 990882088041611286) (lf 1958059) (lf 1958059)) (lf 3506491))) (node (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 14630469686) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080978823360086160) (lf 1022425978070679588) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056437) (lf 7010591498306157215776) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 13825531982) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 13825212494) (lf 34638441930803) (lf 34638441930803)) (node (lf 12765696388194831515674) (lf 138003474939984) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 7305766433879904206896) (lf 1040507) (lf 1040507))) (node (node (lf 1279055281468424212) (lf 139646432886812) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 5570601027) (lf 1144027563506171982) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 990876590349172756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162391)) (node (node (lf 3825541157) (lf 112161729380396) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 1044959917650018318) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 7969840199041750106134) (lf 8389500973) (lf 8389500973)) (lf 3440973))) (node (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 62125695672337) (lf 1035945568885194806) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327403610181) (lf 1022418282294476848) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389599349) (lf 7305793446681575456800) (lf 8389599349) (lf 8389599349))) (node (node (lf 47832447000599) (lf 16912539772) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405189058262794264) (lf 119861129461846) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114554575) (lf 7305586271203111387150) (lf 17114554575) (lf 17114554575)) (node (lf 16980484285) (lf 990906279579484216) (lf 16980484285) (lf 16980484285))) (node (node (lf 1564823) (lf 17046683676) (lf 1564823) (lf 1564823)) (node (lf 125907840344261) (lf 125351037239380) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835916005) (lf 7010510426915794632724) (lf 136904835916005) (lf 136904835916005)) (lf 3326241)) (node (node (lf 3154485291) (lf 94564443127852) (lf 3154485291) (lf 3154485291)) (node (lf 1495254455284244548) (lf 1022407285433204758) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 7584210991) (lf 8560009910810986151962) (lf 7584210991) (lf 7584210991)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 11677630510) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1022424877887946778) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 7231970438291049119770) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745239183) (lf 11543830572) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 1022421581634715708) (lf 16577650887) (lf 16577650887)) (node (lf 7986798679) (lf 1044956070835716132) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 1144034161180262490) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 17046683744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 7010555459613533536270) (lf 1859747) (lf 1859747)) (node (lf 17047716088) (lf 990910678431367236) (lf 17047716088) (lf 17047716088))) (node (node (lf 88255274378863047984037892) (lf 1117010363385823260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9298239996915272777818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 990910675210141716) (lf 811083) (lf 811083)) (lf 3309873))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 26941189349391) (lf 8412697177994545545262) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553310987325458780586000) (lf 1022425977802244128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 6789149504627947126816) (lf 974965) (lf 974965))) (node (node (lf 1450129) (lf 12482723845) (lf 1450129) (lf 1450129)) (node (lf 12685090965) (lf 117661435084876) (lf 12685090965) (lf 12685090965)) (node (lf 136903762043081) (lf 1044959920871243838) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130793) (lf 990899681301659686) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627475) (lf 11677319196) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 112156629172300) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1044956069359321102) (lf 57731273252903) (lf 57731273252903)) (lf 3326217)) (node (node (lf 127005338427555) (lf 1135033558256893980) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 1022407284896333838) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 6789194535126662774806) (lf 2056363) (lf 2056363)) (lf 3277117))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 96218744414351) (lf 16643981366) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107603027) (lf 1044959919126413348) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 7969822190140798730272) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 14630469639) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 136353267253326) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569931) (lf 138003475005528) (lf 14698569931) (lf 14698569931)) (node (lf 2089211) (lf 990899681972748336) (lf 2089211) (lf 2089211))) (node (node (lf 10805764239) (lf 1080966172666970140) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 9298239990318203011150) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 6493974571253223391252) (lf 57731273498697) (lf 57731273498697)) (lf 3293463)) (node (node (lf 7046897705) (lf 119858310889516) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1022413882368851988) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 990896381692985366) (lf 16175177933) (lf 16175177933)) (lf 3440975))) (node (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795126800) (lf 1117012562409111606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308436063486623764) (lf 1022424879364341808) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 8560172043696106668064) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044238889312262) (lf 113255335444487) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (node (lf 1761487) (lf 6936669404126758780942) (lf 1761487) (lf 1761487)) (node (lf 1720444884832141422) (lf 7969849227131725791292) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 53328528777241) (lf 1080976068271767580) (lf 53328528777241) (lf 53328528777241)) (node (lf 125358017388738) (lf 1035953265466703956) (lf 125358017388738) (lf 125358017388738)) (node (lf 136905372803301) (lf 7010555462912068419604) (lf 136905372803301) (lf 136905372803301)) (lf 3260709)) (node (node (lf 11745468587) (lf 8412697176895033917484) (lf 11745468587) (lf 11745468587)) (node (lf 14832738507) (lf 1130507970141470742) (lf 14832738507) (lf 14832738507)) (node (lf 8523735119) (lf 6494001596149522546714) (lf 8523735119) (lf 8523735119)) (lf 3178841)))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 12684992683) (lf 125356003328046) (lf 12684992683) (lf 12684992683)) (node (lf 16040714439) (lf 124809334964250) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 8560136011600552755226) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 11678048302) (lf 1187857) (lf 1187857)) (node (lf 1532083) (lf 8855364999165921312826) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 1022431477239513148) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8560081975002093977638) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458905) (lf 131948912312327) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 7305739393590442262542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195139) (lf 990910678565584966) (lf 3195139) (lf 3195139))) (node (node (lf 11611185315) (lf 1035947767908483100) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 1135032458745249888) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 990876590483390486) (lf 1958125) (lf 1958125)) (lf 3227961))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 1144009971320225838) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595533) (lf 124809335013408) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 990883188224344096) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 927843786880041018) (lf 14027202705) (lf 14027202705)) (node (lf 12684927125) (lf 126457528238156) (lf 12684927125) (lf 12684927125)) (node (lf 136354006220952) (lf 124809335308356) (lf 136354006220952) (lf 136354006220952)) (node (lf 16712114393) (lf 7010591507102250238000) (lf 16712114393) (lf 16712114393))) (node (node (lf 14698373275) (lf 113254932594716) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 1144026463994544204) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 7969669061156398088212) (lf 131407277777095) (lf 131407277777095)) (lf 3293455)) (node (node (lf 1035923583082487942) (lf 1144052852273938460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 1022421578547707918) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 990888685111476246) (lf 7584194661) (lf 7584194661)) (lf 3195205))) (node (node (node (lf 1646745) (lf 3506553) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1080977167783411766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586627) (lf 1022421580158320678) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 7674692299359418548256) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 15301640199) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 14630469716) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053766861) (lf 6051198666989325418510) (lf 139103053766861) (lf 139103053766861)) (node (lf 1711436586065756268) (lf 7010609525898806263864) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1564833) (lf 14362001436) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1026938369496236116) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7969714097152671875092) (lf 66528037642341) (lf 66528037642341)) (lf 3277083)) (node (node (lf 15637749927) (lf 131952938975276) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 1022425976996937748) (lf 14698504387) (lf 14698504387)) (node (lf 15906676909) (lf 990910675344359446) (lf 15906676909) (lf 15906676909)) (lf 3293521))) (node (node (node (lf 13758734481) (lf 3539327) (lf 13758734481) (lf 13758734481)) (node (lf 97318524526737) (lf 1144039658134208566) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106488855) (lf 138003474677808) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 8560181050895361425440) (lf 2040053) (lf 2040053))) (node (node (lf 2214797335) (lf 1144027564110495822) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 14630518874) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 990876589946519566) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902529086) (lf 990906279847919676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455625232) (lf 1026933971449659420) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 1080990361923141716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 6936804515414115024916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211559)) (node (node (lf 11745452195) (lf 9298239971626505338924) (lf 11745452195) (lf 11745452195)) (node (lf 15906513101) (lf 1022435872735952918) (lf 15906513101) (lf 15906513101)) (node (lf 17114734831) (lf 990883187821690906) (lf 17114734831) (lf 17114734831)) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 6862972516324592599178) (lf 1116988373153005614) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1022407285701640218) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 990888685379911706) (lf 16040911023) (lf 16040911023))) (node (node (lf 13691617424) (lf 1105948) (lf 13691617424) (lf 13691617424)) (node (lf 132503030833297) (lf 113262180548666) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748119) (lf 1022424879901212728) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 8560262115688654241824) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 136347495596039) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 138553095848026) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 7674566188674247294990) (lf 1859683) (lf 1859683)) (node (lf 2089151) (lf 7969930293024530235454) (lf 2089151) (lf 2089151))) (node (node (lf 11208532131) (lf 126450682986524) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1144052852273938516) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 7674692292762348781588) (lf 909421) (lf 909421)) (lf 3457325))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 130304812916909) (lf 139649654702126) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412365) (lf 1022413883174158368) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177937) (lf 990906277566218266) (lf 16175177937) (lf 16175177937))) (node (node (lf 5436088337) (lf 442373) (lf 5436088337) (lf 5436088337)) (node (lf 12685090995) (lf 1135009369001033786) (lf 12685090995) (lf 12685090995)) (node (lf 53332287348761) (lf 1044959920737026108) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050661371723990) (lf 7010609516003201613862) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 50031738724379) (lf 50031738724379)) (node (lf 1423171021246398492) (lf 139653412798566) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 128108474179749) (lf 990895281644470286) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 1044956074325377112) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284316102818) (lf 138546787385372) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352521) (lf 9298240003512342544486) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 7010483406417541988374) (lf 1958115) (lf 1958115)) (lf 3391803))) (node (node (node (lf 335889) (lf 3359091) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 13825065014) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080978823360118984) (lf 1022418281489170468) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 679987) (lf 7969786161343779700768) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 1144016568994218042) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476094877844) (lf 13825114190) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1558312547387064394) (lf 1044959921408114758) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 136904835801273) (lf 7674692308155511570480) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477275) (lf 126450682740764) (lf 33537319477275) (lf 33537319477275)) (node (lf 139650796044462) (lf 9150621000632472748108) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 7010456383720266088468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277077)) (node (node (lf 3825541159) (lf 102266124582956) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022435872199081998) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 8560117995003019984918) (lf 7315693645) (lf 7315693645)) (lf 3342663))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (node (lf 26941189365801) (lf 136347495596086) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 1022435873809694758) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7674701306558673305632) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 16107233392) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 16643981396) (lf 66524279136281) (lf 66524279136281)) (node (lf 14698602703) (lf 5903633721598635327502) (lf 14698602703) (lf 14698602703)) (node (lf 16980549853) (lf 7969849224932702535736) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564827) (lf 16107044892) (lf 1564827) (lf 1564827)) (node (lf 97926681115941660810297348) (lf 119853210615892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 7010501419716539875348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244321)) (node (node (lf 15637815465) (lf 927836086876094508) (lf 15637815465) (lf 15637815465)) (node (lf 1495239061920104516) (lf 1044959918052671508) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7584211047) (lf 7010483408616565243930) (lf 7584211047) (lf 7584211047)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 11068532859376786292772) (lf 8412553062806469427246) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12322920481182758551566) (lf 1022420479841370138) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 7969822186842263846938) (lf 1974385) (lf 1974385))) (node (node (lf 9961593089371192508422) (lf 126450682527751) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961229026328720) (lf 12483035194) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 124809335210040) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 7674701308757696561188) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 1035945571099918422) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276715) (lf 16107044960) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876195) (lf 7674593210272011567118) (lf 1876195) (lf 1876195)) (node (lf 16980582641) (lf 990900782826569796) (lf 16980582641) (lf 16980582641))) (node (node (lf 8338730055520019054755) (lf 117654187327516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1135026961187078234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 990896381558767636) (lf 909411) (lf 909411)) (lf 3211569))) (node (node (node (lf 565253) (lf 3309929) (lf 565253) (lf 565253)) (node (lf 15906349229) (lf 927837187193028654) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192781) (lf 1022421579755667488) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 6789140497428692369440) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 9060483126) (lf 11879456911) (lf 11879456911)) (node (lf 12685041813) (lf 9372026955618059157562) (lf 12685041813) (lf 12685041813)) (node (lf 103971162662587912732344344) (lf 1022435875420307518) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164280) (lf 7674701309857208188966) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10404369013426366930962) (lf 94564442800156) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074083391570215076) (lf 990900779202691086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227913)) (node (node (lf 88859811084653856798556166) (lf 1117018059967332380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 124805710831654) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 6936723451720333836310) (lf 1859787) (lf 1859787)) (lf 3522875))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 786486) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823225868432) (lf 1022431475628900388) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 7231952427191074488352) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 688133) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 125358150811726) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832853203) (lf 1044959922079203408) (lf 14832853203) (lf 14832853203)) (node (lf 1007707) (lf 7674701315354766327856) (lf 1007707) (lf 1007707))) (node (node (lf 10805797007) (lf 12482723868) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 8855419053356566134862) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 8559982885914686996500) (lf 1908841) (lf 1908841)) (lf 3211543)) (node (node (lf 7046766629) (lf 113261241024556) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1022401787740766228) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 990895282181341206) (lf 7315497005) (lf 7315497005)) (lf 3457357))) (node (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 1117010363385823286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 1022420481317765168) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 7674728328156437577760) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256632912558071889926) (lf 17046683653) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16711622825) (lf 14362083414) (lf 16711622825) (lf 16711622825)) (node (lf 1794255) (lf 990874390923231246) (lf 1794255) (lf 1794255)) (node (lf 16980353213) (lf 990910677626060856) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564815) (lf 112156629106716) (lf 1564815) (lf 1564815)) (node (lf 112163609419970) (lf 126450683084884) (lf 112163609419970) (lf 112163609419970)) (node (lf 136905372803303) (lf 7674593213570546450452) (lf 136905372803303) (lf 136905372803303)) (lf 3178789)) (node (node (lf 3959791659) (lf 1035922479140995116) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 1022408384944848918) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735143) (lf 6789140494130157486106) (lf 8523735143) (lf 8523735143)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 1138823) (lf 1138823)) (node (lf 103915728511147) (lf 117659421818926) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448463) (lf 1022425977399590938) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510992464) (lf 7674692296060883664922) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745222795) (lf 94563637493767) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (node (lf 14430036119) (lf 1130507972691607612) (lf 14430036119) (lf 14430036119)) (node (lf 7986798647) (lf 6789194543922755797030) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 125351037239303) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 126459138850916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (node (lf 17047716080) (lf 8560262135479863541828) (lf 17047716080) (lf 17047716080))) (node (node (lf 10773348921001831055364) (lf 1144031961552699420) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 9372026973210245202010) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1044956069761974292) (lf 811051) (lf 811051)) (lf 3424567))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 8855419035764380090414) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 1022431475360464928) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 6936723457217891975200) (lf 958563) (lf 958563))) (node (node (lf 1712273) (lf 12482723847) (lf 1712273) (lf 1712273)) (node (lf 12416491669) (lf 119860458373196) (lf 12416491669) (lf 12416491669)) (node (lf 136903762043033) (lf 1022425980218163268) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130777) (lf 990906278371524646) (lf 16712130777) (lf 16712130777))) (node (node (lf 14698111123) (lf 1026916379263352860) (lf 14698111123) (lf 14698111123)) (node (lf 34638576148527) (lf 1026932871938080844) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 5903633724897170210836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162383)) (node (node (lf 783718705347707014) (lf 1117024657037197340) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 1022408384407977998) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7010555464011580047382) (lf 1663147) (lf 1663147)) (lf 3309885))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 131403384938639) (lf 16912449590) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933443) (lf 1022413883576811558) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 990893083829141536) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 786437) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 138552290541646) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569883) (lf 1044959922616074328) (lf 14698569883) (lf 14698569883)) (node (lf 2056411) (lf 990906279042613296) (lf 2056411) (lf 2056411))) (node (node (lf 12819112087) (lf 13690830876) (lf 12819112087) (lf 12819112087)) (node (lf 14161600707) (lf 9372026966613175435342) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 6789122476433113088020) (lf 57731273498665) (lf 57731273498665)) (lf 3326231)) (node (node (lf 11342766245) (lf 11543511084) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022420479438716948) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 990899680227917846) (lf 16175177901) (lf 16175177901)) (lf 3457359))) (node (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 138546787385398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308434414017740820) (lf 1022431476434206768) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 7674737335355692335136) (lf 7852564565) (lf 7852564565))) (node (node (lf 963853893275631750) (lf 981897977524863054) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 136353804124246) (lf 34638710399003) (lf 34638710399003)) (node (lf 2089175) (lf 7010456380421731205134) (lf 2089175) (lf 2089175)) (node (lf 14093884496544902529086) (lf 990896384243122236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528777233) (lf 1117004865827602460) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 1080989262411497556) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 7674638249566820237332) (lf 132506789388489) (lf 132506789388489)) (lf 3309861)) (node (node (lf 11611234467) (lf 1080958476085887020) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1022424877619511318) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 7010510430214329516058) (lf 8523735087) (lf 8523735087)) (lf 3227993)))) (node (node (node (node (lf 1335435) (lf 3506533) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 126455514972206) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893165199) (lf 138003474497562) (lf 13893165199) (lf 13893165199)) (node (lf 132507192074417) (lf 7674701303260138422298) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 95666572099630) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 963872580610719802) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 972880880249536572) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 6936804525309719674918) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942553) (lf 139646433230853) (lf 14563942553) (lf 14563942553)) (node (lf 33539064438813) (lf 139653278580836) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280612) (lf 7674674275065304383502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 8560262136579375169606) (lf 3227907) (lf 3227907))) (node (node (lf 15369281699) (lf 1080983764853276700) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 1080990361923141728) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 6125039690877872898070) (lf 1941731) (lf 1941731)) (lf 3277113))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 12482723894) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595529) (lf 138003474546720) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 6789194540624220913696) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 102263641767994) (lf 1204243) (lf 1204243)) (node (lf 16443023509) (lf 131955086458956) (lf 16443023509) (lf 16443023509)) (node (lf 1117012018962432152) (lf 1044959921273897028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114361) (lf 7674674293757002055728) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073868947) (lf 117653515976732) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 8486529206778466173004) (lf 12819325103) (lf 12819325103)) (node (lf 135805324288199) (lf 990874391325884436) (lf 135805324288199) (lf 135805324288199)) (lf 3326223)) (node (node (lf 1035923583015338118) (lf 95669054717996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1130507969604599822) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 6936804516513626652694) (lf 8389533805) (lf 8389533805)) (lf 3227973))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1117005965339246646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1130507971215212582) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 7969840204539308245024) (lf 2056403) (lf 2056403))) (node (node (lf 10182728842672787832836) (lf 15301927012) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855654) (lf 786516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832845004) (lf 6124985643284297842702) (lf 14832845004) (lf 14832845004)) (node (lf 14020088513050675347516) (lf 7674692312553558081592) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819062935) (lf 14630469660) (lf 12819062935) (lf 12819062935)) (node (lf 55531042054213) (lf 1035945568885194836) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 990879888884105236) (lf 66527500738633) (lf 66527500738633)) (lf 3375389)) (node (node (lf 11879653541) (lf 136350985551916) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1022431474555158548) (lf 14698504331) (lf 14698504331)) (node (lf 16980484301) (lf 1044956069896192022) (lf 16980484301) (lf 16980484301)) (lf 3342673))) (node (node (node (lf 11543904394) (lf 1105925) (lf 11543904394) (lf 11543904394)) (node (lf 132503030849709) (lf 1135033558256894006) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419557713788998) (lf 1044959919931719728) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 7969930276531855818784) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 117653516222471) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 125358956118106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556769360) (lf 6125039686479826386958) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089207) (lf 8560226102284798001212) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164750401552) (lf 1144027563506122780) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217785703672605851654) (lf 1117019159478976596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 7010591491709087449108) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227943)) (node (node (lf 12550791339) (lf 837765192095285294) (lf 12550791339) (lf 12550791339)) (node (lf 14832738501) (lf 124809334931478) (lf 14832738501) (lf 14832738501)) (node (lf 16175194319) (lf 6936768489915630878746) (lf 16175194319) (lf 16175194319)) (lf 3391835))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 102266258800686) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022408385213284378) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 6936804518712649908250) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 5637373957) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 12482936890) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384967) (lf 1022425979412856888) (lf 14564384967) (lf 14564384967)) (node (lf 8121147495) (lf 1044956070567280672) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 139647037456468) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 7969714093854136991758) (lf 827491) (lf 827491)) (node (lf 17114833145) (lf 990906279982137406) (lf 17114833145) (lf 17114833145))) (node (node (lf 11476967587) (lf 131948912214044) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 8412697199984778100822) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 990895282047123476) (lf 893027) (lf 893027)) (lf 3457327))) (node (node (node (lf 873787397950750854) (lf 3539303) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15906250925) (lf 7600977388355065577518) (lf 15906250925) (lf 15906250925)) (node (lf 62127843434573) (lf 1130500274231050272) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177905) (lf 990910675612794906) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436219409) (lf 442375) (lf 5436219409) (lf 5436219409)) (node (lf 12416606373) (lf 1144016568389992506) (lf 12416606373) (lf 12416606373)) (node (lf 66526963769429) (lf 1022424880303865918) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 7674692302657953431590) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707979) (lf 1144046255808168048) (lf 50031738707979) (lf 50031738707979)) (node (lf 1423205656064000028) (lf 136355548954736) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 9003074085041039229124) (lf 8560136005003482988558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3383707)) (node (node (lf 1368103) (lf 139646433230876) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 9372026979807314968678) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 7969714098252183502870) (lf 2056431) (lf 2056431)) (lf 3440955))) (node (node (node (lf 598033) (lf 3391859) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 688182) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 1022420480512458788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 990888685782564896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 13825064965) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675118133396) (lf 117661569302606) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1558312547387064346) (lf 1022435876628267088) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 9187586568371679461560) (lf 7969840213335401267248) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537051025429) (lf 131948911968284) (lf 33537051025429) (lf 33537051025429)) (node (lf 4765294659) (lf 963883575726997582) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 7231817312605183361044) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293461)) (node (node (lf 7046766631) (lf 837764095133827116) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 124809334865934) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7010609507207108591638) (lf 7315693613) (lf 7315693613)) (lf 3375437))) (node (node (node (lf 1171595) (lf 3441021) (lf 1171595) (lf 1171595)) (node (lf 62125695688749) (lf 138546787287094) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380672499858) (lf 124809335062566) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 7969849211738563002400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10201768082) (lf 16643981317) (lf 10201768082) (lf 10201768082)) (node (lf 1405154423445192728) (lf 16912449620) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17114554583) (lf 6124994650483552600078) (lf 17114554583) (lf 17114554583)) (node (lf 16980549821) (lf 990896383974686776) (lf 16980549821) (lf 16980549821))) (node (node (lf 12819030159) (lf 16643981340) (lf 12819030159) (lf 12819030159)) (node (lf 97926681115943860034904068) (lf 1117012562409111636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205353373736) (lf 7231862348601457147924) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277089)) (node (node (lf 15637881001) (lf 927836087681400876) (lf 15637881001) (lf 15637881001)) (node (lf 1495254455284244554) (lf 1022401787874983958) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 8523751535) (lf 7674566195271317061658) (lf 8523751535) (lf 8523751535)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (node (lf 11068532865974057410602) (lf 112161863598126) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027448519) (lf 1022421579353014298) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 990893083426488346) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81605370723237347941498886) (lf 837764097751072812) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026295952) (lf 125356808634426) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134471) (lf 138003474743352) (lf 14430134471) (lf 14430134471)) (node (lf 8523800663) (lf 990896382632509476) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 119855827910746) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 16643981408) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 7969741115451901263886) (lf 1892579) (lf 1892579)) (node (lf 139654890193136) (lf 7969930296323065118788) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 1351717) (lf 1026938369496236060) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8486529214475047567450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 990899680093700116) (lf 909387) (lf 909387)) (lf 3244337))) (node (node (node (lf 122887) (lf 3342697) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 95663954755630) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 1130507970812559392) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174948529) (lf 990882088712699936) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940559) (lf 126452897726518) (lf 14026940559) (lf 14026940559)) (node (lf 12013838485) (lf 113263388508236) (lf 12013838485) (lf 12013838485)) (node (lf 103972048106303450790821912) (lf 124809335259198) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466033208) (lf 7969849215037097885734) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10404369013426366930954) (lf 1080958476085461020) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 139654620758136) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 990906276760911886) (lf 1892455) (lf 1892455)) (lf 3260681)) (node (node (lf 88859811120685952419553286) (lf 1080990361923141660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 1022399588314824718) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 7674593214670058078230) (lf 1859755) (lf 1859755)) (lf 3195197))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 15301640246) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1022435873675477028) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7305739403486046912544) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 14362001413) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 126457662455886) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853195) (lf 120960775381080) (lf 14832853195) (lf 14832853195)) (node (lf 1007675) (lf 7969849220534656024624) (lf 1007675) (lf 1007675))) (node (node (lf 12819112091) (lf 981886979388424220) (lf 12819112091) (lf 12819112091)) (node (lf 13624713411) (lf 1080977167783559246) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 6051252713483388846100) (lf 62129454243941) (lf 62129454243941)) (lf 3227927)) (node (node (lf 3825606697) (lf 11543412780) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 1022405086275698708) (lf 13758980291) (lf 13758980291)) (node (lf 16175177957) (lf 7674701301061115166742) (lf 16175177957) (lf 16175177957)) (lf 3490125))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795126824) (lf 1135024762163740726) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12544308436063486623812) (lf 1022421580829409328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131093) (lf 7969876233336327274528) (lf 8121131093) (lf 8121131093))) (node (node (lf 10256777027746147745798) (lf 17046683655) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622809) (lf 125358687682646) (lf 16711622809) (lf 16711622809)) (node (lf 2089179) (lf 6125012664882062114830) (lf 2089179) (lf 2089179)) (node (lf 9335178535360133824700) (lf 1044956072177893432) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771900466610318) (lf 1026932871938015260) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026932878649893058) (lf 138546787385428) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835915977) (lf 990883187419037716) (lf 136904835915977) (lf 136904835915977)) (lf 3195173)) (node (node (lf 3959808043) (lf 8412679162496524402732) (lf 3959808043) (lf 3959808043)) (node (lf 14027432139) (lf 1022418280549646358) (lf 14027432139) (lf 14027432139)) (node (lf 7449927759) (lf 7674584209669826576410) (lf 7449927759) (lf 7449927759)) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 11879686315) (lf 119858445107246) (lf 11879686315) (lf 11879686315)) (node (lf 13893198023) (lf 1022431474957811738) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992432) (lf 7969840201240773361690) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892968591) (lf 11677319173) (lf 13892968591) (lf 13892968591)) (node (lf 3959840803) (lf 138550948364346) (lf 3959840803) (lf 3959840803)) (node (lf 16577650839) (lf 1022424880169648188) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 7010555472807673069606) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 126450683084807) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 131956697071716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 7969786151448175050766) (lf 57731139018789) (lf 57731139018789)) (node (lf 17047683312) (lf 7969930297422576746566) (lf 17047683312) (lf 17047683312))) (node (node (lf 10773348923201055662084) (lf 119853210615836) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4899528773) (lf 1035953265466703968) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7674539171474529533974) (lf 614443) (lf 614443)) (lf 3522871))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 1080959575597514798) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461298454544) (lf 972865487086747680) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 7674593220167616217120) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 16443187365) (lf 13690994764) (lf 16443187365) (lf 16443187365)) (node (lf 136354006221000) (lf 1022431477776384068) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130745) (lf 990910676418101286) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627467) (lf 102258474139676) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 1035940071327039564) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 6789077440436839301140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 1135039055815114780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1022413881966198798) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 7231916392896497319958) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3350935))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 17046683702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 1022418281623388198) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 7010609512704666730528) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1106016) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680279) (lf 139651802185806) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698504347) (lf 127558584336488) (lf 14698504347) (lf 14698504347)) (node (lf 2056379) (lf 990910677089189936) (lf 2056379) (lf 2056379))) (node (node (lf 1319063) (lf 13825064988) (lf 1319063) (lf 1319063)) (node (lf 14161633475) (lf 9372081009808703979598) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 7010483405318030360596) (lf 66528037642343) (lf 66528037642343)) (lf 3162395)) (node (node (lf 11879653543) (lf 125355869110316) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 1130507970007253012) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 990900779739562006) (lf 16980484325) (lf 16980484325)) (lf 3244369))) (node (node (node (lf 11611021451) (lf 3473791) (lf 11611021451) (lf 11611021451)) (node (lf 11216124826914660876304) (lf 139646433230902) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486509076) (lf 972874283179769904) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980582645) (lf 7969885240535582031904) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 1026933971449659399) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 138552827412566) (lf 33539064487963) (lf 33539064487963)) (node (lf 2089167) (lf 7674539167076483022862) (lf 2089167) (lf 2089167)) (node (lf 1720444884832141374) (lf 990900782289698876) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1297054836503805968) (lf 113255335444508) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 47834058006599) (lf 1117018059967332436) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 7969786154746709934100) (lf 136905372803273) (lf 136905372803273)) (lf 3326245)) (node (node (lf 12550774955) (lf 1135001672419639340) (lf 12550774955) (lf 12550774955)) (node (lf 14027432133) (lf 1022425977131155478) (lf 14027432133) (lf 14027432133)) (node (lf 7449731119) (lf 7674593216869081333786) (lf 7449731119) (lf 7449731119)) (lf 3277145)))) (node (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 131953073193006) (lf 11879686309) (lf 11879686309)) (node (lf 16040714383) (lf 1044959918455324698) (lf 16040714383) (lf 16040714383)) (node (lf 16175194321) (lf 7969849208440028119066) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473615) (lf 1080959575597105157) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 102261024522298) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 1022435875286089788) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 7674674288259443916838) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 139647037456480) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 131956831289446) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598382910851810972958756) (lf 7010609502809062080526) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326211) (lf 990910679236673616) (lf 3326211) (lf 3326211))) (node (node (lf 11611218085) (lf 125351037239324) (lf 11611218085) (lf 11611218085)) (node (lf 5436416069) (lf 1135033558256894048) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 6493974572352735019030) (lf 2056429) (lf 2056429)) (lf 3309881))) (node (node (node (lf 139271) (lf 3441009) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169870) (lf 102261024309302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 1044959918857977888) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 6936768493214165762080) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 981886982408585274) (lf 1543675923) (lf 1543675923)) (node (lf 846777896962130068) (lf 136353133035596) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1117012018962432152) (lf 1022431477910601798) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712016089) (lf 990893084902883376) (lf 16712016089) (lf 16712016089))) (node (node (lf 120409073868939) (lf 119852807667740) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866543) (lf 8855464088253328293964) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 5903651739295679725588) (lf 128108608413863) (lf 128108608413863)) (lf 3178773)) (node (node (lf 1384489) (lf 8412499018511429255212) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1022424877082640398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194637) (lf 7674674279463350894614) (lf 7584194637) (lf 7584194637)) (lf 3293509))) (node (node (node (lf 900812294652559494) (lf 3219847) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 8781505959783715618958) (lf 1135020364117164086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1022424878693253158) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 990895282852429856) (lf 2056371) (lf 2056371))) (node (node (lf 83418980732527781374738436) (lf 15435874309) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730988573316399126) (lf 15301640276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16913244378) (lf 7010429358823966933006) (lf 16913244378) (lf 16913244378)) (node (lf 1711436586065756220) (lf 7969840217733447778360) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269911) (lf 786460) (lf 1269911) (lf 1269911)) (node (lf 55531042086981) (lf 1080981565829988436) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 8560009907512451268628) (lf 66527500738601) (lf 66527500738601)) (lf 3440925)) (node (node (lf 12416524453) (lf 138550008840236) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 1022435872601735188) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484269) (lf 6493974574551758274586) (lf 16980484269) (lf 16980484269)) (lf 3375445))) (node (node (node (lf 13691388042) (lf 102258473926663) (lf 13691388042) (lf 13691388042)) (node (lf 132503030849705) (lf 1135039055815114806) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104419557713788950) (lf 1022420481854636088) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072821) (lf 990906277968871456) (lf 2072821) (lf 2072821))) (node (node (lf 5972893719) (lf 6443139077) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 126458467762266) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556769312) (lf 6493974567954688507918) (lf 193520556769312) (lf 193520556769312)) (node (lf 17114783935) (lf 990910677894496316) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805772432) (lf 117653516222492) (lf 10805772432) (lf 10805772432)) (node (lf 98531217821732469624815622) (lf 1135033558256894036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 7674674278363839266836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260711)) (node (node (lf 11745452171) (lf 11677384750) (lf 11745452171) (lf 11745452171)) (node (lf 15906480325) (lf 138003474464790) (lf 15906480325) (lf 15906480325)) (node (lf 16175194287) (lf 7010555466210603302938) (lf 16175194287) (lf 16175194287)) (lf 3440987))))) (node (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 26941055131685) (lf 837765193840148526) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 1022413882771505178) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 7010591495007622332442) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863553039) (lf 5637373959) (lf 43433863553039) (lf 43433863553039)) (node (lf 1080961229026328744) (lf 117660227125306) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16577667287) (lf 1022431476971077688) (lf 16577667287) (lf 16577667287)) (node (lf 8121147479) (lf 990888686051000356) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 117656804655190) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 15301640288) (lf 103916399648923) (lf 103916399648923)) (node (lf 843875) (lf 990879888481452046) (lf 843875) (lf 843875)) (node (lf 17114833137) (lf 990910678028714046) (lf 17114833137) (lf 17114833137))) (node (node (lf 11476983971) (lf 136347495596060) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1135024762163822678) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 8560136008302017871892) (lf 893003) (lf 893003)) (lf 3522863))) (node (node (node (lf 172037) (lf 3211625) (lf 172037) (lf 172037)) (node (lf 12684992677) (lf 918829987938271278) (lf 12684992677) (lf 12684992677)) (node (lf 53331750412361) (lf 1022418281220735008) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175145169) (lf 1044956070164627482) (lf 16175145169) (lf 16175145169))) (node (node (lf 1187983) (lf 1105974) (lf 1187983) (lf 1187983)) (node (lf 12416606357) (lf 8855464078357723643962) (lf 12416606357) (lf 12416606357)) (node (lf 66526963769417) (lf 1022431477373730878) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 7969840207837843128358) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10404224881745549475850) (lf 94561624227868) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107373) (lf 138554572243056) (lf 12685107373) (lf 12685107373)) (node (lf 9003074085041039229092) (lf 7969849201842958352398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178761)) (node (node (lf 56628540203047) (lf 1035953265466703900) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 9372081023002843512934) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 990879889018322966) (lf 1958091) (lf 1958091)) (lf 3473723))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 14362001462) (lf 105015240155303) (lf 105015240155303)) (node (lf 1080978823360118928) (lf 1022424878559035428) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023669) (lf 6936804522011184791584) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 13825064967) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675520786580) (lf 119860592590926) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1558312547386998810) (lf 124809335406672) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1024123) (lf 990895283926171696) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477269) (lf 138546787041308) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033730115) (lf 1135020364117213262) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 7674539170375017906196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326229)) (node (node (lf 3288670245) (lf 8855274919476792344620) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 138003474399246) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 7674692293861860409366) (lf 8389501005) (lf 8389501005)) (lf 3391821))) (node (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 62125695672361) (lf 117654187327542) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972369477) (lf 1044959919260631078) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 990896382364074016) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 16912449541) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750265880) (lf 17046683732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794263) (lf 6936651389728249266190) (lf 1794263) (lf 1794263)) (node (lf 16980484317) (lf 7969885253729721565240) (lf 16980484317) (lf 16980484317))) (node (node (lf 1237135) (lf 16912449564) (lf 1237135) (lf 1237135)) (node (lf 125907840311491) (lf 1135026961187029076) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 990882087907393556) (lf 132506789404901) (lf 132506789404901)) (lf 3293473)) (node (node (lf 1400875) (lf 963864884029325356) (lf 1400875) (lf 1400875)) (node (lf 1495254455082893380) (lf 1022405086409916438) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7584211023) (lf 990879889286758426) (lf 7584211023) (lf 7584211023)) (lf 3359063)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 11068532865973856059428) (lf 113261375242286) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912858267791) (lf 1130507970409906202) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 7010609509406131847194) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961593105863934074886) (lf 11543085061) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1080961228892078224) (lf 126456320278586) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134423) (lf 1044959920468590648) (lf 14430134423) (lf 14430134423)) (node (lf 8523800631) (lf 990899681167441956) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 1080983766396960858) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 16912449632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 990883187016384526) (lf 1859779) (lf 1859779)) (node (lf 139654890193136) (lf 8560226106682844512324) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 10773096719422698307588) (lf 1035945568885194780) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093574) (lf 8855464095949909688410) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 990906277163565076) (lf 909355) (lf 909355)) (lf 3260721))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 1135002771931168814) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 1022424878290599968) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 6494001599448057430048) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1319057) (lf 139647037456438) (lf 1319057) (lf 1319057)) (node (lf 12685090981) (lf 13690896460) (lf 12685090981) (lf 12685090981)) (node (lf 103972048137830297584074776) (lf 138003474792510) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496542763149099064) (lf 990896382766727206) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10404369013426299748362) (lf 1135001672419213340) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 138551150198956) (lf 139654889193596) (lf 138551150198956) (lf 138551150198956)) (node (lf 65427989127207) (lf 990910674807488526) (lf 65427989127207) (lf 65427989127207)) (lf 3293449)) (node (node (lf 127005338443943) (lf 1117019159478976540) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 1022405085873045518) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 990883187553255446) (lf 2056395) (lf 2056395)) (lf 3244349))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 105015105904807) (lf 16107044918) (lf 105015105904807) (lf 105015105904807)) (node (lf 5839167571) (lf 124809335046180) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7674674284960909033504) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 14630469637) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 131955220676686) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853147) (lf 124809335472216) (lf 14832853147) (lf 14832853147)) (node (lf 2072827) (lf 990896383437815856) (lf 2072827) (lf 2072827))) (node (node (lf 1319067) (lf 102261024309276) (lf 1319067) (lf 1319067)) (node (lf 14161584323) (lf 1135020364117311566) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 6125039689778361270292) (lf 66527500755045) (lf 66527500755045)) (lf 3277079)) (node (node (lf 7046832169) (lf 117659287601196) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 1022408384810631188) (lf 14698520779) (lf 14698520779)) (node (lf 16980517101) (lf 7969849206241004863510) (lf 16980517101) (lf 16980517101)) (lf 3408207))) (node (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 1080983764853276726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544182333624451366932) (lf 1130507971886301232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566565) (lf 990899680899006496) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546404981246148614) (lf 17046757502) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136351858360472) (lf 126458199326806) (lf 136351858360472) (lf 136351858360472)) (node (lf 17114521807) (lf 6493947546356924235790) (lf 17114521807) (lf 17114521807)) (node (lf 2089087) (lf 7674701321951836094524) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1035940071326973980) (lf 1318945) (lf 1318945)) (node (lf 125357748953282) (lf 139646433230932) (lf 125357748953282) (lf 125357748953282)) (node (lf 136904835915945) (lf 6936768486617095995412) (lf 136904835915945) (lf 136904835915945)) (lf 3227941)) (node (node (lf 90067113590792198824411146) (lf 981879283209945132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980293) (lf 1022420479572934678) (lf 13758980293) (lf 13758980293)) (node (lf 7449927727) (lf 990882088310046746) (lf 7449927727) (lf 7449927727)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 11677728814) (lf 11611234469) (lf 11611234469)) (node (lf 13893197967) (lf 1022435873004388378) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510795824) (lf 990895282449776666) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842263877932630150) (lf 11677319175) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 139650460008506) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 1022425979681292348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 990888686185218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877013) (lf 131948912312325) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 136354743648356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 64328208785445) (lf 990888684574605326) (lf 64328208785445) (lf 64328208785445)) (node (lf 16913465584) (lf 990906280519008326) (lf 16913465584) (lf 16913465584))) (node (node (lf 11342749859) (lf 1026940568519524380) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 1080989262411497568) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 7969687076654419230742) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178809))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 1135002771931267118) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553901350691461164236816) (lf 1022435873407041568) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958515) (lf 7969741125347505913888) (lf 958515) (lf 958515))) (node (node (lf 14027071633) (lf 927843783054671877) (lf 14027071633) (lf 14027071633)) (node (lf 16443187349) (lf 125358016593996) (lf 16443187349) (lf 16443187349)) (node (lf 119311374549144) (lf 1022435875822960708) (lf 119311374549144) (lf 119311374549144)) (node (lf 16712114409) (lf 1044956070969933862) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 442396) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 1117004865827668044) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 7674521155976508391444) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260687)) (node (node (lf 1035920284480454790) (lf 1144050653250650140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 1022418280012775438) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 7305703369191469744150) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 112156629106742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1022420480646676518) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7305757417884556427296) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 15301640197) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 14362001492) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 5903624714399380570126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1044956071641022512) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 688156) (lf 1319055) (lf 1319055)) (node (lf 8338874188302428700867) (lf 117654187327572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 7674566191972782178324) (lf 62129454243913) (lf 62129454243913)) (lf 3244315)) (node (node (lf 12416524455) (lf 126455380754476) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1022424877485293588) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 990906277297782806) (lf 15906676941) (lf 15906676941)) (lf 3260753))) (node (node (node (lf 13758734475) (lf 3506559) (lf 13758734475) (lf 13758734475)) (node (lf 97318524526761) (lf 1035953265466703926) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 124809335144496) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 990900780410650656) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 1035941173053407310) (lf 1677910037) (lf 1677910037)) (node (lf 33539064422427) (lf 139652339056726) (lf 33539064422427) (lf 33539064422427)) (node (lf 139652608213198) (lf 7969687072256372719630) (lf 139652608213198) (lf 139652608213198)) (node (lf 1720444884832075838) (lf 7969930291925018607676) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10625756950164750401552) (lf 981897974504865820) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 1144039658134208596) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 990888684977258516) (lf 136905372803241) (lf 136905372803241)) (lf 3162407)) (node (node (lf 11611234443) (lf 8855464070661142249516) (lf 11611234443) (lf 11611234443)) (node (lf 14832771277) (lf 1022431474689376278) (lf 14832771277) (lf 14832771277)) (node (lf 16175194343) (lf 7969741122048971030554) (lf 16175194343) (lf 16175194343)) (lf 3342681)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 136351119769646) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 1022407286104293408) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194289) (lf 990896381961420826) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957263) (lf 1144009971924451374) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1080966172667183162) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 124809335242812) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 990893084231794726) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161576596) (lf 1035953267681312868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 136354877866086) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678058756990325784612) (lf 7674692289463813898254) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3416479) (lf 8560262142076933308496) (lf 3416479) (lf 3416479))) (node (node (lf 15369314469) (lf 126450683084828) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 1144052852273938528) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 6789122477532624715798) (lf 1941707) (lf 1941707)) (lf 3326265))) (node (node (node (lf 335877) (lf 3457393) (lf 335877) (lf 335877)) (node (lf 91277957943849737030778894) (lf 1080966172666970166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 1022408385884373028) (lf 132505178579145) (lf 132505178579145)) (node (lf 811091) (lf 7010555469509138186272) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1026922978682372154) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520901284) (lf 138552156323916) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 136354006106264) (lf 1022435875957178438) (lf 136354006106264) (lf 136354006106264)) (node (lf 16712016057) (lf 8560118009296671146032) (lf 16712016057) (lf 16712016057))) (node (node (lf 981886983751221386) (lf 6442893340) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 9150611993433217990732) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 6493947549655459119124) (lf 131407143297191) (lf 131407143297191)) (lf 3195157)) (node (node (lf 2751782949) (lf 11543167020) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022425976594284558) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 7969822184643240591382) (lf 7584194605) (lf 7584194605)) (lf 3342661))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 117653516222518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1022425978204897318) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 8560136014899087638560) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 16107044869) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 15435874388) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 990873291411587086) (lf 138553297944780) (lf 138553297944780)) (node (lf 1711436586065690684) (lf 990895284463042616) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12819062927) (lf 15301640220) (lf 12819062927) (lf 12819062927)) (node (lf 97926090784102505085681668) (lf 1117010363385823316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 6493992585651732906004) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178785)) (node (node (lf 15637749925) (lf 139649520484396) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 124809334915092) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 6789122479731647971354) (lf 15906480301) (lf 15906480301)) (lf 3391829))) (node (node (node (lf 112161729937546) (lf 229381) (lf 112161729937546) (lf 112161729937546)) (node (lf 132503030849681) (lf 1135043453861691446) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511405016791359471638) (lf 1022421581366280248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007269) (lf 8560226086891635212320) (lf 2007269) (lf 2007269))) (node (node (lf 2214797333) (lf 6443139079) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 131956025983066) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556703776) (lf 6789122473134578204686) (lf 193520556703776) (lf 193520556703776)) (node (lf 2089199) (lf 1044956072446328892) (lf 2089199) (lf 2089199))) (node (node (lf 1335331) (lf 6443139100) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1117024657037197396) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 990893083023835156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3162411)) (node (node (lf 12550758563) (lf 927837185984872494) (lf 12550758563) (lf 12550758563)) (node (lf 15906611405) (lf 1044959918186889238) (lf 15906611405) (lf 15906611405)) (node (lf 17114718439) (lf 7674638252865355120666) (lf 17114718439) (lf 17114718439)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p32032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe63fc886f100e13ea3e2c7c507c1417e3468fa28a4b142c33b85710a4920664208818a0bb17ac29947db8fae20dc3b2472b909e1cac02347698fb605dc3da8768a0b710d481dd03b008d40fe023903f031d416640b885710c9415e12381b48fe31fc43a4c85b0e91211643188450c894156023872b109e1e34139504b82ee412c3a6505385b208cc4fe473f90ba1cfa0bdc76302f51ce63c888050e71414605e80eca09f1e643c6479390ae1e4a423c857108e1912826c75f0e67216c39947f382ee1fcc825c84f0ec5411e8238a948fdb1a4423d87ed0a6541260b5841ea08f0cd452950458da61372821c7dd08e141060238191207f1db4394472d808e1cb43fa503d808e10dc81dc72b109e1f5281cc6d5065d40de01a825e8edf213c3b74801823a017237cc68d08ae131440088110f5221dc17e858f0df140d6110832ea0672c642e489d4a06307ac18e82fca05f09ec816c5fd04b540ae79786710b0e1b62814c1c7031d409e7fd84d70b6a118c230902583ee07cc012502385420a7c7e850218f561edc401501f8d9a0cd47fa4f559eaa1fe23f5c8570fd53d9636681231ec93e9e3db87aa90472104411486d8d9a0cd47d346f3870e150231ec86d0f421b24379863d05f1407640484fca0373d6c42f501984c2095a80bc4570985405602d828e8f8f1f1c809c86310113ebe2838faea0231a2c2f586f09ff716ac32f84d6901f203c7fd500f8b963d4a806cd8b028e399a7e9c439083d3ca636a8f27062a3ca414f82a11fa5402e2e787148eab216c3aa50098eca401e39680469e4f1b542d981ff04023c9a3ccc84f0f311e76402879ca00b115c23e50038a7a15fa392c7250de140062f286f0906720cc2cb4fa98ba60f547f8471f8e3e21823fdc4250c2d1c96365886d10e21c9438f885f0ff63ea42c386de9fff07ec2da4ffd90de1fe27fdc6cb098e13142c68fc88def1b2437b413d8daa080409e83149ff3202427f4ff78be21bda7fac68f0de9203e363886d10e21c9438f885f0ff63fd2390c721101d3e5e0238f9705d13fd626384c50b0e18d436c4fe78bca1a3c37844b9893611f225ac5c91fce1bc2145c4b500b212e2143c28b00a60a1a7f9c5f30d921a3c19c86f29fe317ec2da43d787ae0f4c0124fef8d921b647f6c7871fd71b2434585eb0de514de28385369fd30f2c7df4fe78f0e1b7a7f2c1d903a6149a7f1c50d0a2206d2370c6e1105f165c42f886f105d3f862e98e79045a09ec0da4fdf8e4220027eec6c91fb21b647edc85f0e4a1fe44368f449fb30f142f886c90c6218d4378844709853f5e43187fa9fa70f6c7e94fd580e604ec7e9c3d900493f461e883cd00493f3e3788447888e1fea7e6c32b0bba08b27e5c54d0a69208641088729f9318ec3784fc78a1e14440124fc58d1a1bc23e5c8410f953f0e430886310753f0679588389f7f177c7c54fbd8bca3eee36486f29f73142c33d85d50a4d3ede04a81fb0676096a7dac1fb04b51e1e7cf886c8e471c8c3c3482190ae20827d9c1ed04753ec60f48265047520c641885969f5f0ddc29b47ed904621043f64fad81620a327cec6f91f3a08ea7d5c5970ffe21044194fa98d96130c31a86dc9f4f0a4c17c42318b12165430b823108153e960f6829306013e8e227847a8de31b2437847c58ff221bc3e24fa18ff23e7e437885e8f0b21043c24f9d8f0a210443a4f9b8366180c0db4f99807206cc3018f6a9f2f1e6c396c8370e590b1e1a5838a857b0af432782c69f2b02d40be412d844201ea095c12d000e04aa064c0cb019219927c9c299061d3a0e2fe808300f6174403581fd0b69120624084870cc939ce7398e75072e39ea73fce7f1d060e9473d4e7f874e0e8c73f4e7387320e8c73944918a7a0ebc248453f8a1a14fc2da4f918306068a7c7c03b06a20f2c1c44e7983aa074c1164e718bae17442be4e699cd239e41ca8e709cd30e6c1d08e68882b10541a883889e4b3c947c6838f071a10341a584009f1b0ea41d584009e4b10547924f8b8daa07d42da4f85823a0eec7c24f89879616d2248c03909213e1e0e781cb1c513e1601c81d700b93e0e0e682e49f031b4c03d807d1eff07c42ef8f7d879e16d2248c1b700460e32246c491091a19927bdc3ab081a11227bcc62708953dde01d83af00b93dd6110828e9ee7089c03d4f7185de19e41624f6f80f601f42ef822c8b031afc31482ef00b216027b6c3b90d7e189c2c0476d90ba1db27b5c1d30072060c0db4f69807207540dc4f678e4a217c3704f6585fe190c2644f63877201727b0c051096d3d7e227849b08f53d76099813700493d6e43787a09eb31b24149868f06023cf43794f579e8213ea7aac86f100d111e38f88708887110c02a84469ea7108c1e083e49ea3108c27f4f4f812a096a3d1c6c90f461ea438f872110e22004378858d098d3d3614c82c49e97126c27d4f498a1614927a3c6d3079e135a7a2c6c90be20f14378863b09853d0e36785db079e1bb432684d69e833cac4034f3f86ce009279ec8711e77218c3d14f39884613ea79bc3b50b013cd636487f90ff61c9438f885f10e21b642c186f09e671294356483190c620c2798c29305fd3cbe365845109853cb61a583a90cee0dba795c86f10d93ca626b866306293c9e26b846108c60092792c351072115ee0288057051d15e62bc805b0af5) (ReplayFast.packedGroup 6 0x15c25f44b9889e12e25aec45708a22d72889c29305f544462eb81a2a21f075c0dc510d82320bba827d04f04e9442e028844aa2130a64160510789364352882c73f0e4d440e0d085d90a55440619486eca1ff181c2da50fd8d1a126c37a8f4109f943ee0fa830ea1f30a6433250f78ce2126c36e886109f943d61d281d1207740ec21950f390e21c7c36c50f18b8243be33786d8a1db07d47c950eb816643a6034807aa1cf066411650d788a2435a872c6710d1a126c871d0dd09f943861a7836a9e6b3cd426185870b1a1b643c386f0a1af19c484f8f35098621c486b50df83ce0c0286ec809100e1c7c79590db8db2160c37850d99e56130c86bc58d0de143561b9847aa1a7152c1b98540a1a33f7c26250cf8f0e1b6a866c6030a81432e3f28868a1930d2c1c450c7a126108c82ed05d10d1431636d901b05f5430e2e1849b0ce6113c1ae846d07c21f8e3e587e2a18317fc34e83ad0776150285fc1d9036542f67eb84c2a1770d7c3da80469023204442843698bae0da47a450b9908a21c285bc2df057d425e2ea9096a0530d7481450b58e3e214a859c1dd05dd1b861e086e0a16319ac2a786aaa03b427c80e50af84b609740fc81b6a15b11ec3f587fca157161c36d50a98f221ca2853c1fb061d3fd62e18ff4a05340a47b250a583420afa851cfa10db542862e486daa13f3f5c38f886ea13b17547a4509b81de42663a4871ca12f19ec7a450959eaa13f2849c5c70db142467d086dca11f171c82b908d9f421b62831c4a509f5417639084faa0af115c828c3c309851b8636381ed063e1b82818c1e30af940ae1e284c2a05311b43f087fca04f19b425286a8a02f1ca43c88274815302a402e4ff586ba14627f0c4a10d513ec60f683008fa31f447d2c7eb08f53e7e1a5838c9f3b3f7c2614f75893a1aa27b2c3c31e5d3d663699026846317d41184f318d923e723f6c5070fd912d636384b49e4b0f0c7b246f98d9a1be2437c6c72055218e01c8fe090bb00ec792458183c2160242dc3351eb1215e36a906290ab00bc828484f8a0e4172426c03920ad212e3648f9e90931b3481848438d96405a420c029205120fe2f48fb0906f0ccc7d248358d923fd2414c0b11ee90bf636682fc8a33141428c40db804e036a299c5070a6506460148190832700a40c9418f8052063a1b0c02b06c10d7e015835e86c700ac1b140ef805e03ba076c02f01d903c601780f081d700bc07540df804e037a044c02d01110236016808c811700b4045408f805a023a0d5c031035506a601881a881c3009c070436580560d920cac029032906b601881ac81bb009c06e481d8d9a3cc21bdc03306f50df6019837c86f300cc1bc46f58d921bd229ac5070a691f7e43187de902b218c40a472f90de1cba408c86f10391f9e43787e68efb20dc3be4771906e1dc23c7c8370f1d1cde41b87368faf20dc3eb471b909e1c6a3ddc84f10511ede42787ba8ef7213c3bd474d909e1d323a0c84f0e811e563db87948fdf20443f747e590221f923e6c8110f9920ce4208832905b210441f481790ae21523f0c8570fc11efe42b88168f6b1ed43df482b8f6a20b23fbc7b50fed1f0e3da87c2900b201441547b3900a1eca3c8c8050f211dce40287728e33217438c47b990ba1ee23d6c85d0f5907be42d81ee8eef216c3bb4645909a19123bfc84b0c891cc642486448e5f210c3224597906a165a0f7c77f03dd011e39880468e531cbc02347278e52011a38ec727008d004638e80108e371c6c00847198e3200423d5c7ab0f6e21e47dd4fcb8bc6141c7e54ff78d923fda17cc6cd05f10c06366830085f71b3417d42ff8d9a0bfa36cc6c70db11b7e36386de898f1b2c26344c38d96130a262c6cb0989132636584c88a37141428d451f8a0a147a28ec5050a3914862828520a10700ec841507b8a1e41ea830c50d20c140be0f8902e9f33074c7cc4f9b80723e6a096c0b102593f962858fe4858f00ec1634fcd83ea3f327dbc6071f6d422e2f88fc49f271b547c94415807610527c8c1d31f2112460ec84909edb07947b641b3807206ca0dac039036906de01c81b6837700e40dd438d80760e321c8c03b07210e2e01d838a871300ec1c4438f80760e3a0dcc03903710c5e36a831689af1b4c26b4f4389b23d0a0c5c51103150d5e2878356812f00d404b45498a1a1522079c03701e5149e28585268a53142c29445478a1a151a2a2c50d0a89150e28685428a8314342a0430f8daa0c3a188c6d506210c4e36a8312862b1b5418a452b8a1614aa376c6cf0dd914962e685249ff71b4c7fd4fe380723f8a844c04701b61cfc3945087964e288413289dca10b0e3428783530cc9117e2d6820103fe199422ec45d08be0092841c3510715420601a803904b11bce34d85fb0a1a15ac379507f9cde1454716507d823605f283dc3ad07660d5a3d0c6c70f4141e680890779e56204a83ac5070bde1a4c83b50138b8219bc0f6833720e921868098860a0ef069c29a50758be63d9e3638f66a0e719bc2e086db8d8e1b6a836c50d20d91e0e4208782a0e30f14797506f8eaa049a36ec6c70db941b62b5869920c141ae10985b4a0d30694130823a9f3f115c2624f678db618f67cf863c8fa721043e947a19ece1e827f6c6c71fda1b6a833c6cd03da0ccc17c5065837e319a831c24504960c5a830c5f70a85)) (q (ReplayFast.packedGroup 6 0x1cac0bd52498ab21aa2189c0670625491e1ac8518a48b3cac8085221a442146a921c1db0509490635488110a6548fe7dd858f05f148f640b883c90371a842a0473190661cc23e6c3e70f9a206a91dc5690d8948e61bb908b10ea1f4c204523786b20f8291ad02b24673f7c43486dea46313a4221522f8bca16f42158612a45b152c1308614a1df043c85bc1e505dd281e2dd90ef140d3e2643a88731032205c28d86ab031a42da503c5bb1f121b7c36c831f0ce2281a915c657057d3e262dd8f8906321b7a914c2991e9a0afc08a80e49f1316ec36f86d90642199c31889bb0b7617940fa8f9306623eec43a882d1f12152c30a82611432489e0d085d904593e267c481a114313e267c48a18a44b205441d5049a09221ca911c5590a31488640a8852a43f0c7c36f521d8caa1b1290dcf410de148667e086f0a25b1764896514b8daa452a90bcfc10c25485633886d8904b41d40d388250f2a0b72909c09b02e945ee1c683891f1e45ea908c0f3019f03440678664a41f0f2c30391ee8e771f0c39d520d9ce21c72905c46b241302f406f476987fe0fc42da443181461da42185207853e07fc18a520581b60b94901c79d0e89480608980e4a3ff094c8f751fd8a6206aa7c4c5d90a4d39c63a480ea8a7b0ebc29e8e711f120e2a3c8c46b068a0d7a137c7290f2209ba8fdc3f7089547e60598448a2e3015c8b851f781d600340d451f5823205f28f9c3af071d410608d904123e301540be51ef8bbe454a3a3c7b50e8d410608d84bc8aaf00a42ab854d208147b63a48854a3d7016c0298448a3d302d4146805702f9479e057907ca3cb039425f91e38cf203228f0c39b0e55477e2cf85b3045947762ee91db8cfa1bb28ecc3ed07f216d28ebc1c9005200bc07d9006a3ab103c04b51d381a6019c183813ea3a3034c33242bb857603228e7c1d30365473623b84b6a397031c07251c980ce01f28e3c7730e894716060812901da1d343ab51c38c7219048e0cfbb237f3cf417c51bd80d202cc03e51bb87ae45ea8dcc1dd034546de1d184f90146416a8cbc0950685412640b86aa96cf115c2278b66a08b1a1c250847a8703160c7dd430b8e5e2142123c16b087217ec2e890490c5e1c0c1c083cb083e465c38586bb0d6a091c18583cb083e13c4822885c86170f2c2da82430615091e0f0906d048e06cc1a181870daa16d28cbc4390bf61744824862f03c21c0c1c083cb05de01448cb91b58d9e1c42824c703209146ce04e809b1c81463e030808a99fb028c04f8cfca0930f2c2fd85d107021afc38886cf0b6a07940349049231d46c6013802b005235928c7c2ef068601440f88e82a0933e2c177805100f50e061e584390bf6143428583810d7e07942bf83af20910e060b585fb087217441c0862f0a1a07841e5841f231e01648d886a505dd46c621c83cb0bf6107c2e8850d231e3e348d4870b163d46be1d18cca8fb320143ec51ab822a0b121c0c439079617ec1c090488a5732fc631853119a50e0621c85d1070214ac38591aaa35b446404751ab879614b423b8f9f080246a627584dca34f1ca440285648a5714ac2e883cb0a5a17ec38187110d9e16d48c7919980b2016c177452b8ba210e41e585fb0b6216b403487030a56466403d91a180a646828ccc7030b5a3efc0f883428a571afc175862f0162465a1c0c52d0ba210e42fd8381233218bc1d781e50a5615fa8d2ce4523473b5427c8ed2909f1a2c7f58821109d1b8e06b80248a570f2c38187110cf613c47cf86a30a560a943715199870207848cc91a180a20bba8ccc7032331467e02c82ee9f3f0ea47cf519d8d163fac858919b902e21ca8ccc1e1070214b41e585d10bf61c4436782ef00b2463c8cbc5b504860d0c7c58284a32b06040c75193843a068a371c6cf007642147cf86e308010e0638587090d7e1aec35a8380a3233d241b48f9e93db092c0558284870310e42fd85d10c5e14b4198830b04f609fc8c8836907022bd44f68af715da19bc7f749ed8b8217244f6519189e20e3400e807aa31b1374200430b80760f2c1a186d5231a463c2da830b06060c348a09084a31f143c278838ca31b078401d8055050a3e2c0fa8327053201dc10e8fc7058a031c18a518b9576108c56751898642461e2e486dea30b1b5414c8679062a16b4332518383ea0c4a8c0c1b704b145fe2278470815302a412d517d815e020a8bdc6010b6945e62f98fbaa2ef0a6418b51758e4213f2850c3210ce242828b9c5c3229d45c6028828ca2df07ec18b516d87860f9a256d007095945ae2f98a34a2d31a0c37a44ad8fea12b28b3c68d0de945962e386dea2c718ec2c684c2a2c318c436c515f8d1e293a8aec05101c93cc62f98f30a2b7180435083870a81456633886dca2af18dc2c482fea2ab07c412d515383e216d28a8c4510989453e1ae8520a29b0684162514b8532117c7c95149888e131a8a3c3d70b6945163c6879905d1429633f90a4a2871b643c386f4a283117c18a513f8d42199289ec5d7227719fc7a451398b22130a89bc7df0fd144d60328024a267172436c5131893a11f2897c299062944b60d08526a257208483a51298d1e435a893c5070d26211a892c2990621448e1008312a243152c2a1511f8b0a1b623a0c7af0e82036a88ec72f10bd40268048174a237084415e51198e561cd288bc05b222b) (ReplayFast.packedGroup 6 0x142c288864b057e06748c9530d822605f2985c15704bd4c26288850b23264c1e330864b057d4ab621a85dd0c960cb437685a30b5a142c2868205045a4c1c0ce92b7184e30dc6178c23021200ac984839f039a182c956862f186615fc05283af202e00cc61852ad8a16189c1fb8c3d0d4e4ab2984cc27186e142c2868579187a4c2435383f7255b4ab455e835d162d4ade08992b6a61314342858579184e30dc6118c3d186618443538b24a60f0cb421a93058c96198416052e3993213e464e4435886a467e286850b122707948cf857e886b17742d6832d0a1a1444489843490c70fdc03e44358bba16b4196864b0dda4b944318c29086a168c61092e30c5a0fdc059822d1846472403e82b3180201945e68baf04b2051411a8930a5c71774196864b25ca10d42d186612609218e2ee864b065a1bb497284350b46198443192e3260b18bc0f0821d235746ac17753038396071461f5301805600a462352ff874a0e8465a503f830240fa97dcc451932315c64e80290396028c1d280310302041c81f52e38b5a18b41fb80b3045a472415992af17974b8c0a3814317954b8e5e9814118154abe285850d255e2592431c5dd0b5a0cb432586ed25ca10d410286d71946218c31683f7016608b48e482b3183a2f8c0a280bf01fe1d049714863865a328c2ee85ad25ca10d42d1850d0a22081436b862f043a218c6288c67037e060497d814702862f8c60e92fd822a472a97dc18f0ede4be63d78324a5cf142c287837092df1c9c39f80e092db25bc2a7896ca5cb046495bc0af02f910d62ee832d0b5a10d411681e1173604541774bd987f60dc25afd2b716bd2e6e3258661058910d62ee864b065a1bb421a83f70886136c27487149243009c0158bd6886b087415981dd086a0cb42868511040a06dc28686d7124230f46198c311842308c2988611163924863ea850d25ce4b9401892f917b22f8c5e88531072e26bc3088921173605c495d52f98062028c01380ff25f226bc1d2814718d6184480b52f981fe009c0518cc325c60e5c3d98728a5ef004c024807ca5eb26bc60e52f3804e401c3a180db01be11ac96e44358bba192c19686ed0b5a4ba421a92f3056608b2979c5dd065a192c37692e9086a0454978c1e105dd4bbe96480e4a5db332c27c8cd2a5d7142c0a18c111806145458352e9875647ea972cc5718ce4b945e749b3806200b45d9491780ca025a21ac50d0a1e10d48cc838a886b177419685ad0a1a144421a89139cf206da21ac32d086a0784330850b0a22192c8c982c4886b100c19682050dae106c24287d5122610d448b8c37187a2f346198c2318422ebc0818027014a184401889b2922f4b8497384f9193a4b9466949139cfe4b9c1d283a319a510d648987d5122e10d461b8bcd1866308c6108baf0206009c0528611136510d621a92e6922f30f421a8cca8fab1f5463d81c118cd1f560e781c518a510d60518917004e03fc39587af0faa10d497189af0c22051c63552e3a5c6328a489c0311226319a48bc0a317ba2f8c5e892e9020e244c308878d122e1caa242c3ad09094ba60518be317a2184413a52e79932332c5ed92e5828e26ba971c14706494b865ee84f917b54b7e1d684bea5bb30bc0a08c10a5b71f2c1f252d9846a2f2296bc61118ed2cde2a68b24966b2dd42a68b7a96672cdc59a854f16654b5607687f1095531562988c54963f153458f52ad8a1614345718add0a9e2b7a4d7d2ad135d4b4e4a9895706ba257a968c6eb19a94b3e3998088a59b39c43af4b97972e2c22965c3b125352e5e2a78b06972b2e5c5ca855917352e5e2a78555172d4456286850b07764452964c01900f9445688a857ea58f145461752ad8a1a4ab42aa8960a58b2ffc6338c8f05a224da961c0f901d94b0604b92bf868605b295ec033005e2fd295dc0a1202d4ae64c1854f13014ade285850d16b6153c5ac52b58ca6197c286850f092e4ace206838aa563333c3538c8aa55f25842a7895ea55b142c28689ad0a9e26a2955c50d0a2206da954c7030e294a9e61c92a5998e13e466752a385fe4a862ca84c8a53f10ac1ae8cb4a53b115c262529b8a16143c1b744858a1a143c242838c936708d413749af8a1614344d589b30a9a26ba94bc50b0a1a4a5c4c25299808e1ed41b25297930615344c05295876202cc1fa844aa42f485c80852938a161434027804d0af924666218515190524564cf854d1341244e285850d122624542a68918a3f702cc8fd52778e5649da854d0a904d54a460598444a51f04dc0998fc6a51b09ec1a1528b818e4a260338fc6a50f142c286928580b2015c2be528380a605f217dc8031f4e0bea940c3c5098d49fe05c8448a4fb19ec376512d8cfe44b2801c3af20051cb639684aaa4f716642d0825aa0070764801527986960dba93bc76302f149d60879210a4e7075c0db5271818a042c079526f816201ea822c457208949b614f81ff061d15262a490bf0a8149ae27380f2944b10ac2148a24a44719ac91152698d6a1aec332521b894a1a0c90d84fca4cf02d483e52658d1e3eea931c163062949862e8862ea4bf129480e525d90a21ab292dc68d08ae3cd292ccfdf10ee422a92bd0cf0de1495633184cb09a63c9c18b52538db249467d0902aa49f1fe48154f559eaa418a926c687094242d636c90b50d51492e2698f2882f7))) (q (q (ReplayFast.packedGroup 6 0x1a2c37882f505ad1cc6325832d064a1c2c3298731109e26940729287124126962ee832d0c961bb4192870b00161cc426c86610dae0b0435f86c107f6269442786530c96065636281dd0a2214340db8bcb040a06524d2c5ad0cc201dc977484f8cc2192c03b8fc70096039416247318a16143c1b8800b0bba192c19683250e161bb436b87310c96194c4d2884f0cc2192c5cd80e505da0afa4d2c6610c961afc9438c84909f2484427496f89ce12da490c0e50566245608b86c4909f14342888205099e2f2c0ce81b7032b08740ca47758a9a2582398c5dd0c960cb426d86ec8aaf24544ce4453866226cc3d8850b0a1a0ef41b9845325c64bb40b4860f02861cc46258cb518c22f0466285150302026c08385568e63142c28680a309f2313465b8c6317f214540c080f90aaf26a42ab89a68c1f305c27c8c1488a7142c286845308d214be97592fa88d3328c0a18c1c88a726944ce899f122a213a21ad2f725110d962028ac886931144927434795160bde19a8a4a85af114485c41ef81362f020cac92102de198432582c105be1afc36083490faa147c16b81ef032a31c46088cb718ba028405f803125e50b5e1c991fb0f6d065628f892103de065460b8c05180e11ac01880a112dd07be5e88bcf014200c421a4195817e1d02005c64b065a198400592e5256e0b02005c5dd0c960cb4376850b0a1e002c5ec8c2e8017419460f8205065a177432585ad064a1c2c11680b1255e30f40e58ba918521a9437686610a061434288851507424c1c0f086c1051a30dc11782c505da06548e581b70ed61dd46008c210e661ddc41587b5030206ac2b291fd0352178c2978c3100764ba4619860f25f23f1c03e80c507be2f9c1b0836505ae002c229834708d21cc417b81eea5f308bc02f8065175e027c04452af8cc2192c35f82bea0cb0cb4192870b0d4a142c286821d18464bfc617802b20ca30f435f81df184e4be42be81cd05d20e4c1d783b90f3630c46198033014a401a832d2ff185e0874611832d1852177432583250e161bb4329854b039e419495786c4a607184461952af984e1a94330850d0c964be416082e9022e1e5c98880e50e922f9c05d80eb05a23dac61050658742073c015850d0d824abc1598c371ed62f342359297184205140188c0100ce419406f8743200e0264052807d07ee30ca97fc21d18460c94385850b0a1a143c1b783b507620ea461e8c3318623dac3088c210a622c7294bc46b252d4be6330864b255e0b0461380fb26222f9a957c2b30d8247b65e68103186d2dc62aa8b70a0cb02ec05e8fc7006e2f9a7c4c10101b5302e16682e497bb15545894b43905a1ffa4fdc54d16851ede97f8cbb073a332a3d8d30320ca31423b0c6290af1147e08380ff17b910d639592f8869324842868511194631ac63e8c0b17a632540e780a103ba03fc05f83a101b61d0c8038031036e315a06ed0070e860372192c32d040a1b5c21a89fb0a3e0d248f687b1255a1edc0828f89255e31ec05083250f5a1d840ba52ad8bba0cb4287850b0c961bb41b7820517961ebc988930f0286328c64a8bef26120e8401791fb0c164ab2987cc1d18222f9460383a1005e4ab4305861123f63052984cca318d62fbc64c92ff0c2200bc95651ed886a47b402580150c960cb43308c84a5df04fc0b1830ea3db0cb421a887c911747b438e4349886a192c196866100b20d248e582c08e831d04192487d8cc2192c94582c086930e4c02c80550a3e27ec21a85dd0c960cb4376820506922f2c3d781050f624c4c43e8143183a301c60881d1014200ac97783f7262230544458be490fb04141c98055009e328c6358c9503a20284015887d00fa3f1c1fb80c519322fbc445c611005e405a43ec059104b006407247b1865a10d498747af98fa050c604434980b60d24196843526110d2633085ad065a0c541c9851f13f610d42ee864b0dda143410286d7045a4c4c0c687b7020a0d244d78ca3197631ec60e802b039a028419287af0f621e64395878f05d23e0c017887d111609ac342829305e620921a4c6d70e0e0d247c4d2af19450d2633085ad062a140c285850d0c964abc1a48c1c8f6f4abc647451f93f610d42ee864b065a1bb42d686610a16143410286d70a9615e4313860b0e0e18a41169313031a077c160857f009e0e4c1dd83af2516147c63e8c89190e302427c814312b9147e33085ad062a140c285850d0c964c6c2338349180e0734440931888cf4b8c4ae4349864a25944af894b12c225a43d786850cd61b3417982f51fd61edc43a88731f12206440b88470b86147c354846706920d7a98dcc1300664ab695681cd18d6050c6034c13992e050c60952ad820a4c640a18c6b255a325298cc105180e3044956c02b257527ee325832d255a27ec8f88661086a0b028f8c117097d321607282c093f7192c19684350cc227ec1604c5580b247c24fdc50b0bba192c19692ad076e0eb41dd805b00b2015421a85a30cc2143428891cb057e464c31789fb18d2321c6478c850c222c740db8c5493f7168c2d6850d0a224aa40db825713f605f46158c23186630841668611149d4c5e052809d17814c561d9836ea55b1774325832d0dda4ab4989c50b0a1e2f624fdc6610b5a0c3c6518c7b1962319c60e8233059a0bcc4fd53118216031407252ad886a0cb4956930f8cc2) (ReplayFast.packedGroup 6 0x46ac15f435380460d4c9c753998332062a9cbc54f20e94e560f885d30b694e4e00d81f30a5d0c4e04080690625433e8678fba96e315645b8453d83b214f28ddc50d2375450636a9140a1e716ec8795277872a49da984c0fb261148160809204a36f041c8db445f8daa117a842c03b21094e263479388a70319fc9c0539180a2472a975c6d525d5412e060904a9ec701847b14c13893a304a909c105242548e62f89238a497132c92551918bae46428e1c58b238540a63399028a70f0a4c9c3538f8bfe4e12932c5e524c94dbe07e936ea69f04045d4534987ee4d22832c09f20c90dee1d0837a97a303f45e8479187321e428fec1c523f9063e0e4818ea1631a14858533f81624cfa995c1df26554bce194934ea59f046c9795195837e4652911c5b92445464e0ed9192a367027c8d94cfd814a33f242ac0f710a921360ea884c906f1b3441b482983c220a23c4c09d04e64b3c3c44f6180ca3d82037c0ab00dd49e61d49278922f029c48b538d87664a6a881c67f220543261d490c89f33060c7cc42c787520b1a9c5c607012a097a9c4c3350f5621b29c3c1eb066a0be29c2c69d0a914e0e2b485670e2943ce8799264a6b30a749ac538187f6440a2b9c57306d14dfe09184c6a6fb4c742a0537b898e4de62238fbaa6ef160c2c491c090030784400537586da007403f533f83b6087414742b7822a0adc15a436f86d64cfc1b7471d8746029438e53738166020a9b8c3ab081a0e3a995c3b526554dbe23c80c101dd44ee89d81a28323071428a818103214db633b8526a6d7181c20f536982121caa9b3c5d30c5d4d96072801925d2067403d536381624d1a9b0c0b702f94d7e05983f723914cde08b933701c94d762cc85a904591e3e3c78764a6b702dc83e42d783c60b5a039c07300e216d29acc29b0049473e0c191cea6af17ec1e585d10b6943e636a90f8a6ab0a6c14e83d6a6a70f041f053519f86185a12ec3ab0715095612e85a904a908f62f4823ca4fb175493e534f9f2619f49a6c5a10dd94d2e4388f3b22254d2636983f900ce3fec85c5345a68a10024a7c31d129d148643388190a414d1e033807a90b707b442d53458bbe01ea9a1c14f09ad4d062fb862e8eab04a43aa873c8feb401c3fa84aea3a303548e8528380ae4a0a99fc5d70a4d4cf610b85b4801f003c0c8533b830206a299cd1d900f94cde00a8117076e017299ac3ad00b941960309064a55f03e49575333a232463a998c3a10e55218e0598862a65f1ae435980cea65b1afc15e40dfa00e1d0c06f520b81ee482a995c5230afd4ca600c807aa64f133c26e5325876a0dba991c3af071912ee1dd84baa59b4b340ba5321815e01f298fc0af00f54c761a583a906d54c6e1fa8444a6330ecc25b504b81f2412c076530f81f60744984c0eb05ce1d463ce8750a5ff0eb41c452fb80ca029c03e52f983be3dda979c3b709794bbe063881ea3c300cc8f052eb8cf20a6424052e9802a0172901c01300b9478e8f180e4856b032407242a5856a0a9433240e1a4060382962c05100aa12fa957c02f20114ab61a6836ca53f1a6c34c838ca4ef00cc1a290ba9ef30ee47bc524f83ca15fa153c2a7056e19928eec6010a8542e6034806b0b69114e1db811108a54196202808a9ec708d404440dd804e03721bdc3450a620dea7b0c0a700f532ae057805c8f830edc225435f872a0d141bc835f0f721f02609c687089e19b435688510fce11fa605c32d23b92f4623c80ec979f02cc1f6806b00fd2ea605f80da9367070c60549a58e521e74172484f8dd61c4240fc11701c91dd602a8f608e6306fc0c08192864b07940ee8526848b028493b406f80de091404b42d781723d8a0cac0610111002e0ca85dd065a1cc400c82d70b5a14bc159819d0a16143c1b880c700160c94385850d00fa087402a80b30afa4ab44a9895d12ae257c94f89628a5f08b4058807c832b0cb4192864b0cc2065436082c0832b1cc429780cd05ae006400585dd0c960cb4192870b0dda194c2d6850b0a1a143c36b807d00aa014c058836f0afa0654116452f85ae1cc42ee864b065a1bb432f866101ae133c26d42d78bba192c19686ed07ee1b5c2ee832d0c961bb4192870b00161cc416b8705260a02ec35f86c117360bb40ee801507f614ba3a0c47917fd14be0c6820500f201741de83730a5e1d04970814725c51d06285850d15b62c445838b0b1612179433985b90a9a1a2c299851b102a207a297c95d0a3e4b843a092e288a7122425b42d78bba192c19686ed09b21cc400a800b064a1c14385850b0a1e4c4406382d708a61b0498a83f70cc2192c15f819d022e1a942868205043a01e402e83ad1ed64af43db850b0a1a14bc3ba87af263611a4583854d16111dd63ea87b70a5e1ebc984817302e20ba40a1879b182200ac803452f8a161434962895f0eea258a229c6610b5a0c54329850d0a22192c10286c505d60454159822d036e02c414683fb07ee0174297884f0c1e4b8c22989a505e6252a4d2ccab09f2329a229c24b08a5213e4ae852f88d2119c29742d7a622194c32f86610a16143432586bf0d7a0afc0ce857d075e0ee424b82d71826119c427814315d6305c23c8be4909f32745f7847915d5119e307814325c50b5e33085ad062a140c285850d08ce255c4af896312ba25a44b0894b12b619cc30786c90bca)) (q (ReplayFast.packedGroup 6 0xc443508121161252047f542d585a62c4480c947d11aa4fcc58486a129190b4e80c947d0d4a1c1c58584f305162bac24e829929460b4c194947d2032127458586cb14961a243369443061e285c0fa89d3050e099463a904327520364429943a85a74064a3e8a4b0cda0b5416482d3182620441b98329287a3e4c584926d0b524e12a51c70716163c1c3759443061e285c0fa89d3050e099476654a18d9a07ac9f4c3c127d14066352901929422be45458a4b16220cd414986cd0d1219b480f887309ce0a2c575844f093a32a442354a195164064a4e549f8be23eec4388fd720e152762288a4b16221a2433682930d9a526e80f8873108e162c89c54999e7a0c0280cca8b203213b457c549783b206e280cc45114960a4c36686fb09e613d437f8aeb159240641e287fd0992048c4ae547da8fa52563528710a8fb13cc5758a4b161e13b457c909f0fd21a2424e900510a61a9414593cb059e51f2a49c5550a6552463419000a91f212c2238fc4a91b19f4194914aa91717947e2548980e604fa89cc6cb0de221cc89c8870a87719f4a1d82c0a7e30c6c0f585bf27e150e62279438a90f019c9905425902e1f843368475284a1aa2a1bc72f0fba2144a1b54858bf610e4a179279080151862ed9460a3830cdc2f981ed2381520e2f986f0a08719b4227849d0e5e410aa40c447098951fe42387fd09854066227866d28e64064584541d878a50727d2cfa510e551f626e8f06a8f717347a4438187021b62a3cc5f10de151dea3987fca8eb0c7c36e54738d0e127422787eb102e11ec8698f74a8e319b4227849d0d0e326c423546f8b7220caa36c36b003a01f2a35c5c30f7d51a633d8526933b02047a6806b09ad25ae4b5835d1339453e15486649feb4c4424b47bf85be0d7433687bf0fc2453c7fa818d0d4e0af406c8474a8cf17dc9be54658d424502805d00b0dd93f3e7e78f64a6fb159c9be8f488f9b170c1ae86cf0bfa09ec8a983bf23be06343e6914ea76709ec9d9546382723c92a30c4d90dd9517e2fe9412a273211c7eb9138a8bb17ec21c862e8c8b1b2432254139ff6504c26b542f887250baa2dc1d30369514e2f99452a8b3268c878899ca8af1b4c2fe8f7ea8ab111c81551c38f4a5152322d1c30c8a211c7d3945590e648fa9f9cfeb27e621c28e1c5932385514e2f88a2a9fff17f47ff53958bfa4e52846d08d20e1514618485b4a89f159c317541388c2118ca0985b4a89b1c0c0b6544ba13203b2a24d1a102f950f6194943ca7fb01cc9fe5447a34247d2a22d09522a13d562148f5520e1510e19e90a68a8317fc2a051538bba002c8a94ef79dee1bac78e5441905a2032a1fc4230ff23d92a1ec33d274148de2a59236a0531144814543b85be4f2a9f0c44f27c150e624e94379eea50d6a12846ca867071c1375431843a0af2a17cf61083d50b685c8080a857219c3e5916ca8534c747a453f1a7e20bfaa13d3590cc948b60d8922ca43b14541b0464d8c9a4872a12c54b06b23d22a11c2991e49508634c8540a83f193c32b86c48dc3171c2fa86e0a83b17d4419541b828211c23bec1a90efa1d3aa0cc29922dd20fe0d3883ea82f060c0da504da09a05da239c027005611caa0ac67f228140662839018a82707f40fc8024a82310949a9540f87b60f649ac802503320afaa06c6b5054d502e06c84708ae719fc2b947e58bee4d9a3bfc46d0fca1dfaa04d02105f9501e8d08e829eeb19b47ba53cb8cda4f2a9f9c66d27e5501630383d50b69500e033813ea5473ff47ad92a29eeb1a1c7ba54018146412a9ffc85306b21f7c23653fda3a204fa9fdc5b90ab2184a912c5e70ab216e41ae84252446489430953f9828238329fbd2fb02d94fd60d0836b003a14ba80cc691108d14d630a90190a6944863c2882d047618540d29120a7e7141c34293a8a7330a6c9cc53e1893a11c29ecc45127c14e660f99398a263142c2ec910327b20daa1dac68722610dae881912d076a0daa8a6c67f22994fc632088329efb17447be53ef8d4241829f6c5cb04194fae02b805105094fa62e58832a7cf0784142434d869a0f729f2c1451bbd4f8e0fa8299064e0c52876c32721d94f861e284c88ff7179c3fd4f3f8cfe3cfa1fec3ef07fa16d28b7c33d22dd4f7e1e184c8a7bb42e403e53db8e661c729ecc34d0b694f5e0588082a7ab16642d38400a69b4d3418a53d38bd218529e8c569279f1a642a14f3f8bae3d2479f8526a46f48dc7a453cd86764e82294c5270a520ea41a585d706d54f2e343849d0d594f267228d770282380a9e3c03b070a00929e2c1d7036940660d29018a7873eac26453c181664d1a9dfcf9104ae097c9d2c1db27494ef60f1828ea777015480a53b9a75a19929dbd2fb04a94ed622884c8a7674bec8aa53b18a92169c1ab53af81720a3a9d6c35508c93f967f281b490231a142f185550a6a204435553ab8b7e08329d4c6cb08a221129d3c05703ae039416153a581560a3a79fc19b1e7d4e8e76a8d7708d63b428dcc27b1f6d3c960fd833b062d165e1e1859710663e9c3ff8f24a17b3f1422b90bd10e13d360338080990b0a6464280c71e9a46e41604c85853248a40d1805703ba3212834c5f70c5e41a4830522b8c8e48aa873c1f321cd48b63018257245a150a9d0c1fb1f25298e341868f14c54e7e2e0866f0a354e761e78fbea737) (q (ReplayFast.packedGroup 6 0xb4c80594c9094a1ab41da84d9033652eca1489c90f7e27520cdc68910e23cec1b587a305a653241da8873102e129435682df204e152c35293f30cfa1bbc42d900b10ee1c843f088750baa30d4a1294691e921c5406c819b06b20b042368657053a18fc46443b5876a256a464c5d50a161b3c36684d9245a23240f5942912a625649f484e312a9232619a8293125222444e489d71e7217ac4e591c1228e051486f47a386d621c479d845592ae50a44e643b5866a0a4ca1487a313a10dae9f988711e763f5c42d83350d4a0a4c2ee84550cce18d4335866d0dda255c56e83b515b213641b591a128d91aae35281a1225a440c9fa8f372726152c98e85a903e21aac2a482df2455115685882930d120cd44398793299a205c43a882310b61bbc35286cd05a61c54a649027094a152c35682e305c22324a6f88cf12b614142a7855b108e2bf422a844f15d2456c9f78ac7034a4dea464c689216221cc40b82d3204e152c89684a50d5a4fcc33e88770e42216c14986cd28c25314282946b108e113c46454c5956e3ce42758acaa977257ca358952a6f70b74a628173289542c61498689066a21c479d90b129764dec56c50b1a7e619f4439885b066a1bbc352829315b65184557871521620b7c1b58add0b8653442758ac286d70684a36836b057a014401080e4a163205c3c9868905b61ab435581a50942152c56b912d27de2b748588adea9bf2bec896854b270618a457e88d520ea2852a6ec5c12429536e0f981b2a9b30d2c1b642d59e763f5c16a530b82b24c2aa6bc5fb083d414631f9050a9ab10a430b54d38bca184a9f4c5f127d1534643a87cb1ea51efe2e187bea89f17dca2754cf8bee159c7a483f30c5d491e31784010a96491a1c0c85310a21c7c79583808f7f205c3df51478bf6451a96ac0fd25a95336018802f05b9532e3b68826a9931a24336949a8f7f12943df86aca46f10ac91b86128f47048c3d1937aa9370a4c3668451293549263359248a98f10ac1f254ad8d9e52b2a62c5f124355156a2a90cea6f70c042c7859526f54a862fb92a0a97f52fc4b354c38c0e4552a60c3a70e5552fe0918b02a97b07c42fe827b04ad52d67d388790f523f7c22b8fbb27131634264485ba96a216c18c938915c952e62d98258a7131a24334886ca3830a4c8e089bb066a4e247dd887103ce3ceca02911302462742a5ad4b510b652e2a5dc95702462b62a5cc32d139952d618c9387a96a4e1a9efc12327bd52d67d38879203d216e42d93f38dde525242dc319065a216c9f9866d066a1a2414982d3094a19148e18451089e205c4e88ae90d5207ac2a5938922b617ac57e53f389d6216a464c4e71561216e196866d06320cd434482930c8a1134228844f10b62b1ca5a89d090b70cb433e86cf06321baca5c89cb11922b140f5938927e617ac2d583db07b2216c56654b98be24e240f584e7139d52de2c78fbaa96b07ac2f89388a96710a427d547183d651c2867c5f11f7521b6149833526ee1b6c43690cea93b07c412c54718bca4e22a1dd2fb04b150e635086030a85087e108821f0b691dfe282835d0efd44fe3c6826a90b74d6489f45d78be6216a1b3c5d71fa200941b38400a1ab0b4c5254c358cda50e23e6c1f505090b4e3e682d306525272169cc3505a60cfc3e64c35a8e230d457c84510f9a1a2416986a516220cec50b943b10e23f5c8388ac921aa136ca41c67d2015435635287150bf61a2458882d30f9a0cec50b943b10e61fac1e584390d120b4c0b584f115d6107c24e90d4a8e31f3416986a5067e1c4261ac2d30e061a943e6949d12ba1a24169866d16221b24a41833b142e50ec0ac84e710e621c41458aeb0fc2113c24e947127c221140a38c34a9072c443648641052219f4a308ab5067604e450b831527c613aca4185f303ce274c56493e910e9527616986a522631c0c38847cd8f9a1c0c16947cd95160b4c1a194950f9a2c4434482d3066219b4a4e8af9065a2574a5989d28f9b52543678b110d120b4c198866d0d4a1c54a4e85fd15f252c43e6895d2966274c0f89130a9670a4ca5947cd85a652c455a82930d120cc43368b0712ba1f344e994b38636191422784e715d552c60b18f42a95f0c7c4ae50cfa6ee433a436c85f0b1e3d6c436548587965212a56c60722a552ae43290a09037180c40d5415853250523d0c7a105f152a633f9436a94f17dca3953e18cda4f82a52c5bb0db1528e2c88ffd2769526614c82c5018e48a288ec505223a43c25a6c5e50be22d32a3ec037006a05b2950c5cd0ace4a82a33c66309ad50ee19c9178a86f12743369436a27f116c89f4f37a2060dac8968f37003a014c03e542986364e1a9f9c3350526135c09094990de94e160f59388a54350a42a250d38782184c86984088123014c04890aea45b173c33d9466a1e71e1c84550a783f248b2821c7ab0601406612b8ca99ed608b263ac25503b242ba609c5e521e523560f89226876b048c16ad2a106010b4ea3e9019065251f480c82d325e60a64267831085a72be422886cb14961a2433686a505a62c4446a82d505162bac24e8ca9106a21cc3f58817108e0ed416593ca91ab1a9457c82d30e2a2c4480c947d1496235419c8a170652173c36790a70c9e19848058fff2046136a408c329214d0b5657c82d31622114480c947d11aa0b541488329291a) (ReplayFast.packedGroup 6 0x1a1482490d70cce19fc33e8fef15f640cc797c13927c526968278f828f67009c01584748ecf43543d9876690df1f8c4af47b38cfe433a3d2c4fd09f6041405189a48ecf1294824867f0cce1e943b384a5209219fc33e864b151a2c542fc901d09fa2bec404871f0a82485455b939d20651e963d9867f0f491ece25290490cce427c404906300c7028c0314767a16a2c4a031c4510ece219442f87e11ffa11c48a880ff0282018a3b3c45122b244cc43787fd0fc211c40a380ff02ea0c8c3d9876680c71144432885f0fc23ff423891511e5e02fc06d806320de1cf28b9c67f219e2a32505d0d50cfe45cc50c493394161f8c4995173a2e647043339049094a42d4342867f0c9629e486b85eb0de221c438f8541226647de4ea8b1515f6515c55b4a79827a29e28e0c67f162545ce33f864f22e6217c7fe8a19149a0904546916f024245443d251738cfe286433f90490cce1b7486783190c9e510c54650cf8482293285ac6850b76155485a50498cfe19f458c4b7fa6f2212a5bcc3c5219d2dce341904929212dc65b98b7f0a9e2de259acb71166925365708add0ab22b8a49ec94d048224f2861c4230782430a871c671094a1a0c87143ad875a0e328a9c69b0d8943fe05a828ea19f17c485e50b188463d2a84bc6830de1424e31a86d8a08b006c00f813ea07f025420f4f338c5e173c38847e7837e40fa3bdc74d0ef647da36bc22126c5037e08180bf01bd0b8e058828e85c30f2c21c8400827b0b8484986d7165e211454b82990cfa04f4a3082e327c60202171c2e1108a04e454b42e1a1261b5c59786a529062c1484b8af705c20f7c26d42e18dae2cbc33e8845152e0a64573849d12d2424c47688eb0d121a9458887150c1642747998f7505be0b8c17082c101b24f843ee87e11ffa1f9c4059071208a13ec27e839b014640ea84ec49d10a621647eb87df0e4245449f0814109f9425e84986d7165e211454b8689212e0364573867d05320b0416f8b051e66214c7eb909ca12f2c1485890969e6719b47998b10a1631f747fe8ae7160a427683884f115a9425e57384510cda11c42528b10a1271b5c597884520b30ca454b502381023d3410083149fff069c5914f7f8c3e42e27bec5d11e4a198481188049ec707ec87f4f4988ae40aa666d39f20b243c236bc6a50dae1c4264dd0ed02c64f8a464c123250121160cd824115cd20f62fe81f104f650ea402c6d51ffd1f8e33894748f930e8490e47bd8da63dfa3bfc6d328091cbe3698f7c8d5702747b1467b8286484a2c9c5cd289d161634690ce8ae719cc8b945418ce2424a29fc6cf22a514a6018920c8a130f0c1f245078d3a15021b0c7fd1006211c7d3859305fd0b4e8e7852884832324120844f08a21dfc2768ae8848319b434486cd0526090488e86d711921a94169828b094a14fc28385850a12333436c84e110ca0f7c3f0881708da409c35683a105c20d843de88050abe182c38b453f8cda1b3488e884710ca51d436c85b712b252a44af42418a7e1dfc46486890d4a0a4c169828b094a15cc33d82410e2d19ee2528ccd0b1616442c2877f0d121c1c33e86e70dd6326c33d885b0f921ff441e88430e5e48dc3f1831b108a4e043554845939213644e847e392b613644a9472f95fe258c26c831b0d56276233dc4a5199a1c1c2c885850a0e141458a8b130bfe1a74a3987c90ffa210ca638afb09b22ada2b9c4a5199a16442c2850512b22bd4576870710b619ec57887c915d2531c26c8ab08a7f1dfc336868905261b3442288530a4e1aa42a5853f0d9a1a24149866d0e5e1f742368359108e1ff42b9867d213a257c85887a589da2bea29fc6cd0d120a4c336877f108e1ff4293830b0ae61c1c29f45738d9a1a24149866d108e1ff44b390b109da2c0a29fc963216213b457f4527894a4352120c5f90da214142838ccd16322c842e6867f0d3a159c9be85410a86149c2b98f8f299e14fc12091ce8eff23240cd877f089e2bda3bfc7a5212e2324336819b0d120a4c3668af7158212743bf85cd0cfe50dc28385850b222c8c2b38f4906b211b43f183e6a163048c8a847a5a7d2425c2e8866d03361a2414986cd12d21e94597911d28ea4dec58d47a5833642c458283cf0da623bc84b85d10d120a4c366867d09b25184605831913be0b4c0f591c10f4a3cdc17f8a230242517a9f4c8c903362bda355c66d0d564ffc88153939fae210a33dc5d50d9a048c33d447f806600bc23f537b90ca19fc61ac7e1102e30d23e3c7c709f54c761ae931ca6a70144222531d88464d4a91ec559249248f48e148c989ce2322916d01b1e6d232627988c8a387179c21486129193066c8588b048cf7114442d87fd099219ec2c888c8a1631144336819b0d120a4c3668969024642c459782d323821ff48a851c18cda216c42385051635437e2fe86cf0016302c0f88768a163048c22886cd28ea219442f94a3108d425e3528714a0cf10a4563485b8baa19ec252866d0fc2205c42d4f3986b2152c84b48c9894a114433693a911913cde149906691931cbc42987dd10b750d4813477f96361dfc560430b8a0a0c2c92447fb8b7a1fea3dfc5e708524fea3d1c27b04b111563c991c28337066c80f43b584f64d9a1b5c2590685066e1b588711e76066c336845483371e8c9f9867d06d621c479d8873102e216c37786890d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x47de02a80530af94706285850d1636153459151bf944609944ef519b8a16144410d917f83b6068a8b9cc3d2606308a8a6cc4f0a2a32e2054c5a30b5a02a47f1511da5b2319a871c3b70891433e8678b0ca1b30ee45a850cfa1aa2dba85ac3b7097d429686a8b0ca0df285413289d08bb317642b4936ca0d31a0c336852713ee4972830c5750aee01727e9c5fb007600d41e58fd2a09f0f0491c50498be2425a819c56b2841406e529833314413fbe37587169fc301f404185d321713ec601d93349f5f0f2c1fa834b083d3e862ee86ec9eeb491442f42d588ae52d416a830110e252da7b3c56728d1304e1d5838c8a031a442804ba380061b4c2d583db284d1916227868d0c892e46282946e905f14142e0882f20e50fa642f86de87c70fa42c383e296a31434285857e94e33d9c5388637237d29c67dd86311ecd205e19a9264901f16ec36d47b38d1e48fa3d2c31d0b9207ac3d4886902461b6c31b82fe8f43048440e467d8006473c0d981d7057d19e60ef81a28ccf0a7c0ff83168c8f42e4096455d9ffa3cac26384c50b1a18ec7dd45439e563ff422b93891f8914062f68fae893b0c9c9f18299229a4bf4852447f8c8618ec19b87ab1f610d6e32186350b1e160c3d042d380060afc15b82c48597074c9d340638d3a17fc28382d30a85000e1ad8003101e14040318667059643521adc501101e435433c84f50a02203c001849d00c619f4333835b164229c4569435b8cfa000c1ad880f0a02191ca5387fd08fe41c4569447f8cfa304c581435b982614040018687101e127433c80630cfa199c32384f508fe2e8c1ad85ff28ed11fe2dc923d15a50d6e5a8907117210b2e2278687093a1b1c2e094dd223a219c432886910321f843f588170e420d6c3d9847f08fa3dd49e5855d05961e925d1cba314e22d423ebc5590a9e2c722adc55b149d146628c8a868ab7090454845198482291a001c55b0a32203c28090d51826018c40794dd10be3ff443285010cce2ba483880028ab713cc33c45198cf219f42798af488672a541208a5286b70d6c2ad85188007129422887e108da0d6c238902921e2497c84f885f01fe20247fe906322a2028ca0d80bf01b61d0c3eb84330ab2000a424c31d1092406c8394a718d0e0ddc2f68a70901f203c609c4ed0cf1203e33c8ad9101e018c878885f1ffa2e3e27a84f315863d2456b4b858d0e3f82553c18504052a7618f89688d5f16cc20046798cf2140409ec13d14a91a261208a4080071294a6e88650fc21ecc4348721102e219c40c85c1204e14649cf86af0c761a241ad81c908e21e94001920494f30dcc2834a6b866e29aa538c54f248129ae19c8a3a94b70ce46094a03953a066c53047db8fb610ca4fbcffd21b119e633e86790dde1c424ded071088f111ca3c493389d62a0a436c4eb141d203e33e8ae48cff17cc90d455f8d0652448cd92488a0321b433f80630a0226f42af867921e2217c7fe880f1e56407c538480f8246203a436c9f709d614042af867f00c626f4878885f1e561a3418f866710da422c49949f789ce19fc03185010abe43c442f8f2b203e296a2afc9f70abe19fc03190f110be3ff433c864f14063c94a31812122a22c02501c67f0a02018c878885f1e563ff433c8a6b140617cc378868d15e613c42738ad120e22c02535cff3143d296e33c8a6a905717cc4154a318d1a26424f8c7870ded14064f885009453126c8bf49f189da27c433c8b0093ef19e454949f193ee19e433f80630b82199c4f849f789ea19e456849f1a11a2b8a2e1d0a320e10f9e1e185c306ba3d943ff87cb07cd26f633c8964934b1a3c52849338cf2296a3e2c5b906ba0f0c7b2842b0f892426347949a91eb1a3486b482b866e1bda3f1c68f28a91eb62f286f68f3f099411e4767885248544308f4a8cff19e433e8b2a8abf19e457145018cf22cb21c1c3830a91018e33c867f00c62c5a1c0c68f10d90c8e2fe872e80c7018c33f8adc80c741240318683064616ec90a885f1e564002191c32300c61a0c82490d70ece19fc333864b162a17dc1c08541226614045188a29137a4e744994501a092018c1c086672266150433f868321ae192c8fb438180c61a0c82490d70cfe2bec33380630d06412486a84a510ca205c356902703a21f843d988690e42217c79587670cfe2c542fb852d0c8e438c37884fb28e604142f880a3074a157c415804711ea138c4844323a092018c86a85f30d061e7c7dd88710e3e48542dd85b70b124564333913310ee1c8443987e110ea1e1425283810d5a409c0e8854b21ae1d9c33f8647064609043f189a920d2418421081a50a0208ec08280a113490c8e33387b303a2152c33f864713e241a48308421034a140411d823f020a028413a802d0f16405c3d683a10646051c23a49f193ee2a9c7978b8e8f3f018c2f990d5094a412434187670a5a199c19c90e30de24374439887109f6205c38f90270d5a48540e883a5020a16ec2af82e510561e7a031c06321a9265e43086dc80c745cc25290490ece29e42ff867f0cce191c17884f3067e13b48768997213e497c404806309f5265e5c2899713e251cca554a798cfe29e2505cfa10a8121be2f981ed066e0c7c31e87e28ecf1d9c33f8b1b141619fc8248b130bde1a147f78a8d066e3eec438871f10dd3fbe33f8a0b16263fbc19c8a4c9fdf) (ReplayFast.packedGroup 6 0x40f412c81b717de06f463d8bc90e26431430580610f1140f67e5855102d640f248ccfcb0b5a168c840889f8cc2227a2a8cc570a9614ac7e58ba5080e194c2d1850b0b36192c3718b1b027a46fc36287130aa224628dfc54b0a56194c285864b163604f4920938d0d8924669c6862f26b648e22a8c0a1039e152c29586530a1614343258b23163604f447588ed23821b8c2a886c520aa4e340828918a35f315c59746e38b5a168c840865f0cc21434288850f1ed60ae412c8257012605940af86e280db1444287806d018e009281ec5a30b5a095c5f78cb09f97101c5114c57974a002c1948fff18ae0d0c387828718d9315e09e8fff174a0ca400583190a56194c285850d0c962c8c58d89df152e2ca4349854d03d60a4c17c87a710463f2c0d2903d18ae48dc362503d8b4616b47b082589fff1c2c09e4c7d82ca035a62bd20d27792fbe286851117b307640db4ba5974a32445ec816917dd30263af817497b314ac63e86610a1a192c1688c571ed60afa5d2c52b0cc2142c288864b057e0b045d2867900164dea5d5c5e30c292e9629586610c960b044b48653027a14ac32586c5022e16b43308ba5152e472c18a4ba585e20c6ca128a9c8bdf2fac5ff853117e914de6028be505a23022203c50d0a2208bc0dd840706864fd462c4407845e16b43308537080e0c5428685110376142c58d88ef027a3ffc8cd850b0a1e31945ec80b1044248fc9f5828720c2319a29bc8ef27f5101e117850d27ea1434288822f037631645d2830506324f8c2868b230d2617bc09e850b163608bc28881bb18a62eac2d1859b13be1c3c0f4870b165e41cc41788670f0a208c11f90750a6e152c203862f15aa13ac21c8b0507862b0265ec4d716092e962d686610a22143c18a8135026223bc0124731a51601249a3470fa37e2ca2295c70f0a56142c93c452b8e1e2ce48cf850d0e622e941d883b3164632f429584f916212e9694d870e8e631c3c94d873100161c3c59c919f0a1a015402c805b07620bbc385828f23ea2f4c8b98ba4997b4fcc65e4bd3a6f230c2398c70f271a1c3c28592790e61246e48d83a7074a331248dd1af19a51cc6398850d16451cc6389870f1672467c2958bd30e624b2c9f94731873200cc3058b39233e1cc43d8870f0a16143c94d837107be246c62a93789237041c27c80a3123640f29f9cccb0a6231829f4c1191f294de6610853118792f4e387850b0a1e0dc41fd8cc09707016494d473183ba144428581a300160634387835927d22cbc290c5c10cde1484878470f8e620abc285870f1635248e1d083a7196d1e8e08e86c105dd1c3e3d18b39247e143438789230a622c8a59cc50d0a2249ca387cb390e1d2dbe286850f071a138c1c5470f8e1e1e8c286850f229a13845b783ab08720e2a5b7d19f0e1e2d2439885a30cc2166c31782210dae0cbc79293e69693168c2cd8441016218ba59cc7310f461bac8a6492399661454624473192460acc387813d0e161a943d1860b233e143428882eb036e1ec49bd8c95188a315c1d085150e62532c2b249238cc2192c162850b0a22464c491870f027a1c2c0ee93e905da467c2d185ad0cc2166c31780b316722f4c4778a9d00ba0c540339378967324145b7805d087e2e0c4828b390b8243c402e886708761f2c5a453e98a162c6a968d2f10c5d1e8e3d189238d8204743f3c2ef00b612fa3d1d19f1976334c3f387a2913f4fec79247a3913e467c6698cbb0e1e1e8c49182b325a1248e8cf850d0a2206dc63385ad0b3608b413d93f48f47467c651889f0f46016402789230b5a1984285851103463dc494593f2913f467c2d6859b03ba07846288c7b113e328c116820913bd227e8cf8cd31976467c3f3d3e905622f8a3d1d19f1976334c1cf802b0e1e143428881b718ce00c4a0282050f46227ca1382b1055e2f8c62881030fce026402e5427a33e0454968489f8a1a14440db919f18ce1e8c651925d0232045461e8be3028e11ac4c447a38b4616b428680350f46227a92ec59b0b5a168c02e828326ce497411654059246467ca0282b119462a742d686610a1614443259426a80b467c6698cbb25a34fa45f14923a33e1c3c330850b0a22192c005870b03464b448d5489f915e248c0d3889e8e1f1c3c8e08b288e1f1444285940503ba068c00582b3233e32ec5f1870f0d824fa4669543583c24ebaa02cb292382467c65d940515cd509600589dea80b467ca12940512d1509e6428314a84b0ac45f1846b19a6335436086eb0e1950168cf86610c960b1497e8469256e30f29ffd23918794fee09881351f8d04f609e8b2ca7eb3ffc511519f8d7e467a9f9c315153b2a5c54e8b2ea6f74dec5974bd3993a32542358bd2a7df16b4330926306853ffe7ff8a54a7d311ac57353e1952e0ccc52a53cb816e47d29d3d20300f54e7e0f18b50a713142c288917ea6fb308c1048c28a46f25a49338c3d246e33543758ca2a6f723bc2d6866125160c5454e8a96a6f3015421f807ca66b168c2cd86bf0c5d2d267a98b48a60708d461041b583b206d296cc3bb16a14b5e02a805316a14b1e0e481cd18814996329864b0c4e1b1292fc1cd014209d292ec19d01660172920cc410a2a31c2245c50d0a1e122c1c6523f987e145462e5239a58e307a91bc319028e11a49778be2a43b4b5c66a521383b23f8a906c50b0a1a)) (q (ReplayFast.packedGroup 6 0x404013850d0a1e1cf43a18749200e0e4c3db839719660e3423b80ef05a22fbc62e448b8156320c080848b0e8600dc288850f01b602ec05f802500ce3042245c165196a1dc42458273814a027c1398c710d872ef462e858183aa09247f1448b804e059465a848b0156320c08090070062317405580d90cc214343258f6b0585122e1c983a3072e122c65b41658156320c08080d90cc214343258581182202fc16180db1f861cf4638873302ca2ef47b586ab18b905962c08c11017e02ac641810101b61d143ce80d90cc2192c16181530a1a48147b58c5d13660b44652816517e5054e285850d037a07440e68cbb18e218ac1dc857c815702ac0a98581a6be32e2294c6d7058902ae60880bf01561cfc2948c2f25ba2e920d6c031035914a69e58152835b2ce462e415381561db406c80270cbe1984288850f196a054c59c8c5d006209cc0d68c7103824b9461780ff0a5232942c08235177a00d4361806518fa0092361c1ad18e22ce462e8027006202ac3b6827303824b9461780ff196a054c2948ca50b0208d40af8bbc8b0332d45d5815320a914a60e0803104662eac82a41ad835a2ef40f080ab0eda2ce462e82730062054c013850b0a22464c0588c47037e14a411086d7050a3044117806123ea30bc07f85358e561cd404445298a22142c8c980d917350b9605f8ba4835b02ac39f803505ca06b461780ff00ca3f1c05d81a9192a051c06d42e58a1614448c941ad83c202ac3b68b3918ba09cc0a98c47037e06b44f68ca5004e052c0a88c1117e602fc07b82d90a5106b60d68c5c84e732d42858511014a027c6388bbd23260b940d6cc47040a46520a9c393035902ae59c80d9004e317401880ab17e603dc0a982730e4e14d43618cb48a6b02ac5f980bd0a6a1d2c1db83ab0b0232da361c6610a161444052809f014631c45de8c2f03c2464c0d481191ee114d60558bf30e9602f432986610cb214343258535196e4ad4842858197a232ca29ac0ab17e61d2c08e91cd10a909ce286850f072606b4139853519760e6c9598cb28a6b079436190d884e70e4c32986610cb214343258cb707324ad459b41ad8a16143465a83a30f6e32dc361924e815747040878c5d035a08bc29a8233177a31c40558273012608bc19893e721da29aa139c1e125e21c2414641ad98ba1e2c0d68c710382160465a80a504e62eae285850d0c16184465d86bf0af1160662e81ad18e2070401880270a1a3db465d903d0b021c9c050809d1755160607f93cb185d06b6198810f18ba00c401385a30b5a14340f081ad0126160482c8cbb05de1e8c0e28709196e040c3938099051a059c12f41ad83c20cc462e80310ef2009c286858120b232ec3d181c5196e040c393809918ae32d43169435051a32f48768cb30a6206b419a8a8e997b16b4286850f07564e2c1c54c578146027c5d5cc2f02a22ef20adc41b09260e420a9c1c1038a31c465d850b0a1a1afc3b0400d801a056c168815317e5056e5d58cbd19761a9c0ad415382a60544652853517792eae5d582df0ca6192c52892670d892eae05a800d045e078c314828c801b00340828109185e056e9338cb6801b056c0068bf282b700dc8d780c51f8e315c5d581c3034a00c42d185ad02b6019412f89fc82b7142c288816502a6056c5de8c2f1822026c8c9923698af2eac0e180310a16144416882cd17e6329462b816502b630bc5de8c11232604148df9237832a4c0488c51c182d232925d5c50b0a1a0e4c5d58cbb0f6e0e6c05c862d1ef632ca8dfc09b02ca2ef28d7c2df1f864316330864b05854166285850d072640f45d58cbaa07b0e4c491839b0917122c6594fc38cc2192c8cd82c0997b1a94285850d0ec1315e16882cd17e6054c6524797844e3d82172c06524dd003600682d103860b920d4c0650259003616887970e921ddc0d4800d01d52eae0f186290af92e9607f80da966f421465941a983860b440d4480f84be3f2c12d4551866a281229ac50d0a2208bc11c81bb18b914ae04d80a11769101e2a78b3686b7168c2d680350072097a049ca5506b60cc42d6866101260ccc54b88ef27f60c5a049ca230a6a0d6c19885a30b5a14340498f6b04ae4e2413d87128127101c325852b0cc20afc18c85350a162cbc58d85c10cde024c130827b165215447e1880e81270d6c198864b0a5604f42858b1b0a6a194c2d185ad0b36095c12d8bef01261b14389938d0c5e218c8a68cd4880f14ac330864b05860afc29a835b0662168c2d6840700723f2c12d806d062e0cba203c52b0cc2192c16182bf0a6a0d6c19885a30b5a095c12f8035080d14d629a905906b60cc42d68661061e2a5a349cc8f059a319a29ac35b14aa0ccc00583310a56168c2d686610a1614343258b231636288c4ef813d0d2617140f5870b16524efc8e085e3057e0c643758969174a20743d38823105a14d25d2c5ab0cbe04840918cbc880f01b442b832e86b729542038a23113e0d6a2a8c50d164647045d5435b8a1a2c8c349850b1636315c597866f0b821b1c2a88261174a0c642818a97052641cc433886510be20b44238f5b06b60be40f589df04f62ca48e08614a06f02c4901812c9f971434288891983aa06da44fc89f0072168c2d6833b206e227a2a8cfcb0aa224648d78c57174a0c6420385a30b5a142c286851116362a5c2e0866f0526) (q (ReplayFast.packedGroup 6 0x1d94399918f08060b1c49190070052312c8328c48924706f47f187b0916f41340ca41ef814607ba427c40508611d0660e8ccb17fe500466987411985207e329864b0d8a4ac490e8b24848b0914006452981824b520a8c65f0cc2192c29480d682971444287803500ca009432f866102a2052c06b46c38d862c32315c50b0a1a18ac818478b999e11e45fd46db863a1b6a3a6c00d0e9a4c4c61c47898b8219bc7f64761809605f23abc66f24b51d3600680af170605f239bc2cf261d12ae01b80cd25110916285850f264904a694d805901c903660db8c648153194c32f80370076125a036c035226900360068bd70a1a143c03684c1048a32e42678c11015230bc08980d909d6055c0aa8391177a2fcc6598061018204a43ab87590e9a1cdc5e89065196e32d416bc3b7096d0366273806c815301b4273800d17ae02a49388bf2815302a465b810700da32e42678c11048a130427380d916de32cc23c898b238a13e402f8863196903660548cb7048a03641d58cb308f2256206cc393015232dc0368cb9099e3044286850f196a13e43b084eb07220ef2054c06d001a2f5c08b84e7096e00345eb931117e6207c05d80a90d4a016c1dd8cbb01b21b0464140d98a1a14440e8930905a20362122ccb9048a02a4036800d17ae194c32584cf18220b5c40f848b185e050c64a83f701660ac47bc86c485af091400c8862848b00345eb8245256e30ba122ccb9015201b42678c110286325416b8cb5001a2f5c1228cb7074612ac3b0931117e51d8608380c10ec203bc3f892c28ec31434287847708f24c8c65944ab801a2f5c329864b05621b12122c00d17ae121435e86c12622207c65d87b719064af400c82b903a204140969301048a31c216bccb501461a940068bd709f205c465b84850d7a1b049888cbb0f6e320c95e82b903a24c047cb4165846e1e22097c4e7051502a609780a902c904be0978c2f05ae32cc03684e7051632dc2938cb9001a2f5c9888bf308f225f45ab84f9095632d41b2c3f709c10b5e054806d001a2f5c3258b6f090a01541d78cb719761a9c64182b10e2251840d6c00b010504be054806d0982143428784eb02ae053c0ac815509ce0e445de8c11194a2fcc6598061018206b464a82f3025e1d5c3ac874d0e6e2f448328cb7259e32d20d6c65f0b56213c9a140a989da01b60d6806d05ae1c1405441ad80da142c28686a5035a15e438382d6835b1a94036800d17ae32ec1b28cb712461a9c64181ad0566311c98081cb0ec21e2c4d78cb9001a2f5c38b848b095630ba3c5c703194a00345eb860b0c5a122c6388c2f0142041c95d9055040a08dc7b08bbc8ec300345eb8cbb06ca32dc3538c83022a1a942d1859b196a4b440068bd70d4e320c08a86a50d8613e4a248c2e86cb01b435282d70e0e0d944d746c38a1614345ca406d80da1a9438a806d0d4a1b0c65c878b0e22142c288800b0cf2311c352850d0ec21bac6388c95041224a23c5ccb90f1622da48cc0c51f8d22dea4a806c8d871b0c65c474b8a1614344b646c380da1a940068bd70d8647c426e881f00aa002c99446c3997601b4352800d17ae32dc49186a7190606b408a82b3188e4c040e586c316921c440058731904a01ea361c06d0a4e182c26f800b0e621d2c61788b708ee13dc20191b70d8522de083872d0132020a398c74b185e13e4361d373196901b665c806d02ca1c2c26e41658e2202a665c800b001a2f5c4b284ab0d8630ba036c71500da02a4049415385e60b6449a40a98a1614344ae896112be258c2f590110b72153443a8cbb105a483494386bd0c2605f465b84f9185d01b648c81530e6202a45de8035001a2f5c0368c1102ca055c61747318ca6192c36282d706cb32e40068bd725de1bac6088c950e96050c61742d789ba32e2054c00d17ae02a4389800b0e6102a60068bd7022a02142d686611822048c0b28c2f02fa056402a8053009202d465280a9062e09546388237140905960a18cb9192a056e375871282a74a1c90692930b4616ac285850d0d7a1afc65b8c830212054c65a83a302b631c481883af18aa32cc61784f902ca2ef420f836482cb32d40518165001a2f5c03688b718223e5c0a181c9192a466c623415b996a2464286850f039a029416b8bbd116e3e5c019802f1966056c5f948b78b56142c2cd8511260219e497d800b23190b5e65a80a5039a00345eb85a30b56142c2888085005a3e5c980867925f24a2c659841f27c630442028123116d054e0849287241a4a4c285850d07723dec16b8153089215f46598c710826077c0198399177a4c0404e8f96923332e448c84dc93db189c2bc49b389ea112248cc95b19721e2e2558c2f001a2f5c00586c28e97003495b8bd68957002c0068bd70e6212ac608474587ee4dca361c0af00f6006490044ab82861bac64a448b82264d821c6c03500d909ce286850f182503be2558527095d03660db8c5c801b0364077800d25ba30bc65c8147192a133c055c6eb09b900360068c7102b2329405785a30b5a1434288817d00ae04340db8bf318ba095c829400d8156320c286851104e6003448c8c5c84e703640778c2f25ba051c36b8c9482cb00c401686c281b302ac64180d9039a07246388fc3188d03be0b28cb50156320c080848b17e602f406d874301de1dc413940ef817a00bc65a80ab1906) (ReplayFast.packedGroup 6 0x115c2dd92348bdf16ec36f42fb85f613122c0c5bb0ecd158683f8e848a570ddc7d144538d0a1554813437b8d3a51ca1bcc6692499092e3c3915883df00e401a85b30b4e097a0d5c345008e1f0c8e68378801f145400787c883230ea4a6c415f82620a847924153831e471c9a741518c220e9482a41339f3645540d9408780060ad2036c0f92599010e852897e807b08548744011808200445f38099001a0d642d5859b007a2fdc04f8bad25f63d84200817d022601b201ec04100222f9c01e83f7010d00f65fd80118086026403d8019007a00442858511240205f402b81a32189010e0088133007a010c330864b09160b02099c1330022088463b809d02ae2f12099c00b06ca010a06dcc77013a2f12021c043001a0d642d5859b08024bec663809f1789010e0088043010f45f400584e08087004404c817d00863f2c043801100da168c2d6930b27d501b602586610cbe002c03b84dd1f8e04cc06b4043810e197c330804300da3d8406b800b264d021e00880990cc2192c01e9201003201ec06d82bf0442021a06dc0110a1614448c9808782ae010e98b8bb5013e31ca01ec011013247d2008c0410a1614440a88c0101820044619809f014a2ebc6118f612326081406d40118082054460080c102a60104600850b0a2201b45d7809d00c2308c8c9862b183e3f2c349800d008230c41a28c3d007a010c0158c2117a6060400887190f861de41bd808703550546020815102be30ca0a8c0410a16144404f80a5175e308c036838d232605420afd35f1871054e00c88631871036e0208c1f0b0230848ca876b032205ac615406d8a22143c03640458ca6197c24b83ab2569010629580a3008a07bc2c08c610082054c0b380da82a71444285919318964654102936281b7028c0228bf70a5607bc2c08c61035232642d68661182a0c540a1816b02a6329a020c0a3008a14ac0f7858118c200d40328fc7017606a402080990b5a19843b587710e86036c5fb8191194e092c0af809709ea0c548cb40db89561d045e580db17b5064602082d91ce101162958fcb013617bc2298693177e0034295862b179214442859193176214540228043176614c4353873d0ac2209c316876d286a08140c8473d83c2144428591930cc2192c352862d105246aa353cbc31792194c285850d0c961b145db86a71741114e04d85ef0d262efc006852b0c562f24288850b23262ec428a80990a1a0edc2298bad1f962ecc298891f10022edc1688a768d27103412e45ef82c217ba16ac68f05260b522f7c03500ca3f1c29585810c5614442859193007a026433087b10826025c11788570d2609740b380bb001a16ac32f850d17ca2fa45f58bf50bde218c0c0834523fa2a3c26b881f0ef10976286850f04b91a4e29580650132104c04b824b045e1ec401a8fc70176160431585110a16464c020804317fe319c60e8c5119621d045f181410c5a036c39e87430eee1dc499d91950d260814a1a481f801a00ac285850d0302145438c8125171918ae1dc862a8feb0d141bc47b18a2214ac285919300ca00d47e380bb10c614ac2c08041008602646278c650302104c04b822f049632b416c877d8efa03aa295c0a1014614ac639806510c631da3c5c50b0a1a27b2062c62708910036006938d01891d9628585110faa464c3d8474d96721f52218cb3912d903760a080bf01b903160069313018904a6285850d02522d42122c1cf038e073462882b3191d04a6932857c818b1d3400692cb018a028c66340c5848a3354094850b001a197c06292790e9a147c965824512364a943298ccf17be330401380330eca306425584970f1610c23b2c50b001a031493c8cc12596331c09492e707be1d3428f824512364a943b2884f02ce2f12218c50b0a1a263c218898c8ecb2fec3c5904a82530034062850b24f20914965874d0252155e60c814117bd04a632f86530956125c49a81288863154c2a787f48253331c2d1859b17be051c64f86d70c5e487457840c5966e472c094874d056203140bbcc190286327a062c59b02520acc00692cb048a246c3a692a50b460314317876502ee4c444c541778b46166c00692cb0c5e0acc3a68177103e1ec42ab92fb1ec20f7c13d8917080610c466345579762155c5d9481f83c24aaa3b2c1e10a1a144460e8c171806041c0e58557036e30122abc0290aad031609482b3001a4b2c122891b0e9a4a942868511018a307460b8c03135e041c01481cb05d606dc6028557806205ea062c1290566003496582450e9a4a94285850d0aae03123a0c0371231031600692cb12361d34288850f19a61d040838037018a05dc0128065179104a600692cb048a246c3a692a50ca6142c28685110a1e192c3628765103e04a45a489af006e031460e802500ca2f2445b8177045e464c63d945b223904a600692cb0b461984285859b0a22192c094481f848a003496585a30cc2142c2cd85110c96207c094c62f232604a415f481f8e9a1d9400692cb048a246c60c8143198e33546458c9f103e074415c812d0442313c032828700522f14117802d22320652094c12d003204a25a4d2f5135e1d063a6800d0a1a2ffc3a0904b08ee3e7a59bcb83001906fe0df8c529317041c07c8bf892db00cc0188c5e926b1e2c6604765820e0b1e0828c8882ef00b43a6800d0a1a22dc0bb822f0ebe)))) (q (q (ReplayFast.packedGroup 6 0x320e3038c829997399c6c581411c3d06260c481b6997b340c71a82351c8129a6347868b0d1a29a265dc16d012a13da4f2c42b13c932961e58601083d2fa640384fc8c1b1ffc40187cb0f063e9c1f293ed0c1a2fa2641c095215d2a963e58c8294eb19cc4844a359eae1eb2515ca35084a28aa51ec6730a3528e619c893093cb10944f24a0986363292500ca01154a29d41998a389403280450483391479280619b8335140132e6091948e996f1a3c16d4cb5846a4152659c12311cd32c690192e9027d329e02d8057096d32960f585cb0b2d325628a83a1234d1d7679d8fd702464dfc26285950eb9322633c82be990b000c14c83292699320e2de85098856142263ec29b034531ce0f6833705f931c63038f4e97470f645d14c67a696205a630c2d30006015c0ee82b5058131760d182be85430a84098831098af1b2c9e14c5380b2442a624cf9118923daa251c1df03ca0b0a24fc4fb09fe0284251849f2011171e2e3923320ad31262b3947a9863103427b4009801202225c6c1f129b5085e059821714fb42e499c47f1805e4dbc1cc909881df03f41cc847901dd12be07e84af0fe211d2505c315240e198415091468d4f285c53e8a0f0f7e282c41c86a7144529f650b8a7d171a285253ec4e309d2284c51184a10abd282e50b8a0b1426284453e84e514292e365088a7d942e182c53e4a7f89de283a53eca1d14fa3d545074a7d8d4a1ab627a87148d53028c35686a9171a43d253dc5e70852223a535c69b2829162e2c6858b28fd1546535855113f929b62cf85a707e242e49904a5d9576099450649f18a1619dc33248e7a1a21b623bec6310c7627c23bdc6d90dea1bdc7ef916282a3073c0a8400783821dec39a8089000e00243be48dd822e4c6246bc33722f120d60ed82be86030a4c09183008db320d436c88770f5a1c2c46b483590ee45a441a8a508db321dc8b488dd10d21bd437b88350c62160c36c8a7e91bb21dc3d6886911ce29745368ff70dea1bdc31885830db2237453e4a6d90ee459a52ec8771069239e43b883510ee1bdc43b88690b06239c8b086f491cf21dc7f58a7a91bb29b43798a5c91af20d452748d3a8124f62466c6cf0bee173c2da407fa17201fa447c4fb2882184a43dc26527a51d461e683568c6f44b429083fb22791486040808300324572239c0290056009c6b383fb1ac911be359808682932374472852111ce052438588de829311cc467852111ce11bc4668637063221fc4658149189118de34d887b0e0a23ac808887510e220647eb8c3111ae21fc46591510242048ca0a88b08a4311bc46684e7119e18dc29088de8c6f233c38488eb0d16435c46545218ea2232a239c46f09ce2332237c46f11ae1484473870b11be1c14618907911d511be469847311ce11bc38288ea88df232c24d86370056009c237447391a6009c44788cf08e623ac80888730fc2314a239c69109d223141bb88cb0ce2113c7af913708e5314e46586711451223e4698027111e232c3388a290fba1f847fe88652156210a447c87f063e0c84458849d111d1d463388751219652923adc571225918de92287dc8293009c09186370eb60522624c329116130c62dc8c30976700ac5d94c47a9724daa280c3390a011486014802b0a4130c6014802b0a9a1472617c02b004e149c237475d8c860bfa3adc75d08a21f8423946378c6e18d4013812302924a8c3ad475188a211ca1b6c023030a0ff41b640eb81f60b3c07587511f051f4634883770bda0f1422b87d1081130762f98b7e8a03069c280482181f6451413a429f8cba0a8414f81f5228d140628088210b0927c684884c48b1316242c789f10db1305e2f8868d0de23d0485840eb81f603aa036c0c100d9003e0e5800e905f1b1c4174a03a1aa280a5bfc68d16fd3056338908c97c717ec5f142cb80060b2a609d2970019304632d808685cf10941734c058daa3d8a094c3b902511b6e2e486da88ff17cc23f4b49817e2d223fac3950fe90b960a082e492370a6448d4c03813606525ffc00322112fd600190f8857f000c15f42c580060b12160c00305812fce2e8924697d31b349f84be5800632125f1c3cb285d2f6e2e8948497af008c9d84bd3800652625e4c6cb28392ef60159276976f000c9144bb38b7a50425d8c34f26492eb610e9362975719d43764ba5a92241dc9114ba1880a341a5cac69b092d2e3608381050d592e0e13d8f608303045c8f881810d3612da0c0c11723c9054e0c0815296df107420b85b4967302841198b39227d2d260a28f88967308cc0e0877a966f0cbc18382c380060b0a3f9c7f301dd29de247866494e33c0469484051e09296e35a86bb23a1021e08b8086941716e434384a1247927b634384a1249126362f3882d0fa6109486942e78782179c20440f183860b44173875101e1262e11b82351d5d25b668b8d0f046634a248fc01d004204fa48dc003064e0afa48cc0ad23a922de07e80fb1dd5215e001829d058911d607e80ec88df11d431a846e909f17342b8936c811f027c202808e904f19c485193b4903f1bac7294801834e14022cbc6cb0b2d1f261e28fab20e11ec63388a5a8f0f17dc8194779863a29c22e1c6710b851dde5058f648ee319c42e390a31ec91dae2e0835d28551d9e2f286148e7b0f0c85e4719805e426a353cf2b29211a1622b92348c57) (ReplayFast.packedGroup 6 0x648288e9a8f831c0c1db91f90f820fdc20992ab178a31946568c8b047224fa83cc2272189266e017899aa0d70a6c16149838eea0a2c35986b913060864115906b239141de1d9834f06dd41ae36891d10dfe3a642da939d060e4ee24c1c6ff05161b444c187030eea0864368822b0b6a0a2c83e86bd044e088465386b30d823a4c8328257010e41a60c482c2a0cb3fb40b649838222260a82cc01f2759414e111906a9d2743047494f6d9eda39f2828c4ed09b9262e4c5896ca09b12147a0504b9ae605146ff503f80ee01e49a24fe383a23afe0828f9683ab07540c44e9ba68a01f26c1cd830282384a6c9ceff028e364a59dce3d0c2239622aac5590aaa2cea689ce851c4e05046c94b1f9a262c7a74cc6d123a213b4a444e918b7219ac91092489a07340c4ed482f83d60c744174dbb9b763b6416c8e9a845308a499e4b198b7616e458c4dc3951e35862a68a8c8fa32c4c5768acb0fa22bea06ec0ff01b9266e019899a97bb07340e38d60963f3a6469980fb1aa52c5e58f8bdd162d07160de81b9038936c67f180f9020a36c43088dc29ba710a42158aac9b7b3afc0e481d11d2136b66d68ee11b9a0b447554dad9ba636f41668dac9ba70b3c16c8e9c9b53374c6ed85151b5140f616782d91d3d3fb627a89168d5f16843574fe381f204146de4fa380c2022a718c1cd038238c27c4c0d71f8d2c7e2ac8b1e9edb39143088e8499cb00bc6724cfd814233f2791cce919f9344e07f8d129c57071c0e68e2a99d3029467440e18392038278dc0290a2a0e8494c4ce5806200b46724ebf9d12072c7764ea1805e3a82675c02d19d53a860168ce29d33040407f80f71b3d38be0e18e2e9d271054283473b81821cea6bec4f50e2534e60ed81e1057934d600182eb0d89344e08280f91a6933f68d98cfd1a2534de0ed81e10585297652e89c89a07099450f4cfb91320994448473381fe1cca070c10101c20ba2515c4251591289e0e6826ba28a09aa4a2cd7d128a34da512c60b144a28ac5134ce9813a340a66dc3971e35302607f8174947b3c8427c8f22933300e44cc499b805a33a24ccd359004a060c1624733820603dc6d2408b81161ccc604499581f2041c69c4983a65e03ca4b8c9d304ca285a4a2cd4701d636224a0c233046e336a075c0c101d524fe19882cd04aa27f249dc55114450b862e882e0897b044425e48ad805642ea3fac53105a222b239dc2cf2611167636885a50b3a1b3c38887130d7a18ba202c40520ca1cec3fa42ad855a199240bc031005a33ea3fcc7f91d7a20560e38e888ff307240e68e86838b1fe40e281cf03823a820e2c7f91d26071475f47f9838607440e68e988f2704447d8464f83aa06ca2ead123004915ce22890688a671144473451d8d42125a24fd149212d001e11a800681e303ec078447d8eea41f21f1c4a10ff23d22105c20b12c61c1c7f1893684171c2c4b141ab9fda258c49b881510e61fac3c988751f4615cc32e86570cc2198c15282a9031a3e0c7c4829b0522193c34794cd102e082c33c8f9103461b1402d8057037a24a441688231032179436686570c9e07ac2df895f0a0a2e440d583c52942256ca3089528357257443f84990d1e17944aa91dd12c2153429994d3245e146c28e8a3d06be10bc2168635035603a423e420b9f120a4440a88730f263e8c34794cd10ee1c844388fd70fd621d43c18573055206347c1829b053a067c93e83e309b224a40f5888310fe25744ab895b1fa211444de89550986082c133826512623db430389591ebe0dcc24f8421207d082e2df820a87c7175441687cb12ba0f8c4a948179f063e8c0cd896487c710ac917854b07c644ea40acfa31f06205c49b45739f463fb47c48573128a205443887ac902b3fb42b98945034225042dc864f1f1206347d19033127e197432b86610cc60a9440a89710c621a2c346851b128624ec2a5915b0d8a24e424c8429146925c640a81a10ae625047f689451f463e247de88770e42260a2b9cf83031a3fb47d181a118160a4434789951352141480f88710ae625c426c89852096266a2b9c8150ae626124cacfa30d1e3e0c0d0881710ea21c443b88190e42257c4c1cfed1f4640cc605865d0cae198433182a50522141481e84d913062654825897e930716e40c68983147a255a4c1c6610cae0a4432e864f0a96153436284992966260c4cc920f239e47724ccc50512ea412c4bb49838a0a260c4cc904b8ce64ea281ec953031a15cc4ab50338dde1c527d1c9371f461c144b44fa392ca3e8c7c14fed9fda24da1f1c35907c5162e228858b22713fb6383870b1fc73e0c42289649f5717240f486c7078a17d47d588330ffe219c815863522653eae31f863324a53e2614c894b1f123eac279870909ea1c147dfc95512c625744ac89570b02259a7d5c93712ca3e8e12089569f1324dc19a89689f070a644a54f3988ae42b47a44c05913e30121f0c5bd105a1f2c1f08f390c253dee54a883714a53de67e88fbe9edb0f147b2c4f112a91de60f587788f673d6c7958293066a1eca417c3c50bce20ba7b1c003229d3d5e301853e9e9f44ac7f948318d9610ac1e1861710763f5c82888308a5303041d185290a4e12ba7a0c5ab0b46107a1dcc0b307624c6a062c3b9018939c608d84b69c6b000c8804d6589363d5ca454d0f8c0e40fa669c4cf02d9)) (q (ReplayFast.packedGroup 6 0xd26a1f89bd06922afc34584210ba24d045904b4b96062a243388381149128ce273863d890618f4594458989ce28cc2c48329090618f2537c9f7100d18f65708a9115fe258c52783351ad51626273848315c20c642418a330b1218f45934589964e13c42c44a3389062ca231ed15910be3ff4795863d1f6e29645378ff314652966338845122be3cd231ecaff0ce2114479a90710d1e29622c4cae116a6162465284511f722b3a2c4cb530ce23f045508b4b22b217c42c4863c96a72d4c5c94337866e28727e0cb53213e21c43bd4b5388a22d4c7dcd25122b13d9e82e91589b37428483989d4932f17044ea463189f6265c40386350c6227da4cbc99709f53296550833514dd120e7b38d9b09063294512800d06b216ac2cd86eb080132967b384831b363ee4512800d06b216ac2cd8ca508013ee630587129ecf120c1108fc10d9e3d9c6cd84830c16405433a84810dd21af41548fb9219e28922cbc1ed0b2d433e9378647003a4c549ea4347868e2c42865c7030e2540562bd92c5202a12fa121c243049a16d26cdc60b09060edc278927e8bdf16ec9a885ee89073d9c2414ca589ca13721c3c38719492cc658690d51661138e27184da927715449f0893a9ad7048c2994ce399c608d46cd4d3d9ad605046fa485590aa03b40608d3ca157139c26e50998a8e18227b3c6eb09ba182c27287129e432c3486a8ada9d2f1844663429f8cc20a7a71dc6a5029121ee2df887a9c5716ec8e14dd781ee4822674c0af2131203e2d1880e932b028467440ff81fe26526d8c5cf1ecd29b62d78a6c919b14344664c118caa30426a4c5e92241037e01380de861719ac1854151814a0542695c6d328252f86001940e84f32f8413c8c3a8fcf42e47154483890604743f386c109051cde019802d1a55120e2418fc08a0f02840518ed2890f0cb47b04483a156182c27984870906375c6a485070a41120e85591e70906182c27987150d7a3a5c352848909e2361471d816b1b621cda71dce9709e213cc24c896d066238ea57ec03315f9375e36780868e6f375c7828f211dd2030439b4fcb816e11227e0c60b140713cc389496d891205b2372cb0d1406433a241c16109051a7e30587148907139c241459d8d3e1a6c38a448382c6121c278860b09061b9435c87168907167401b80cd09060c1ca01459da15616744b692f71f9525b6855859d09e6182c7e080671e9a014c09f801f026609544b6459d8a0e474c2ce8480a18313cc38a50ab89e242aa183c6d5060e4fec33250ab8c160edc8fc4fcb8daa0c1c9fd84809c7736c471d4daf859e0b346d74fc1a156472428387130d9e47440339347065604fa71dc95d146a25a2715cfcb00f538a604d80a11a2d374e7158e29039238ea4fdc2271ee6014c0d145558aaa27ea3c7cfbd1f821d9a0bcc78f02f136166e98e2284f3050460d427784f209dc02e4d498d9e002c237871484bf361412f8d5b0286352212fcd85028e097a6c2cd851cba050470b50b3820a03e46e041ab857a06ac16050b19942050c60d4dd39c0618447134a2b9ba628aa856c0ff1afd42ae37286b90e193a5e74b898aa147274c545947114953dbe90c8616967f006c0c38f6e92db25b475949fb93f62cfa84dc0c7027d42669649200a0fb0cbc11382c2a0f342cc16242fb88a20bea834c77521c510962128954a0b30c6c18f89dc939327544e489cb139a273c86189d286a70d4c2325019830e06ca7e5c5df043216d27dfc3cb26d5170e5878ac915f2170c56d4f23a6062eba63ecc7d00ee4d6267eccfd1e453ec616882d91d713ace7698eb3013a34b2515ca2b15693ace7598ed29b0f050c0a08d86944b08849eb453f8c0a14fa4c5ce231b1e050473e496d944a1f064c5896d0f823b3a7d6d177065d075627a81d49d67375c7748eb31a5a3e5e07d80068a0f4e3441741d58a0e07543ba93468a0f0a2c38286b90d7a1dd438181d51f2e141c3e8c1170e61141e7b090510eea41f43058ca7051e438c24c84ed02da04443c984b70a0e3efc1d983691a263a5c35791770fa13e5e0ea877501053e2614c90229bab3dac8344afd805e3752417c59b0b5610023e8c7d10a9a2a3c4eb8acd164220bc57e4f7998fa0b0259dcb3b1cbd3a5e9e486111a2536c64ae842912a9175693682a10ba931f663e82bc901f16b44074d7d9252099449847c184723a5a0eac1d5051510ce2198ae489d31b4419f93fc83ab41e403c87c10da2182c35286bd0d821c14653907d03aa045c46e91cb26224cdc2378fb10cc216ac00687b725561d9400892bd057e40fc015821d09ba45cc2748fbf1b623e5c3d741d59afa0752749c6610cbe3e226bec7050c1635f212fc1451bcd07563e0870320f21b0435986b9194e41fc37f825f00f241f438286bd0da24c140ea85071d261e4c8f78fed2899097e43e85df0da23a648e8926d1ef1075630585df03aa3fb412f87bda67e0af212fc1f12031075603c907d0c16438c83f8ca720a2182c3689099042a3eb412f8fcb03aa06dc8f787bd20b2199284ccf6d0c163efc03b86d117960af411483cd211b4d64160507985161dd483c81170e0641f48e5931127ed41fe027804b096d41e63ba807d00d61b043e086d113071bfc49fc2c1057a1984114400785a2001a3e0c60b13060884005938d0b561dd41458ca70d821f0483c811701ca) (q (ReplayFast.packedGroup 6 0x2b824e4caff18622b6217ac68d0d9a2acc5578ab71576126c339858b0bca3bf417a948e92671794a4745b7a8e2291a2b1c5b7152e302c4ef8003201651843858563063625a22dbc5b700065182252cbcf15ae129457945b79816000c805870b0ac616dc54389cf063625622dbc70b00061bb42db859924fa27245408a91291621d4416922f1b861a644c6893293931c2c2b1927d09d6272418d8c08986310ac6b2456389d6110c2b14bf397561c5228ccaf30a322b5a5e7c4a109362b8a045c08b0e250ab619a89368117022c29682ac8b0b19c492b41f983f20c8a156c2ad01162c3c55f87111dfa2c44275834715922bac779858502d221c46e5871f08f241cc77a8b0721921492156c2ad0a5a022a45bd0b3116e369a2c4c2ed0b110ab6156808b0da62e8477e8e5d09f23be43fac61d21d61fd25d0cba120b2270c1908a949743252c494831d12cd1eee17682eb08811936a0f82be8ac73bf472e84f91df11106220843f00b914be02c9352855b022c156852d82723ca2156c2050c160ab477e8e5d0e22041c27c86a51df218b43138ec71dfe02841d381cf04ea1e343dd85630a5a4dc40a491e11de9141e9b3856b1ed50ee60e58c94855b022c1dc83d507b60f3c2d385b30e22174c36984d5153a14bc604825f043a085c15643b981161b4c9ca87110ba613ac1dc8a9d179e141c7a38f5908c217dc30e864d072239f412f89171cee2e844aa45078da64e542834bcf89d61b4c9ca85d31812141c7ac864d04bd141e0b18bce87731c442e9808b17e62a741dc8f471eb2118c230861f00ee439c01243b989d61b4c9ca86a50ba60814305815d02c2058c1dc85f70c3a186430f935d10ba05248d18507147a1cdc0e782750f1a30c407f92bb23c20e9c78c4c31833230c21dcc6d30e5e07cc10a93950d4a38a461880ff045211cc1dc807926ce418435f811e8773182c2108627077232940a38d931a7635dc6b38d8d039e00bc64a4ca592ae259c4ac86711e961a3486e4c319c524bf48e590b300ae06cc2a88dd11a523b3c77280071d5d2fce04584eb0e22174c5f98f590c9a097c6048a9c97e7022c27586d3153a30240a38bf30c3a47249c88c311b212fce2e985b517e636448de8c3189f2363a604c95712a6256460b895497e7174c8e5805127b92f3e2a88e668c9b187430f82ad0b4e18649ae84d705661932156c5d30da63d649b384d123be1ac435b82ac97271b4c7d44b5383320b4a045c08b0e252d2e14f84f694172c3c4e9832112b9049604d8fa28117022c09284f71f120a7e36a81f50ba60a7c505816321f50496092808a909313e47754125824a1c42209cfd924b504962e886d509ee17ec9ab8fe904022f8c937885d0ad6170a045c849152a2d2c4248b531dfa397427c84f71df2100c20987130c5a30c46918e291dea2c0c083808b1b9611e457a408b82ba385c091812501152d4e5818af5153a52fc82382d514a521265a58849150e2a2454b88f5150921265a98efd1cba13e40838ef909ee30c420987110e26100c77a87370f0e348c352860b0c4e18b41cc814901363bfc76381cf20aa405c39591a7046e1cd48c7884896a70c7c4b4831f12b61c44389831f12b20c7c18e925b0cde24a43ad895e96972bac57c8b11161e23d456d4abf951652bc58747db8c3a1f6a519c5d31fe1156e2ad8b2494072a440918afe92831a0c798419b827a2a24524819b160105e692f80a102f108ce4a08233046e33b24a0ccf3046a37ca46dc9411ad208d466e48998c3a4f52437c2010d5e110403d455b8ab62b8240ac1cd10291fd65e787db8c4616d23b5c3bb076e18ba31ec397073a3c2a244c00d07420e54661446d8a9e333213fc4e704fe1c2c382863d065209fa1a4c00d005600445fd802f069109fe27384dd04fe143435e86c119aa322c2368037007200ec5fd8c650fea3302236c27f09ba280c3608c8b0d7a143428884b309621a94241847708da227c0dd8c65091203c45fd446d99aa322c0e885a30b360cbc3ed82050c5e31dc9ad8c39020a451492f434981f60304a25427fa5d613cc13f42818ed62a2213fca330e1628cc1a484b309620c64236832f04f60a0213ec27d04fe0172140c21b0502213c47488b51132404c46d47db85020cba236c46d14650a06140828300b91df619a8a4e869313cc1a4476b950240a4546446d893211b235ccf7522b10d2697583488d171ae418346318d7a170e2e8945c8b130bac02e43498b121c2c1a445c1866a290a1a4cabf0b120c64197875b06922b945428add0cde0e04522434989ce1624197875b063213741a48b0f12ba2be45458b070ce2048c2e090730ed6170c4138867156a17ec1df881908722fca1a4c589065e174c55f831909321a2c35e87db0efa17ec3178421169618c41a4477d95a62b1c54190d702461df23edc7db16062a244378f67142a10842fe862e8fb71f6c1a44abf8b121264385846d952e23bc34d8319065e2cbc3ad8b1b20e6217c7ad846d0da6116c5d18a55272a3cdc511446d90be3ff443287e115ce2cbc338896909ba2c14228876b119211b45608ad506b20b823edcfd91fb61b723b8cf2b1e891a2e241831909321af45a58451069219c48ac86310ee24074432885f01461f847fe847108da41c4604839d0fb50d261a48ad30bf61bcc59085eb0d163f3c55f843924c1) (ReplayFast.packedGroup 6 0x1e003895c826f1a541498846800f2c443d2870b026e1e9410e83b30c62329c3ba907f0daa11f47b0808300f643a42e88f7d003a006c0358b7f0366097c836885d17c613dc7fd8b170fce05a4142906d07be182c35286c10d7a22643ed81c5163e4c5467e898b0a26001c1d285650fb210da318c4dd09d641fc2708f7d28a61dd424c83fb00f6149400e92ff13921e1c31883311f76282c3c94631a1d245da2cfc29905850ece64d821d843a1c2c3d2421d876604dc23e84dd043a268c359832f04be328464f8086843b1e941d984f709ba04dc23e821c8aaf155c61c421d8ba61b042cf8631079608741108b7f0579167e3ba859f0e7a097a2cfd07f0ba617ec425811720fa35a410c865d0cc2167a425c4b7144a1daa2cfc29d228d0ece3d2870b0eea04dc23e83b31ff61b4c360846f04be167ca33907c8fa32f2c614479390e621c43f5871f1a5e2e1c5a78b9d06ee212a1d9c4e1194e1dd43d286c107660cbc1fd85250fa23de21d9c7a509c21dd4275813708fa1d6c3c9938d07664c54a2b84b7003a044496047938d6613842e88ca70eea41fc27586d300ee1e4c9888117010e12dc2d1876b04f64b023c9c0770d82132c6ac87930ea242349ac907c9ab301dc2758e9328ae4b02412c5fd23011e963d28d59026e11f43898825194e1dd427b8c9b051e3edc4b88d93279125c64b88b0a9b2704dc38988250d821bac5ff4d598f4a32e658585e515f22bac65c8a8a96ff329c3ba88dd266e10023d2c77520fe04dc36984eb20d21e941e78b7f0e2619d426c8f430bb63fec7a38b1708021f9c35e86b3067641dc8648f9921312dfe3d283cf09d641a409b87130cea13647a185db1e8e100418c86bd20ee089c17e49c580363e6c12d484b970e417c5b64825822e039419480cb0d6646123d2c4eb16162b245758a2b156a422c2de83c125b621d239ec07d022e209237cc65724211a2e57c8aeb0e7a2ad217ed0a316150a7e2f2916a826f2574588907f026e13dc17e84990df20a7c38581211416212a14fd3fb026217ec2e9829f1f164eb4359868a8df30bf4385813702421be43d28a8a8df3058c17e813702c2048481789c50df22a2a17ecb1105fa1dd49a38c0b0e250bf609b877502c2058c99382fd02624d1c977832b0d82356217ec4f7194e1dd46c9828f02422c2c56d8af915d62a2c4e985e522a22dfc18d880314023e9c30382fc9b274c9c33a86cf00161acc639d1d1280504de3ba907f02421b4c2678139026e13549478d930e1636946398b109b4b4e547414c73951631cc18f8b0e98e72bac50b868d18e5364e3ba8713181601ea4e2c16102c640bc64d8a011b262712425caf915d62c3c4e9845710961a342e487ff0ffa3f7c3e587eb10d211ec8398373160e2f8c2928ab506b245b23d2caf915d62c3c4e9884b1fbe1e9237cc2f115f22bac50086f89b3f2c3c6c9c31f15150bf6090825b03ce0bdc17e4d8f95921fec55a4d8d86320c6c7d089d298e731cc46b4d6b9fa64bda6b4c32f053606641614d5980ce2ffc09f4c739e7a31ca698c699036d34be6cd907316d134b697b8ba29a2b02747cb4d0583aa2c2a679ca2b161533b682684f68b3f1b4c2cf85a7079e4f7266ec0ff0e6635625a4c027220a2d22668ca2b23152c5e92a84d68faf2c5c58a87d71649332602c80510891330e0f186c4994b077c7bc4c958c96194c3624185830a45fa604c3b121c12a8e2cf85a70c5d28be5f9871293e716842d4862e8eab1b4c26684eb00de16d2172c62d0e2502fe05f875505c9279651791fa93c3019c84d49c585aa2e7a495c92b1347268c190831f1389268e4fa831b1545253e4f089e513e50b565c58b87154629cc09182d49257268c4a7892a979f126c4c84bab979e261a144c0fd1755076e0ed821f22fe3e44144818527152f3e250897c969702cc5a59372975704246cf40a18142390c6828e511b4a3e5c71b4b7d820a03e46df46518ca234ba4a8c95119912d2e87491d880db028c036495189f23342496c6630ea24d62328cd2d09f2341a0c8c1910b263e7a324c6490ca21b1218ec951136a0c744964b47a69201ea35bc6b70d621992579c0b323911bc653486f0957f0e6c78a4a3d947a3a12050cabf0142026c68a4abf9c8602746824ab781f63692559ca690de9001e76b8eed1d6e34c40038dda954f3dfc9374a6780f60fd400d913a945f0ec41d583568f8b2d1c3e28a2e832f065c15f49978b92265a532c5b521722a9a3e2cb6114ca14045be452d89f2389221ecf071e0a13e473342818b420962045c08b0c96166c3768713087a022c325859b0dda0a045058c9e85030a0421e808b0c96166c3768c9f16962afa21ec08b0c96166c37682810e261c4461c92a524ca13dc21d843d0b110a06045928f1ff5022e04582810a5a1f124e4c68d0d1e299a3e2caeb15f22c4456d868d214a2eac38585db16162ad42f28fce8a5b14b4140808b24fa3c843858aeb15162c445858b0715b6113c3468563068e3ef22b1c6730a0a1b3443988470526292a1f3c45711cd0a060458281190a058c97942f59b4e39dc23c8e808503022c2b1927d05ea2a1c542849b07ce0a0217ac2f507cf176c8ed42f5a4fa0bd457b8b1b160a2b04573849b20510bd693e800320161c2c17a8ae915da2ac456b87c515e10bd617a89c9078642f42f28b1507ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e46c881411c49023e73b8d5b1d02023c01393da96ff0e8c1cb8f1896d7341c71c8da71ca63454722440f804e00a46a640ad815a103a5a7c1710e671ccc66e80fd1a652cfe5a78b3f1e3e0e847864a5794ae3772584c7cd16112d9e5b38e7b073e39aa5b3c3a3073a39b25a7c3a3169d1da60dd81b90036014c04b4289820e0a22207c40f0ed12b465418ad1108a290a5a7c39d074a3c4a0c7c18f1a112cfe1cf83a71e1d2af655e8ec48fc7292c5888af90fc62b22595c02f005a339a58fce551c1e05046c04b1794a633345264b099b063962575cd9519ea38246ff8d151be9285e76d8dc71d86285c68f4abd9dba37246908d151d4d2ad66a081431aa52a966f084f91c2929ce0a288da94c334746e28d151d4527d63e689f494af05146a84a378d1e26f20c1c183167d27d66c189f4938b0954057931f21d22712516c1f308b9285e68a8ea48f9b1f340a181471a8d1f366f281451aad10de69187cd1b950ece21b83b294172c3486a8a2c941333446794a07806600b468c472d87461cb2500ce051af2050472347698756112201ec0b1007a1da24face7d0dd6396240fc81f1c8d27be297936093d317f49d9435b8a1e14447fd835b1eb91d86024876083df04e40f74771885213fc40488071fae1dc24e4cc5326c114ae348852a934727dc5f4498da04223224a7c4291ac91cf6571873d15090f8e21483e286f32e141bc88530b0e4e4a24fc3c5093d1f1e21187c7201d241e211904e91372cac54a884514a52266808908b1599212e56a83771645211e8378afe8b2f17a42cb45b78b6e2a1a41fc3391491201655288748fb305cc85447cd9d8e345475447b182424a723d2c45708a22b5a3c9c26514211e3e864840107a23e3c02a807a8f03394c9fc8d7e8d0b0c843424447888e4a023bfcd9b15b91dd630194208c1b180c12d43818b7e07ac09183810786183239ec84514891a2e1e18a0906360d82344c7dd2835190618d89d08c7f099450945d9a0e23f7c43b90488b0b156474845638ac62af21b0c63306c115be06893ac835f06bc2b793ce8ac71a2455745438d1a1a4459144c9866a29221b0c63f0c7219041b084c8886710cc595445594a6140459043db839e09ba17ec1a10bb10b56438871f140d0a7e4ae8007800e0a7c3828f20853f2c3c0038455067e0f6c003829f0e122c3433484f505fa0b5222ac00709ea001c14f82fd1b3e115433482d595f2424416a44558e122c3216acaeb1e922b2214fcb0b161e0b54003833f053e0f6e8768a0a853f16ec00384f509da0a7a16acb0f05fa001c6cf84f505aa2c2a17ec4ed000d0b562dd829f95d62be43428ac8843b18049e7400792ba2c4414f8455043a0a7c00385d113920b5414c86d505fa282c2a1889f03f63c949ab83da8a87285c2f9856285fb2724876849d06620bf437a421d800e000c16a821d0652518210ec2d502724f8c14c9463139208745878a1713a62b6c2e485f30b09001e14f82d50e7a001c19493cd0d15001e16a829f0e7a001c14c84df0eea282c3458f2502422c3c5758af9156a150c42f91648eeb43b49f1832706620cec090814d0116241c4868c1d11351cf609c93e308aa282c2758b0f15d62ad456490f322c90f6e0908aeb159249641ed468b942e17cc34541ef913e057c19d88050cce07ba322c89f03f60c8a14fcb0b05aa191439e8329279a0a7c3ba89710e2a2bac9e682990d1a1dfc18a8311240e16a433e83311f7a21d43c28af9217a161c3c7854b279e285c4e98a4b107e2c223bfc121291e2be23bac2d50c8a1cf419493cd053e4f8c0908af9291e2baa39ec329279a0a64001813928c24f8c188897113920cc47de8875105a13ac6c74673879630121edcaf908ae13241df83c5180a2b220f7c3db07b207bc012464595d62c2c16a873d0d1a0a642f287750c8a2d9c4fa8b8b13ee523c85e87810242165410e8f25146e09949d5464585aa1a3439e87750bca191410e81210ce5191616a868d0c8a1dd609c821d161e17942dd858515b51cf6876833b16162b6c5878a170f62292a339c321291e27ba322c5e50ac72be43928b0e85fb21c438f8b0721e22c3a16aca8b16220b54790870b19722c4417e82d508ab1c2c79042fd95d61b9416a867508aa13646c682fd09b2302a22ac45513a60c6c17e445588aa0b541a385dd001607c43bf8b4d0d1a3eec2b188750d32180c5858ab5159216f44c6456396162ad45648b091456413a22acf2115d60b5422a8a170d1a0a7c50084d91f7621c479d86751b1a3cdc5254455942e0d0c3468a01053e07b422a828712e23eec43a887109d61e0c79d84431d96253c18d93ed2852295a22ac68d14020a7c7dd887510462b6c525844f0ac62c1c89693830a9641d458443618d9a0d821c0c45727bd0b56545871307022e1c5cf8b6d214a29cc19a829305aa367c322867317321d6c4fa93850be213ac5a7438196220c7c38980070dca11541c086710e7a29845b5875b0bd61dd222ac6e50006272418f906d0ad61a640d286c5068e0b7c525829308aa32da1c0c38114951dd69c289e88e7b19c43378b688cef1a6433b923a8c63020c03d8b4b0ed20ff42e8806b080115962fd84f688fb07ec3e643eb87d61f6a21bc437028605146ae44379a96051c6f443b39c32361c72f4007800e0a2a10ed3e31415001e00387091a0a) (ReplayFast.packedGroup 6 0x3eb4100931e85eb0004941910d000e41040ac815702aa00143888329138a0344252893b1a0503468e7906b036500060028001011f1b3c81c4001800a3d840008005000603440478299065244c438891770df6117c154c04f009a012402593a6811f03442798005065e1ba437580d100021c543fa8aa705ea0aa415582a30dca4f245ee836712da023a1b3c29d0536198c32b816906863a0c2fe805500a60124962942d217218bc9ac8367092e0e142bf42f581a2000400182f502da125453b42f581a2000c2468481000a0cbc37586e90e2a1fd40008aa702d21b941a191a51d06014c02891a105ea0ad407286a1003e06dc66842f593161e040e682f481a30004002836f065244c438886fb17ea34bc1458bf5065245dc10085a105321c448b786670e2e17e400187f5154e50b468c862f10de0154024805117620ad41b385931fca148c4c593c901a242143e083ef14150dbe0008005065e1bac003828b06de1bfca268b4b262215921b7c00500020a2c003832f0dd21bac00187150fea159415c852106de13dc5f18bdb1b6221721b7c5210fea0db432a846109a20ad402c805108020dbc30c87e68acb262c5c284a51d010fbe5c282f5038e38b217ac0ff170a0bd438e436d9e8e26721a6c34d0d450006000812100060db419486e911b613c4273844686db00042798710800305840028001239601449a3400185161e4419486e90006236c38a85650dd600147a693472782001c40b91a11e9a0fbc0b1934702ba014c9e086d7000240b446681b919a100060b1934702ba03fc02a93c11e9a1b5c033860b0652000c2d489f315fa43244cd80010cae0b0c291836d13f5000619480030cca3d8c14d8203045e469467e84a500022b4478e8427102a415257ec5a907de13ac7d7853b27f9205e170840109aa13da29dd4d70a764c8c4f9456581aa134c2b294888f230014001832f0e2e1c4418485f90df62fd48e884d3275a16d42e88f4c8e8f0ca469346f9a4161d1c3c84545892a123c5fa453da0aa309225dc23708791056018802d102e342c27c8d0c87bb3efc27b43978b9a3e421aac0030df10d3608b92df09761512080c5b30b5216c42d08a6518920952002c32d0e2e44c438885f90ba61b440028c5502ae13b427984f5205e08642da84150ba61b442fc85b5250631543b08327065a088453e92e519560d345518113220615fc6b4938e800b001419690510e21001619687110e2e17e400186fb0da208645ce8d2d000a0aac0648d330cc9001619687170e2217e437d82190da22e7469682210ba629f49b390b9044e000c1938e990c1644c4102898b2792029427984f5000e51f41a691b1000a0a8c332835507ba01e493a816d122e3404117853d1f0a0e5c07f8b8515fa50cc7164005844e46c411093c9014a2e74193832d040a41f46b48bdd053a3f44682828b25f62dfc08080049a5b1cbc2688d2c9a6713cc9d64d2f89961372069c65d01a65222694c34319b74c440b64cbf801a0d647a693c1105d32a630c862121712df636a93c115e607d48ec4b478a761a8a23ec6d508fa18942da434d973a42e41a648db8df61bfc74c403f8c3e414a000c03f0001110e1fb8442913b029444e9017004e236a52bc395073e32fa503c3d50a5d09d65a39372831f2df452b8143028e34fa002c275202e1e343b78033005a00140c78a06872f0e5c5b34bdd9ba607345ee81c7028237aa5bece3d1ade05046fd4ab7874a0e8c66d428985122df455b8e508a7727cc29d94d69903174c41e81f11951120e24181d498df3e341c54c5b89ba155a5f8c1830265227644e9054977731bc5dd8c8118b634545f845d58baa04d40124b3985b22ce2673cce71dad2ad67038d7b028a3b624d2c9a50279280655a8a009a4f04f44d2819b15a251e44388fd720e223245424d2383f640b2223c19b027a2b444d284469a43498c1874d1d8672284268cc1f521d1345e12a893a859b0b346dd8dc505a23a8a684c68f293d341611590b9173a0d440124d039b9e349c7718ead1a2a3b3266bcd511aa6353c66b8d151a653406629891699e702c467942cd9b760b3c1668daa97072e0c48b4cf5805600a47474cf3807a4f72673cd171da24e8c7438e45005a026c0e58f1a99bb40347794cd19d6633445b5434d87de0d3266cd03d1b5e3702080c101020a42b2080ce530202356a668d1a50ca213e46ec8eb51a2a3baa3f2d0bf0fca06ea53ec0b314f92e1e5c38e0c999b40bc874902c99874a0c62a80af16a23f8255acab5028e4f92530c93b14c132e65b3839d0286051c6a24cb7828e35d427c8d729943405c01388db1129298676c8a611d81327e7518ec1046a3472629c255297a3d82612cdb5177a36da60ec4f9028638020b2c28902e20282000c027005200046af8d6302ca33621cbc4f9073a0e5c7844be98daa5142399c60b1cd2405c6128c230fb503fe07f8732973f34046d08e3d1c6634547234b9d843208ac2da4b259a062c925cccedf1afe05147064b8b9fa240fa5c3cd9919f2380c68a8df8934b1a0c4d248ff9d9e34a47728dd11a2a3aba47ec39507323c4242ac4f108911cde110882919860b8a396cb0d21aa23f447f872c8e3b1c740178da6811f332c4c58b851d02356c081816d0926023a38ecd5b1d02369c013871d0e922152047c98b0e6e194411b808f170b)) (q (ReplayFast.packedGroup 6 0x1c0c3e0413b8016198435f920d10fa1c2483e813b09ed0e361c6844786ca002c3a2438d8ca6198428585110c960e34993870b00161bac9a3805300a248340d18f710d890e3612786eb09ba42ac12786610a1614441c68c9509460b0c20ac2270345101618b907c871b093c00683590b46166c286850f0d7e13ac27682ed05d61c4c1c8862f077a40da084c109020e309a1b3d2c718d1003e3b687b9001d0c4e018802f17d50aee33c82c2849f1f445e58c01028a2f320b2c1c7038230fa087c607188d040602780490895028600080a10e0e00140ae84ed09e649c426e825e81430014000816902ba44948da800502ba0004050931104be187c24a40a1800a4c44002815d0002097c05083f107f61c4426c838d02ce05a400084f70bf64d5c2e190ef00060af449f810081430004002815d04be122458480a109ce13c40cd8ad10dca108c223812315010286000800502ba059c0b480070142043c1aa90788143097c2448cfd1612063c30582c1057a28041aa81cd00b2014407a81111fc2333404185fb0bee3e6430c8205071e105455b8ca0800b001405084f502ca2e0ca264165800a000438380a109da05942e886d109ba097c298944d1fda3d84873939523be3f4437d82ba82cb4beca2640a18006000438385f90da2019c04c8b7d0df61c0c8e88bf521da3e4c936831309da4d1c2d085b3009200941a7918c81331b4400184ed0df631ca002c60b0002000c1b3824f0daa0a649f19207062a508c1888f61204619f42d480691a320cc424083df169649bc0288099234227cc5ff82bf0cf200142c9852301ca0ad405d86810d4611dc278848d1e4215940b286e301422d9c23a8ddf1c9e33fc72684051c9511d629d813d0dea21cc43b87e10e4214f423a84fe8a77073471744758a7617c423a453d91ca30bc46544758e52401c3ce874f05d211d490d8d9d19c614f229dc8c52075093e8da8367049e14ec24a85fb0bfa1c7648b92be88072e5c586424f849e14ec38e83f108064e54a034403849e14ec38e83fb07e217441b3800100060d0c0b6947d122e3d8403285fb0b86106c9c0874703ca46648d5924f0cae198c5eb9358849f093c273838c849f14ec38e83f707f60fc42e883df06ce182c00080030516001c38884d909ee100c2fd8d6b26ae1da49ca8cbb012a3a0c127848119fa2d1c028856502ca0ad4371818f140227d465c8cd7039a009c81d4769a1720d0c3a3816d057e106c49647478452299238ec53b06ce4bec27084db02da173c26683430bfa4e54a1646e382862bac27c8c1d1c1633dc6fb8d151b2d159655e8a1709f22e7a29dc001000614ec2e886ed0e2114ee000836704be000c97d852102da3e848984531802a012c0724495816200f47f044898c3a121605983f71fc11206017802d16563a840a18ce0880342c461d436780020d9c14c8d211a3201448e591a117fd0d9e000800302c20d9c9af84cf13c2500c48f8857175a4c9c26d86cf07e231cc1c684f70a764d5a1f7cbd51926051c61643678002000c1b343db894a3c821c6c4f11a4d0dbe1f989f286cf402c388434d8a62242a002c003010e12041a64001800a0004193c0af261a4b94330850b0a220b0c1139283034500161938001000a1bac12e4327800a00042d6825d09560c9c183835ba2623eb2183c74100ee0c1c26f4327800a00042558c5b060f13b4388425d89564c442ab4005800a1c5c3758001000a1c5c954800b090e32fc0b64005800a1c1c12e8005000216b418381e104421b5c058832f050a0cf47d6430784ba00042d1850b0b36143418389130c5d0c1e00091310b5a1984183832727820c5a183c00104ba44c415882af000a0cbc1b2859b040a1e2c3058011001a00ac1ac85ab0a1a1444287855702c22bcc81783df087231bc49193c5257a1224279800705162d3c67387c104dd097600280010b5a1984383913104ba466c1618307064e0c5c1c6880f06b50c1e12e80050e0e40d212ec0010ca6001438391310b46197c2d686610b36000c12e862f17de0d9c18b830706d7013c0268b5086cf16b42d182570cc241f47f684ed13c2513212ec0050e0e4144000878b000a1c1c89885ad0cc213d4276825d257a12241b38327197e0c5a1b3c08f0c160044006802b0cc21434197820520fa27840b68d010ed2335463b822f07b500160008005001a0d642d5859b0e2218b4375840114490d6e9f591ca800b000400683590b4616ac285859b0a1a1c4400586eb000a0d6c7998401249e0154041435b997e3fec32985ab0cbe166c286850f26e610e463784f7092e047485a400580021c4437583290126168c2d680051e662fbc1b382f58b4616b40b5836a800b000438886eb0652002c049860b0b4616b43c582f5000a01141ad836784ae1544656435b8cc2143428881b703763dac02b835b1976472c16142f580021c4400583290b4616b4330850d0a2205ac1a182590dc606dc161805300ae1cc2047c08f184e03ec5f3408f81f204145f640058022003401585a30b5a14342888485257a12247b0825b038a15440dd8c7f18da30ac5dc8c59020a32d2000c005011e000427384f109e61d1c3884001800200140ac814f05ea02bc8be931f21d201ac7d685db0dfe1f9a17ac71500024a0c00282f5016a3a0c14242f580024adc0008159029e001417a8707065e) (ReplayFast.packedGroup 6 0x313c5ef846b01c1038e1028c8b183207246278c652622054c5ef40618062023c006835904e500c60308031001e198422a8c948063003c03080310cc2030e285851123260afa018c061001e198464a850b0a223224371800f00c2147c06e8109192a023c2d6859b045a077c01880750186309c0e68c228187183c0ef800b0a1a144428793110a6213840bd807700f20304012817501c61d7c7b58f770e92121a03ac1c3038231a2018c2050a3e10140078109192a023c352800d005601d46138c2305d209ac3cd822f200e484c0188c2080eb1014006802b255e05ec3a0810b00ca01d47bb8475201101860078c950dd601849328129235247aa030c00f192a0184314928725261592030c00f01ba0b9415c82c70a3e1014084808f0d4a00340158f61027614f401690070f360bd4202800d005600b43958735200e1d6437585ad0c1e01848c7832f1f5a0bc419887030256049c04986d9078a030c7ce413b801e037415c82c70a3e1014084808f0d4a00340158889200e1e6c09d82f585d2309a09dc889080a04ea172c00f01ba325415c891b0dd60bd20bdcbf709f22fe209dc00d005605ea06ec00f0cc20b040078c950a161444225800f2189004660f93ff26fa2752007c011001e023c35f82b3001a142c62780dd19a90046008800f056616b42cd83f70e8a0ac4005822d09be04ec17240118022003c159808f001a0d6428586bf27fe257a139c82f254e164a008c6bf001e0acc047800d0a161b8c976801101bb14544af4011989a13e4625400f8a6a30e429a824f00220374255804504e61254218800f00821afc006802b0a1614342888b9b232649cc3ea87270e7e1b92007c6bf001d1b960068ccf17be482c5fd44af811e1b92007c041016612ac36b82af27824724022820507be09cc218849519aa0034015874d0e4e003c62740dd8a6a1afc00884af01ba30e2257c08f0c5a12ba06ec5350d7e0104047800d199e2f7c60c839f08d61d3444380dc8e6f0cfc27b46e5801a142c9694535888e004209dc7092461004600892a7002200341ac882f011e164a008c0110d7e133c0558661264e002c9a3853b00a601447b84011827600440d4c50b0a22464c5cd4011801a1b8c37584dd0d7e04ec0f08405049e00ac2d6850d0a2202c40d48221025a14f47d682850032017c01682ed109a08bc9358765002214d2371c08f12b9164e006850b12d625fa2b2c6530c9602c483087368a7b2ebc5e084f9178514ee00683590b3614440ee913a82774cd435f800d06b2166c28885231736077489d800b0275148e375813b8276137228fc0411866029461144af999e33546098bde892b295c006448798be2f4463143679852041c64e42c786ce4b1c0e38c42821304241638c3688eb00cc0168bbe880b00341ce839f1989093e28f91ec827713b4389408f811e479c09d408f88ea093c047813b088e4bbc20244758276093c08b808f076e0db613f84b6811f04ec127808f04fe4bbc202813b011e09fc1278117096211d400683590cc2166c28886c1057e4d94029913b001601e4270408f82761b0412784750d4a1984285851125de0db415f919309120914286850f075a00341ac87b70056166c2889311194e004495e808f22761ca4102849486db166c2d184750276093c257862f05721b0400683590f6e1a94015850b06da0754276870509ba31dc66a8c8b229a30e46638dbd014a041446c91a686db197c389800b0dd6121c1b68cec895f045c05882210e61125680b879d22e60ba43d7448998d6301c0a18c22849f04ec330824f04fe1b04160424f827619842858511049e019c36082c113f60b0a127c13b0cc2142c288824f0d820b0c1138ca70345120697d904c88eb1af409d444b844e19e212cc6610a161444225413b84b24adc09d4455825210560ef82be84b3096409d83498a624a2a12cc259192a04ec20a93111872072415c817683930044006850d0a1e333c60c8c4f19162fec1cf81c923ae03043a7834917a211dc9918cc0882b096464a86610a16144420a844b80161bac6444435801a00ac8548e31039a1eba20ac259192a04ec2d686610a16144420a8315057e464c33c82f5a622138426e807700f213b42758bef05ea4b046298712882b0c6412c8c950276168c2d6931109ba42ac27684eb17de024c3898629082a1c7417a8256882b16b4330850b0a1a0c5c64d889f06622acc438871f082a2b4c510845515e91056878877e84b3096420a813a84b3168c2d686610a1a144421a800b0dd61c143858f61062a024c175927305c609649f78551185630340a18c90886b04ec15985ad0b360ac421a83f70e8a137c116862d24620b9221ac13b0d7e16b433082b1062a045400683590b46166c286850f262214c426e90ab09da13ac38983910e3a18bc1de827c882b0ac4202c177187104ee09d86610a1614449728c9509460b0c20a82c0871b16b43308159080904ee006850d071a333c2ab84ab02762bcc02283df26e22f7c5fd86f9198104ee1c68557197e12ac0068ccf073e1a941ac85ab207e10d405d813b08ee30e45fd92a5095d04ee1c68557197e00341ac80670b563a6c81f92f7016231dc02a843525f6002c10284ab01fe0044667839f0056194c2d186610cb21434288864b210a3d0495e813b0d8a33549b3874d1d2e09bc1178713278a))) (q (q (ReplayFast.packedGroup 6 0x197c023849b08d6149c1ae8bdf1fea2e22023c00d0022003c286850b0086100c9538c39199e1a4c66083450066041c02083a1005600c43168c77039e011c3e187b506c6038423b84ad0a9e0df2070c0430022003c286850b08064a9c667869316be24d4250825d130d0376008800f0a1a142c20192a71872333c3498cc10066041c020800d074200ac06e80c30aaa18b4235852718ee2f7c1dc81cf189e01d615981268087010c0088cd480870044007800d06b2010c3c5882e8087003c3c5800f00224a9c59884050a1a142c2878c39199e331c02081070086038499183af200611dc9cf924f18ca01d43964043808606b2070c011001e2c3486a8c39199e041c02086530cbe03845ab849704ba1fca070c00f161a43540088b6d0a162da4335893509563fec8478b62815302a4007836b007600e401b80110a1a33546328cc1126a0d3206ec00f0a1a142c2aa8b3d080e2d02061c00f0a16143459940bb802247242ab4093801e14342858579002200346678cd517be11ac018401181261d8400840938126002c1548010812700440098863001e00441b5804b0092013402785a30b5a19842cd80c30c5e024c898830f01570184a3e409380960134027903680c3133c6584043801e4b5a008c0430022142c288806123264c1a030c0610086004400786610c960acc0494061802206a4021c6eb0022010c00785ad0dae0d6a021c2210023010c95b806100161d14021806101561bac005800f002247c408b80550e610046005859b0b4618bc00785ad0a1614349548011277e1f5c63d8c3d25da25c2008c59b0b4618bc007850b0a1a00443eb8c7b19464bb4628820913a502ae03082590086003c08a90b680c3010c030848b0156003c2d1859b0c5e1c5a055c061001e142c286928318aa15fa030c043001e168c2cd8061051647c426e84e50ed61c32030c0ab0086003c2d1859b00c202ec38b81090c5e1a4c24a87450b36168c317860b001a00ac1ac85ab0b5a1434102822d10c64a2c1fb806508ea320407080dd18462ebc04e873281c314340de94170ec90376020800d00564aec3958c6b18d2301c5da87630cf502ee03080ab008616b42cd82b3045a00443a28043001e168c2d686610b3618bc3868703061e4a2c05d89af19464bb449540118b5a166c116800d06b2142c00840bb801e11a423386c280c3003c3c584050156010c330850b0a2244c405d8109191202ac007871122621e2c28f850b0a96010c2d185ad0b360814116928b060e06340ef92ab00c22c5c12b8313091210d416685371fda050c79140bb8cc216b4187851f080a003c286850b0af2182c006802b0a06166c159924f045a0ebc5d08431185231ac64b836725c6311464c8345161a25745878b0721aa2a2c0e3851720b642ec37090548157166c2d180e1015618bc00785ad226202ec9938fac8177003c89880432516003c431830700ca05b2055c0432516003c2d691310e223eb400785a30b5a0d241838bef04ae4192021c04301ba166c00585a3017602ac3a2862e8177003c285850d0af202ec5cd40dd8dd6010a061c00f09ba13b438640bb8cc2030a021c0dd0cc20b0402180dd0176168c2cd811d01c21dac5cd853b03ba4972070c00f0e2d037602180bb01ba168c2cd90c501c6038431740e3801e3fba06ec00f0b46166c08e87170ed612fa05dc00f222a010a055c00b01b9010e02186610582010c33080bb001602ac29d82c4817702ac00785a30b361c5c223862e8157010c330919f0581010e05586eb264e111c00780010086168c2cd862f135e038c9768c3c815702ac26786eb09c202ec071d2e5071902ee007800100861e2c202824f0a3e04a4006800f000200ac2d686610a1a143c89887111f5a0c5c2728077044e41f49918fc717de10c405d80e3211104a69708bcc81c705940df8c4081bb198428585110cf20b12018c00f0a16143459a8030818714ec160409383c246aa047d2f1057d0186007850b0a1a25844b3895f08da2592018c00f0a1614345b8400f801e01840188661256e0b02030d2e5001d00c6193800f801e00c433080610185003e030800f001a0d6433084af011e20bc1db80b300620b0415f811726c9023e2578061001e16b433080dd00620b049778315076e045c25b808f0a16038c38284d912be255c4ad894b126e29d404940e388421264047850b0a1a1374272809301c640444b040dd80c2003c04786a50b4619842cd803105821af4317888112c60374094824503a231ea094c00d06b21edc28f802b22e63afc06e4127801a00ac61c8ebf1915042e2f5921680c30184286850f001e09fc1d6808f001a00ac61c8cc1008200cc1ca86c10d7a322c66a81d1020a4022030c00f04fe018408b80e5003204b4030800f022e168c2cd84b70ed6148a030c6eb001e018413f842106321264047850b0216024c0ea8709134226a44da84fb10c241ca085c50b01c6143480889a7133e263c4d884fb0d1a19bc86e40e390e221dc38f872109f65162070c2270e890186018866100c23f0c16140dd990e31a43088c8e80c3166c2d180610c5e003c13f808f01ba07544b140dd80c21bac2cd85a30c5e1c4a030c6bd001d00c6360800f81ba0d24047800f192a00c4030812903b2077c071805300ae1cc40078c9500c204a40ef8031011e1a940068ccf1916) (ReplayFast.packedGroup 6 0x4a0c62a815502ae046404c809303e24edc93d860d21ce06da08cd3e91f2a044c3de40f3a7d23e548f480b50226181c15e82c1034219749aa81da81330464655409387120a6c237406ba2fa1b443b0928318aa02bc03e8cab23ea01ac0898982803300640ac814f02ae0554049809901e6087c36885f909ea27bc1c58283056d0e2e2fc86d119864d9a10fc5d3043e439c9418c5513d24494886893b03662eec05791e7056e01f46558d030bf617dc00e811307160b0432b8663092e0f6a10fd3e91f2a044c15e82c10cba0a7430f8711043e302c5f084da871306cc53041339ae205146fe40f38ec2006204cd17d0031024e00c8c5525061d8404982ed1955024e00c8093256e0b048f3941e81270064941809902b2053c0ab80930ba6439c0998709224a27a449d876118aa32ac0ac815702aa2eec0288619056d026693393e91f2a044c1608629283d024e941809324ce4fa47ca81131ef20b042b8941e812744943858ba10e12024c49d84e11de5024e94185fd205a42bc2b5878713e610344f7401981263d3400c852104bd0066049808300a2014c02a808100d2006400d801d1e9a4f5c24692fb01421c2c26f84eb09ce13b41c480f30f0e209438e409381421c2c27085d325f602840498401013209ac2fe827b293a477c10b8506813302840498709091a4bec1a18cdb04bd024e05085d3091a4bec97b870b02c6057457991c9013227a414190e70126126453084ab12761252255c4e70d82022a24cc163091a4bdc54e8551092a139c04592ef19b912564f08cdc891b326c7c444898d1a3f1422b8fa48187030c4c98687136d05de4b4895b02ee255a243c3771e711216001939a811f4fac8bf808e89033474522447d8be6003223ac4c9151111be0cc82be88db49c416044698d36117412744678ac62a0222ac5bd0b962762225c2651409002e0058544888f002c24240998016026221fc00b14f910d60058ca881a7002c0694005801600121aac00b06a90fae00583ea807f002c01f4431801611f2050c00b0141101e0058be8807b002c01e4405801633ca201c00b17390ff600592748773002c31843b580161d520fcc00b03f10c8e005832283b7002c0ed43ad80162a9a1d0c00b0d6d0e7e0058b52872b002c5a5438d80161f6a1c0c00b17250df60058a3286d7002c9344367801650321b1c00b0e8d090e005824286bb002c9ee435b8016414a1acc00b28590d3600592108693002c2744229801608a21a2c00b27f90c9e0058e988627002ca44430f8016318210bc00b042d0c1e0058a6c80ff002c03f42f5801611ba172c00b14b50b4e00583fc859b002c5b7421f8016087a163c00b182106060058180810f002c04342b780163f8215ac00b0c8d0ace00582d2854f002ca2b4073801601ca152c00b241d09ce005872e84d7002c9ca425d80160ada12cc00b26ad093e0058bf4848b002c85c422780164742112c00b0569084600582a483b3002c15341c98016478a067c00b019d0706005917a837f002c8ff41bd801647ba0d7c00b23b1032600580c8835b002c24641a980163e020c2c00b0b6905ee005866482ef23d44ac417590a21aa20b2c1230d15054e2fe83b4829720fc50a413ba25a0684996412b92ca252c4228936825349b42ea412793324e6208ec5e3292504260e790a881fb19c44ab40e3863e2a42070c00b053249a45ff40dd8f26273206dc63f139d03660ec8dd481871a0c51840bfa7c63e2205ec96512ae24dc120894a817708949eb40a9948228347a78ab88127193c3f2407586360e02023c141017d01160fa886e8087070459c40418c0606ba018c211030900ae63e82c0802316f4418400f81fa1fc2006c5c90ef1002e00591e70061002e0088031001a0d64005882f001e122c0088cd5001a0d6441783df199e00c42d5859b0a1a143c5ef809308d6040c1708c6f198218b406e814b01b5003e0068359002220bc007878a801700c40208ce900223354667800d17be11ac06181030126003c1cf8031005645f4057948725f6002c7fd8c19178a00b4021862d23ea31dc06d92b11916073c5c08b651692171c2564043806202bc2d1850b0b36144431791f5232628949834041801e143428585790cb200c42d18cc2806300c4025804f001e12fc0544031802230e40208043001e00341ac828b258a445c23b8031017601741db882f001e14342858011222e011c66a8403198e003403a80450e960d74211848112f102ee0068011008e33541d0802b0a1a144407a8117023a04445ef8c8b17f602f40e8871905a2036203ac045001e003428580e112e5011600792c5002202ec61c40318022010c0079117008e335461c8041001a0d64286850f006201141ef882f088210fc17080f5023a0e2c6458cc103a22ef2022c04300ea003c0089117008e33549628c39008a02ee05d92ef01c501d60088043001e445c0238cd50a1a142c00683a1258a0d645bd8b75229a154c0078903002230e4020898700ea02ea023c00f25b10116285850d2571010e0068011008e0f7c007850d0a16010c20192a71872333c02081070d26330406e849b08d6149c5ef928b01c6003c98880451321038e008800f000205da06ec011001a00c45de862d039e31da023c043008e0372070c35d1355011e008800f0a1a142c0218403254e333c349800d0ca6)) (q (ReplayFast.packedGroup 6 0xa64159410182022b5a103c5e5245e18548e18aaf0bb62734561826507963014508411d8bca2b8c84b855910ea20b49178aaf07be16e428285e50d921a0c84b866b0ab2157c5d2887510e22dcc25084a9094e2064411882d1fae123428d86130f7e1d9c210842f06be047410383c7115a3d8447888fb070e2402103c8330986081c22c88931159033e09a80cf17c9042e214810a8a0f45d436c45038e0e2a42264c6690942431a054c66b0d061144054902913ee05d427444c785aa522a164c66d0d1e1b242c582c90ae512fe10c81ae892b3c8424a8baa8707378c0a28d54809f0e0c220804e870718041c1403b807652b2256d07109572d0c25b43e58f9616f41f2449788a21a0c29385d90cda27dc4d184e9118a231c0ba44698b521c047c94465867e43b217cc29305f106f601b81bc86f319a41bc445f820e12b2002c0050955065e002819688bb001424b40f5800a03d2220c0052049101e00284688253001409443d7800a2e2a1d1c0050f750d4e00285888117001404542fb800a110213ec00504f909de002827685530014846402b800a00aa146c00514d50936002906082b700145d1413f800a3d72087c00528c90406002948c81c3001469540cf800a3cfa055c00526b101ce0028caa80c3001492a405d800a492a027c00523750136002914a8097001422e4049800a117a022c0051e4d00ee00283d6807300147ea4037800a3f42012c005004900d6002805c802f00143848703002e43b438382992506053c0ab8f7d224a0c5c000901920a224c405782850f81005e00285d10e061bec127925509e61c1c14c80030bf21b4401a80371efa0c5c00b834f08ca033c8324037880e089c9d64035800a174438186fb049e495427990ed0e0e1c2414c85f90da2510c93683111f260a845db807317ca005c1a9932b1e7d005e26e8044802b4a7426383c31561004e2df83a2800b04041548017002a00140258049006a00dc026804f0ec21c4c605832d00c205b4126933f065a004c070803b007200d408784f729624bda00bc015000a012c024804d009e1d843898c0b068602aa00ac04b009205f437d84ed0026012c0248015002e00d401b804d009e51346588465049d004e0098101809212fa009c4f30ec200144418015002600d401b84f109ce04fc0b6833102b60404492890f071623020adc88311f222e41c588f282030cc400a8013110604fc29880e1000a040417d8123051a2c240ad898a85f7230c45e88a1146e22ea080c101118622f429988ba820300540098883027e14c4070800502022444454828d0f9a319a080c10115b6247468488aa820300540098883027e14c4070850b08520e2c14987cd05f62412070c00501c20124027885481c31324002804b0092013c22480e102fa012c0248035006e0134027816d09d632c2070c4c90a06001408085070d9e005400b92f306521364298846501c21c52283c0050092013c4d94503800a0124027844909ea001438944c98992001486544c98a060cc40028049009e000c224810109ea13ac2ed850718161bb418c850b11de132445a45078026218a281c33f0676326c002842111de238c453889119f61a3c2df8502800b1d84002407d810e0b02002c0490096013403e804f000a32c425fc013193601ea002c03b110600dc002878700fa12fc090813909ce13ac28388710a1d141e28388830e3e46248788511117e1d6c44645118e3e3cec18f921f22ae1b72287c6f1202217c447b44bf8a1e23ba03ec049002601f47e980370a1e012c0248013009a013c9d384bf27c64b02287c7091106012c024803702fa0012283c50711d114362fc81848a17220c45088af071622a2283c883006e1c2c3b080048a0717947b744e994de13ea264c89128e2238a25fc1f104f617f4840428d921a10a4487424d8bba1b3c024804d049a0d0c1468fcc849b07c4116824d0079127e2f8849e896f179ca6a44af94760c7c49b42cb803e0b2a255c00326b205ea0cbc01b26b216240cb4499863e48b490f44978bbe06140fb8a2c892b149c5e7448d839a074430a446fa52a17ec948442b8a7210648f943ed88ee0a7a1b6c36d097d02b603283ed015a09ac48c440d820e53020a5c14b16090d4600e83511d351016113940287d34bec0de8f6080ff01fc2e6937487b72b545618533158d0e8e0f482651a910e2e0918cb30db218ec3218fdf26fe16542c6904287130cd434786d91fbe4dfc2ca858d0f560c0217bc12325390a0e0008efc81eb000ca469141066203d210fc68f2285076e13f915281772f6493986c4807b101401e80ba834313cc14f419f833e213a099c4f1026606842738af883432d3417b895d0dee21c47eb88c9159104ce2798b10823349f47d089d480db126c03640f5824214ca079c14d27c502a622889a28133000400c4093a6ee1ecc1f4406d9fbe1c843f7929d09fa13ec036900480d745f40ac814f01320a7c278806b003227240aa81570126282408c409980d600640ac814f0ec24a0c62a815502ae45f404981a1141203cc04c8cab2986081489280f50226046c15e82c10cba4d548e7893b19ca340c0998ab50746073449f889d0c02184421580a9158103ce3b080f28343272408cc1190ec24a0c62a912525ca02bc655811320962fc44a28d17028a386a049c06b003205640a791250ec2) (q (ReplayFast.packedGroup 6 0x8cc6fe42579aee35b411a8cde84a71384045423b8476254a076c3f901d90926368850c805f00bc675406180c2093a032c31928c20192049c33505261a3c04942438d1a115c4fb885f0dbe160c2c390bc842f126c3468f5f09121fa42c6939283c739946d184791cc1071e548877d165106fe3128242837b11841ab41378d9a04da0cbc023032d06be06d8af083530cd4633417f82ca2c7a0bcc62507590196032831c823f196c22e41058b220d82081c0b304e903ee32e835481f3078c126828e81ef040c0a28ba881db02cc53340eb8d96162a060c10502f102ee201893e815b085c1ca40a799b20b4204ad0e907710196032831f063627e2032c9c706422aa2021c16702d63d8404a82210f2e055c00086a5008613c4279827f122e08bc0328e1f195e37446658e8d1d9e06f478382b10556071c0608ee480cb245c1178095000209fc34d8f6102d643b46058003044208643cb820500ca029c97d80ad017603ac1518353035206b412981af05a61afc1de40eb84fe076c08f824d0e2502ee13f869b0d4a000c15882ab0ff2076c45b817b068e1c4c062804b0c1646940bf826d0f1a1e643b782e910823a22056cf61012a088413c82b10175010e0b58f6121da055c02186d10da632bc65d893a80873d8404a829f00021a940ab82210432081497d85df059a245c11781bd008636646d38db9028205cc0b88d3b144e03b2021cf61012a086497d85df059a245c11780a7053e00040ab82210f2e010c1588353279211cc05681c71bde38b40a08d66815b0e4c0178f61040a4bec05680f90fb102b61c9802f040a356c07b80ad1cfa029413786bf1ed902b61ef83f5015a0edc7378e770df23a02021cf61012a086497d85df059a245c14f80010d4a055c11087970ff2010c701873b1d79010e7b0809504421e5c3fc822f0432081402180fb01d6289c0b98de6808700bc1178f61040a4bec7298e8901f205cc014804321523a7c1c98253037e06bc1698f8f0c7a3ba20decf61012a08840b582051cce37446658ecf01f205cc1588a271dc906a6001939904ae012c2d2817a8177306c05d8c78830702ac002839f009503be1a5835081772ff40758c8c812b03bc7b0816b2306055c0b38de71cce39746d382f3055a02541298e3905b228ea04acf6125f6177c8c182ad049202540ab825f0802302c0018065014e06a40de80c9030613cc05d871083071bec27b40ef80063d840b5918325f6177c032816f2162097c07782ad012a060c30283e9079a092401286fb0191092687382492731060e7b0816b230603bc156816f04be42c460592fb0e2202ec27b808b058e3d1a05dc0031ec24bec2ef80a70d36021c12e9153145e15ac5c18c53030602ea156cfed127503be70f81431de503b61588dc08183030407d847701da1d4c3fb8003055a06b416780ef1e010b467578cd91ba20b4477242ad81824c243528000851b027c0ca400d9286252449385eb001901fe1fa83b1016611bc03f929484ef139c14f41658706050c0a38d428233058c21e407584ee01d418d89d913760bc40018ba106320f7c260828d09b6046203ac277055a059418685e90bca01d42f38a2314fe036a186c277055a059450e85f30bea1c3c27a8ace855b0f0c091836108aa27642cb89ba851b07b42f483c302461b345c887a7106e26fa13bcd7d12c5098613b81f10bbe08b403c819d006908f6415847f290108ee11d896712aa10944ab83c10b7a150496d886684772554212823b047a257c4ae83c10bce0f84406906312ad08f69128956847725943828955084a25a411d83c107c908ee43a8fe7126d0876156894a840f00841c8415f8d6a097207ac29901e904a62318024821f0a8409440d781ae0092080c6cb0f91023e903829927c6023a008c01115c2040419493cd0902000c19485cf0dda043c26d810115b21b647ef815f00060ca42e786ed02621c2c9e690ed1f2649b45f280cf0ace081a0afc10f02422b6400183290b9e1bb494084db0d9e0c3412c8ac2821f2b6408080030652173c376870b279a0a6489283150662057c08784db040f000c508877b10ea208c0f38ae3148a2b7c7a781a7272e152c4a08add04c20dbca3d415f95b61c2c53187a5094a255c4d1811d82de0282080c1010e0e2b9a080cae100230044195860b15b2119438a90ed27c61274198812117a606340808ae70b72239c1f3855d089a18d4409824f0a361a6c34c854d16b5040608e8b7680232b640088adb0e0a2b8c27a84f315860f8c56b40858ffe21d47e484c480232b6434f810115ce0ca456d829900220484499808506624e8424040858d9e239c22689f10d362b5a008c5e506520a64001828d06220c5419881e70b5216cc0fd87ad01ba21d40088785105a2abc06e85e5139a284456b85bf047a08ec43d8b790c2e02140d2854b158610849e89191083d04060808adc823b0ca4001893316b21a6c127804d089a0cc4473410182022b64289860b139a2b9c08e882d0e0a2b8c4a6887b287a1a9a08ec7ff171d04060808875040d040656d8ad9023a04044e6854d15be1a642a585e50b72144c28286cf105a0e1c55785db02be28440f48bc9158608747c8835e82bf07ec0af833b0c06429c01b8184870f1f2c2dc8508840f3f9c52241018b72081c41c8f2b20021eb4a458681066204021afc6cf0652) (ReplayFast.packedGroup 6 0x27645489385149d05ce08e80b90152005413b80e1211621d43e589d9201e2aea08ec0b90152005413b80e1181613645708c17157502fe09c93e3011e19d4194829928c2408a05cc0a9002a13ac56740a9811e19d405c94610152038413b84eb06522a0c4a78a84817311dc07084eb023a09dc21480a901c21a3480088770e4221d441687d30f96179436484eb047602e41e08f51201e30c41738bb30ff648bc1f0817302e200cc1ba810904622e4456e40b9950208e419480be815302a423b80e109d602e408ec2ef155902e600a80a909d6282407082770d1a400443a87cb1aca2abc2de8f52815302e405484d909d6302c4e540b98152023c33a9461063203842759387148502a626c80a904ee0384605894f139902a613b808f0cea518418c80e1270e253c522408f802a40cc07040158e160054178827701c21bbc0544015802a252c07080150e162a4c2758a830be209dc542811d243500562e781ef0272038437780031c6a0ca414c93e30e161364903801500ba139c690867d049e1a8c2d492a1011e02e40f28f3281c303840d08b1101c30384276896881c30a8427384ed15ee000ca308319079e13642ed8ae701c21c2c00040e1893638d454b8c0b13be07ac2758ad5165210a42df84fb101a202c404882d0fd63cec25b852b0e1e2c8c3018a550f420382150c4ed158213ac5738fff1652139c2de82a115aa108c57b90c309362c6c19989df225a152c447433389361f1a195c84b15ed0c968de843e863b13e40f1430d86d60b02185c11106990b760548f2085b71104874426d88ea2c1207dc0fb04d908fe199829303da1c8c3ca823f1f660b6c16e809d039a2082179c4f1150d0bbe5648ac318622b1216fc79f12610b6627a895485a7212440f42d180ea2a42156d439103606c49e342a18bce179456a4291865a06aa141c691090d09d683882ac84a7119438a423982722a02053c7c1014e27fa119c6051f69062e157910f0315087e37d822483f7010c68341dda63e45f400d91110489075e2fe862f26ce0e5c13a41938d32151a004c02d00521ca439587730e6a00240c9419f80060a8c0bd407d8d661b0403e40eb8cda1a0c07584510ae60a444fb82df05821f74a054197a53a30d43fe418d8ab219ac813830b0b0a214c148818d0fbe502c162414da13a27b2080c9bd0c72040209ecef11cca050c70e413187ee2c2208ac3370715040e18d875c81f708cc6f8823919dd033e07d846c815b181c122405b94463fac50d87ad22d21bd47fb8a1d143e1a3450786f3142500e630c862103090056067810300b600e4050842105323c8424a84fb1012201c7eb8f2b022a048409c80ad002a256a08ac311066204f44d286f4815b04c406781dd0206016c04586270daa02b41f54103853202dc24591f50581033e37d86d500060a640bd801718120cfc8768f93224a49b41878bd30b42189c89d40b98346121202dc4f30532348402d82a1224a00e438884e700061684376862709b602b60ff81f5019d016e14c84e7000607ec0fa85a10072182c02d82bf0172056438886ed0022189c79084db07be170c050813d12b6125c4b2405b8072511c001803900b616841778299064a0b7c19880490d42028409e895f12c246744b2405b80720a6400186270c46016c08a82c5015a348402b81f503fe44ec297871107e61bb2056c0030c4600e438886ed0872138a02dc299057e188c30e86d5015900e60ee800300720bb4384805b0c4e454a02dc1dd00720bb45ff81130e16016c21c825280b700e41768bff05320afc0ee8c9b00ae016c2b881a324da058c903405b8226015c36a86230a5e022c1f583f303fe44ea01cc29905060bac15f819d0c3a040c14182eb03ba000c2bb91530532075c83681e100b6170c01c81fb0e120afc0ce819f0e1605345698ac515aa2b1c3ab8aca829b05345748af715ea265c7ee414d859e05345118b2f1f562c120a6c89910e21c7c0cb814d143243c45104197949a43c4529414d867214045908b13132e19bc10f405b85060bac5ff81dd000615dc8a9870900b6014c385844509d60b4a01cc57703ba0bac384800322a62ffc02d8053032e1c2c14c86d51f260c541c6814d018e00dc01c82d08507000c141869b03350b4e26f848b01150b4626f808a85070a640598035076210ec29282c900ba348464d81ff05063172167c9bb137e277c4e5850113ad0b2638484f685070a6436a836a83cb079420a41d783ae074c15f41dd876e0a6436a818105820b140ee87a283c3078441a40b98172490a138c0af06b9087610e8968832b027413887390329066e14c80491a4102a64d2813d0e7a02a40cd90d70506226a054c73d027a04ac054843305a20aac2738518850702a409541d188a227dc42887dd0cda149c1208573204e03ac23881d1052e4812054c73d027a26943058283033611441648389024622944518a51093e131429387fd0152216c52642c988a22a4c51d866d0592149c4fb85330d12141a141c00305060c6416742838e7a04f427385190516129414184d908ce305c168c4eb15a10b3ea308018855b16ec1e285e71c5610a425b8f490816102427d84ff039e02741cd845e855719c4872868d21160aac4388a290e3e051c8ac42ab8fba1f84795886521b50a3e1f685288503000c36286991ba909d62cc828084db))))) (q (q (q (ReplayFast.packedGroup 6 0x252c0f581011ec901b600989591eca259403290711fbe21dc824896909e6004c4ac40639da61bac761401392ba018c4b4807d12ca1c2c4b1948b10e23f5c43b868d002a256c0098957042e26f46b2806d10860dcc4aa842114720efc687407d80c625a4346801512b62574250895701d60744194894a80c700544ad87070e0a25944ae84770942047416c404f80764eea009c01512b6004c027860b0416018c03e894b06521ec4188407d809e018c82b895300fa0bc4385812a80fb1c2400b80bc80c73f7c36c870712d1013e009807d12c6018c11d895320ae3f7c36c804e80fb00ec49481eb03d2252c7c188111261018e4b18457002611dc49b869500c63f7c39087ef0d2a257401d8957253a126c25c812109fa039c0b78f6102d9018e2ed80030d9625743d488590db225a40ea807d06321c144ab8965092a06347aa90270482114c4af89550a96252c4b0867300c501f617c894b06521c1424a8ef08027255c4ae806500261b647ef905712a61fbc3468f5f20e2210c1b98955077e01f44b18439015305aca6b407d92ba004c34680650db23f7c421858d1f7621d43c283bf0b2a41c44aa87ef1ebe0dcc25c9151093600ec4948a3500da43f421080e91a1e049416f4065802a256a009c01512b625a401d892908ae13d41a08955126224dc81587ff104620044b085ff0d3a1c1c0098962809f13d44b4403b8076058c87680b9009e019401d807d150e04845098af70bae291a03ec0b9009e005401d812100fa02a450a8b050bae2922054c07d002a2a2204bc015149101f601d812108ae013c05c893b11ce295401d812108ae239c94e8fdf10ee013c05c805b10063e9c01d8121017220dc54b404f83e200ec05c80650bba005419684f702c652b49c583d31cf2043c01d8015208a07c405c80970cea01942ee86cf09ee058c303938b1a620d1201dc0b9012e019400a807d18aa4a0c196804f015202fc7ca811305820a7414d803b09ed02fe2ee809700fa3154941832d009e02a40f8870b18161b3c46a822d060e479c95b82291eae0b0405f941e809f025c03e928318aa02a403e91e700fa0cb406182c1053a195c05c80970276177438591e921ce01949418c55002a1b3ca0f857d009e13da061d2b700f902a6176807280fb02a406193e3065a01f405c80650bba005436784f701c205b465d841d0836105c166893b03e605fc04b870b065a302c33a86cf25f608a49c0815f2456193411285492509038605c8065002a13dc9f1832d18161b3c938816702fe24ec303803d2985030e03293e31816005426d80b90d9e0d0c15284f681534f8c605801509b602e49c0895b12d2252c49b895f14ea255a03ec0970d8201f436782f5052101f607080970d9e1b0435e8c0b065a01f49f18663053a0a6c17a803701ee50c415e83b3045201dc1fd818f015618443a88419015102e6382809781c2030c00080b90186019400a8f21012e05bc64d84a502621b340998ae915b22c0457d8687089e063457f870721be2c1433f8a148267048ca228ad7212a0bda098c4a5002a2a345428a93150e2a24075814d0a062a5a04bcc0b000601942ee86cf0262119437d86ff09ea0c9c03b83f100f208a429f8097289a49c41fe82bc8263030c08fc0a10e29030e6059381002a256c0328965023e1c1c061860b092a0cb44ae83df026203ac4b4413192fa221444389891302115c5bc84e9134619ac4fb8174823f01944b2849504a6047c05c895700ca256422b86cb0d0e0cb44ae895f031a258a08fc015127a2b6208ec68707c62d748158487130a1ff44d685ff06f503de098825e81e31b3c33a869b02f5019664d806501e21c1c16e40f1a18201961968c0b002a1b3c34d80f101ee019408e8183079a136a08ecc0b002a0f4426d40f7a7c604d4203406580ca1c2c0998a8a81e3008c00d818280cb13c403240e19816005426d40659816005403284da817f40c42be819d26b90196032869b065a000c05c80bf1eae038407886c5096212cc13040f18e16000c00a86cf23ee4a14062817d039206ac2028b0881c3019405f8c0b0e16110c19682ed04c21b3c34d8c0b0d7e1b041fd8077077a0dfc0c140bf8d9e0cb434d811d0e161c1400185dd040a005449d8343017e038407881bb0c120d140c2811f03ee060c0a3821102e63bbc7818d891d56386c74580f7238e46520b9c9e51815051e36780ba81c31c2c35284770d8212c40d582bd23f2473c070411d85360e7a078c0bf0d361c2c19686cf01e21afc17581b303260e1403b818281e31a94001847722a606ac85f856d23f203867778d891dc23aac0a380f11cc605546e640bf8d361c2c352832d000611dc2ee86cf05ea4c440e4825d199245c48a98ee11b9a439c85f80f11d5501963858705002a282405484291506019405cd381181502a6382870b002a02a455580b9153102a638580a912c502e654f8aa1137a1a3c51f40a98e161c14594870b002a2bfc3858389149d0196054806515a902a64bb897b12ea24e453a897880cb170400a838b158d0056070801500ca000c27380a91562176c26c9461181638d418c85b7139d02a613b801509d601942738ac5085203842f285bd07822b5c5238fe710ea1f2c1f0931d15d90056032801509ce2bc2047c49b09f9019607080b9011e05cc08e80bf002a02a433a80650be2) (ReplayFast.packedGroup 6 0x40c4ef400180021c14000801500124114001803b0d9e01d47b09363268e101402986990d6606dc032806280eb00ec9e0800880cb058c12a406380c602fc004893b0231018e0318009002a2782031c001002a0024a01829d01aa1bac367830c8043014c89d4001802600040048015123e00ec4f08067268e468415440098012018c010804f00ca01b401d857b00061b3c10f404f80da1c52010c00900c61c14010806d00762fcc2ed93d68043002403180650e0a01b4027803b0af60a1c00a86cf09b607240af80e50cae48ac34d802103c24e9494f93af07b90196036803b1a720b8a031c013000200ec03680090af60a1c00180150d9e1c14374926f016220a405680f90053076c27b4009800601b4009803b002a1b3c00480650e2a00a437593c9056203ac05f91a501660e5420884f7018a454a014c01300da02f40098009031e01b403287150d9e0bd4004806500da00ec0148bf3234a176c9b9402980120194009818f00da1c5400a86cf005213dc0af80090dce004c0c7806d00ca1c5401d86cf00c6020403d83fb00a601440e480e524561ac400f913a80c70024373801300763d840c780650d9e02b469440298052002401d80130e8a018c21480651ec2063c00a931109e205b41988ac71506048c1ed40638026390403181431bfd0196004801300ca063c00186cf0df61bfc0418051044901960808012805300a4036801300762a4418d89d8805300240368013002a280c6fd86eb1c0500260048013007601b400a8a911406276418d80291c2e01940008705038d01960368013002a2bfc1c58e1f0e062ca2014c06d1616004c00a8aff152200ec4ec831b03d6237c4708a031ec21d144ca8029143a0b4403a826307f62b843758e1319e237847088171046e0e74469903a8053004c01d806d13b20c6c117806d11be238458580130dd6384c6f08aa502e2054470c86bd07761c54a2684f309790026009800900fe048c01d80650e8a00a47b080851516030c54b85e506621b6437b8a3b0fde20143478a81150a11444de8a8309e23efc8838a86810b2a2c0618a9700763d840b680e714761a3c7f38a8510e626f43f58a8309720bca03fc03b00ca1d140048029002a3d84544803b002a27442df82670026190457c88cf11a208bc03f854b010a1c1427a84f316022b1c57484a114f50216009803b002a190407089d080ff1bac4ca8013167605c403f8611085210b49998d2480ff1bac00986cf1612347c77d8c030e6a1cac206839303023bda032c00900520054032810515110196009803b1ec2002401480f50e0a02fc001806d0d9e048c4e18a970b7e01941ca93730166181c30191f9018a2a0c54783691ac2042a032c013001202fc01d8f61005203d43828123152e270c1348267116622c411780650ee23db40468a830d7a0c64278808a80cb1a940098143028205c403287351806337c075865080cb004c3cc872b05d210b4774898b05623be2014c06d002600ec00a88470246112c4e14009802600ec7b0811d00ca02fc67c8de7013a05c400481251376281444a82670636385c0148085000100a62df803b1ec233e401686cf08420e54059807f0bc201ec710802900be1e9c044882d0e6a4cc430940098026379c0b8803b1ec233e404e806d0d9e08bc07a8085072a4dcc059807f0c0e112471080c523d60e4c0768e271bde073c28a8008810b361471186bd0a59019608e801300763d843a280bf0dd604c40328085021e03a4279831b03aa2a94709410f845e1bac03680130e2a04ac1c5838912660cc40878a4682572654009803b13be23ac476812a821f1a6c00186cf04aa25b40b686c51a6a123c249836b219a0622042c6eb00ca04c411780bf132a000c036801300761b3c45889c31166099c087820901861c5454b8933010a2a1c308869b0f9a37b4064892080cb04c405f854b00ca021454b80c38e0a13d42798a9315060f8c54340858076270c2df85e512660214543882d2386030a032c22f002600ec032899500da004c133831b1c2633c42148aa5005a1af4087871509ea2312098c0bf132a004c01d81251376281444a88970257099c18d810e824b02fc01d8265138603a411e89de823b004c01d8f6100da005442389d111a2233c57c8a890c8208bc1338269020a1d14375810f9bc2384c6788171085210b48d64105802600ec00a864113a23d8407a870501c103d6001806d002603d438a41018e0a000207ac34124f60004376408d802607ec7b68e7d051a1af435f842d05a61cd49b48e80805300b4009831b024604140f582ff0c860a5c14a8c5707920f141e3808d098a1cd43ff871b0f0600a410740e181c22c1203ac06d00760054423807514b903ae36782f480cb03a403289de81d300ec00a89d100da276438284f513b6272c1f184f3139d0386a388a48818713c454140bf80da004c05ec03b002a06844e98a8b16162be4588831b024606a4525408380761b3c041807b0bb60912036c70700da1a9400980010142053c0ac912505b901b6036870b0e0e2cb205cc05100aa0cc449d85fd04fa0242036c70b002602840368a9300fb0ca40a78159224901b600a8b0100260e245284065871226fa009c013007624a2009c95700da004c38289590d3601944b4807d065203d203ec06d0e16258c2df870512d21794032801312b2)) (q (ReplayFast.packedGroup 6 0x1d6c38f90f112bd003610e894b009e00340498968806b1e1c3848089126215ac06281530756010404e80d50cba02cc01a83530c92045c08540d582a607c42e985fd087d033e3848968818b1c2405bc969009e252c49b9387125102762e9827b03e208b40ce80030bfa15ac3c38153075610fc059865d06a600d448a82c08113030c04482050d4a182c4a58937013a03e42f9868f1fe621e411f81a5034e41b44b0409d9e6e3e9c435887922b23fcc4c44089843a252c0278089013a252423e8926813b3cdc7d388791fe625a2044c0b701aa03142f993848103182c075406d81b603c44239233253901a602286c480cb49c416080cf0222507a030c09d03f5017607990ec808f02fc022c6b50d764b94022804700ba133c9f1813100da13b4275805f8686245c669405d8d821aec35a8047008a4b94369805d033e13b4094405d82621b4c331846308c2134c22093e300ba1bfc004826b07021c7202ec40304520aca023c6d309ce0ff2022c6d3008a132c1b386b5033e093c26792e50d821afc03e804f07ee13b40048047064607f493789f2808f0d0c49d8eef02fe395477884f912b9011697286b50d8201a4384813b026601840b586d3049e13442698045071a116c14f8651005a1afc51e942309d605a407f805d055e118414c82eb098205e467e91a5039e020413985d10bee1e3c0dc818b00ca049c02f804701121cd4239872a808f4694328823504ae38e40238df8810328f48d281cf19fa1944016884f01fe182c352808106e2006c02f91b1167e06cc3959007234e1cd43a18da90112095c0958dd682771b4c15881d908b6022a099c6c125ca01a438480e90253139c04541278da604a4002401f8036007c093413189a2056a096c09f01ba0384400809682574694328823504ae3ad42358eb0824b187c31283b48003000481a4123800234ba08ec00106c904560008d68821f00043e2410b800241f2082c0011f59040e0008b18820300047bd40fb80022cda07cc001153903d6000901a81e3000484340ed80021c42075c0010e2d03a6000832e81cf00044ee40e18002294a06ec00114410356000892e818b00044a340c38002259a05fc00109b902f60008b20816f00044dc40ad80022a5204fc00115a5025e0008af4811b00045d3408580022cba041c00116a901fe0008b2680fb0004270407b80022d8203ac00109bd01b600086d309da09ac389406989da0022032c3a5074e2afa031c001264d014e000812d044201a47d6404f80022e82025c001161d00ee0008ae4804f00045814021a30e45644e040159e5a1b12009c001150e0c7c57a401192b225a44ae895512c2241c4a9400f859e273a004c713000300540008009001e136c642400f82c60004004801509b64bca004c0010652000c00a85db004211a401380091f261bf41a44009800207fc194803b004e2f9400880210e0a3c8400784a5007601b4000832900260084a1e8287004e4f049a39391001e1c141458f210012390c65b8ec48023009c090800300020084382943d001e176c00a801100da00ec0d78847032e2c92013c001065200843819124804300042ed8e3506520a64036803b0d9e1c54025836b07420afc0278027040201ec1fd8020809f000414c832903fe3482025c001004e07fc000802704020ca432a835f0d9e0a64187800300da1c542ed8e35007601ec1fd80512276089435f8bfe804f000414c83291a41003e007800100060ca40cd400f80da1672004c07d000300040ac802700da004c0009283007643fc00784f3029e005400481c7140637f2004c04b004e01b40098001250600ec87f800f09e602fc278814f001200540278ad5160a10a40918dfe809f012c013806d00260004941803b21fe003c27980bf09e2002400a80531d960e2c833404b80da000400784f3017e13c40b7801515222a0c5448771152d009e000815700da4a0c01d90ff00960954013806280970194007801309e6013c278806d00760054387884707161b645028fdf009603c4226902b1505012e0008157029e01b4941803b21fe0a6c0d987c100da004c941803b21fe03ec3758c9f256e29ca013c00f000213cc027869b02ae009c0369283007643fc367804b04a901960138001001e13cc027869b02ae01b4941803b21fe1b3c49d825500ca012e0d8860d03fa012c0788005053a0e1415686bd0a3901960368001250600ec87f815704aa018e0db801b263d014e00a826d000205bc03685c10ee2071a013c1550001003e0008c551ce2000495b800102aa014c0ac8705002a13dc0ab814f001201b4941803b21fe3154367917d263e02bc87480630bb6007400d80ad23ea07047cd893b1a06003c009829f007601b40d7849b002a211c02987050e1e019408a8a9e801f37f46d98d711d2a34447648ecb1d72009c0e18fb1013e003a032c06d0076037424d81ae80a7000400a805309ee1bfc031c0af0105014e03686ac801301b40008c551f9613d438a800100da31547e584f10002004c05b91f5007601b462a8fcb09ea122c9ad8421250643fc0b7829f0012014c04b84ff10121c8436c83311276320c33b8f7906321d7451d405380121a3c000806d18aa3f2c27a829f084205bc27f88070e423cac36c9001038d0026000806d18aa3f2c27a829f084205bc54b8015160a004c01d84ff1012) (q (ReplayFast.packedGroup 6 0x72200ec045000605ec02c83af003a1b1407281b58d32081a0bdc00309da03ae1c7869900d200240a8401d800601541d7941f0d8a0b0c34c8391003a3dca061c181068502d626592b709ce31547389283079e13b4369800901da0114061813b029602d4a0f81d505860c3410d80e8818713b4076804500120564265814f256e139c62a8e71079e1b4c05780c301d60e8401c829d05b503ae21080ea818713b40768045001205640a78c551ce21b4c21080c301d706f4a0f831702160c32061c023003a056427680ed008a00240ab83cf0da60e8401c813302a20a6463a80bb0405029e1ff8362802f29c4053400d818607f44ac80170d1a00340fd895a801b13ac0068017125225542e481b5211500360fe800d1e5e07f400681f5002e1b54075820112aa06940bd83bf126217cc85e895a8403005c209895a83fb07f4273895a83fb005c0fd80170d1e24da00bc01712d213cc006401792d203ac00b895309da256c3bb895683f7435c4ab41b590e21c7c90a895681d70024008800d09ca002404086a5002200344ae80c30b76256c4ab921510ce217c43487d3105a3ff439084ef01d5061e1288187036902361bb808c83f3060c503818483ef049c34b832683e7053405041ef81d20b0204dc25f097e08ac192401586964a7c00a407f813601fa008c60b002102a6054807e824b049403f4035806a01fa04cc09900fd054e0a9807e817302e403f41d783ae01fa0f5c2c900fd00e601c807e83d3092403f41bf837e01fa00bc01700fd006600c807e83cb111c03f41e1886a01fa0ecd28d00fd00fe01f807e83ab10c403f40a1814201fa0e8cd2300fd073e629807e812b025403f41c78c8a01fa0e1d4d700fd0706551807e837b27cc03f4191832201fa0dbc1f900fd06c6191807e82f305e403f41af874601fa0d5c38d00fd06a61c0807e834b0df403f419f85f601fa0cec5c300fd066e170807e832f213c03f4193856e01fa0c7c24d00fd06363c3807e831720f403f4189854e01fa0c1c27300fd0606135807e82f746e403f417784b201fa0bad36700fd05ce123807e82e3149403f416fa0da01fa0b3d02f00fd05562b8807e8013182c00441518ad601fa0a6c70900fd052e314807e828f189c03f41438c4201fa09dc61f00fd04de30d807e8267186403f412b8bfa01fa094c5fb00fd049e2fc807e822317dc03f41098ba601fa083c5d100fd03c62bb807e81c715d403f40db84f601fa062c62d00fd016e21c807e804b0094062870901ba288c49880e310be3cac02d833121da26ec19080db1426139c4fe814b22522842071c0dd1262462487889bb093a286206dc025018a1c2451180dd0486422c4368a14818b009449880c50136288a062c6ef01d9026e00b809880e318d423d4025802201fc4988a2301ba00942638a12804b009449880dd21da26ec190807f0022288c2f284e713fa28543478724804b004403f8331004a24c406e82d500b501b6001818b03b50096511801180225064012816101b50096008833d00a60092008c4ed09ea01b44988071034201b450a807f0b7601b444b8895141e179c1e2842900221f3c404883b0812102c27d84ff096e38ac27983990136041c0848685142501c603680dc804b031493686fb0daa000c1278f93224a43b411385a900e200941a78063072a1aba062d0ed1f1101b6036822f08ca0a1a036c06d00ba13b403f80e3045e03c42dd897100da05bc13289d109ea272c21480111ff101b6381806d018a038a075c87f110209d44aa40c580fe099411784f509da13cc0ae9125063243b403f80f113a2273c31589ca80db038c062926d0cce0c64090822f09da13cc876807f01e216ec03640c581d601fc279816109da13d407e80c312b2256c4aa80c50c5503f627680f3817e010a075c07f01c608bc27a944d09e6075414f80630f82039c8f581b281cf12ec32840e381c601fc27a84ed067e068487685bb01ce03ac19089d1139612b44e640eb8b7617a436f85ef10ce10a43c189cb03d20832073c95512523eac4ad40e383420cfc27684f50df601fc12790ed089a027c01380e7205616fc25540538dae014a06dc33d046503561ec81bc819f0cc468b407f80fe2b82049c5f1096901fe0498aff01aa033c03f86711652242452740d589ea024c06782f100fe19c43638aff159e293c2ad845120e20a4c3fe8fdf224e21a458e86db13b20bf4a6e8b148127033c178807f09da2ca44b180e30126293a067c07f1616033c59480d515fe13ac2738acf15e20aac4b140d580fe033c52c8b28819f01fc54884f509da2b3c57f8c150b9211944ec40c58632449205bcef31b16051470f409d931a0c02044c31f0125010612780e880233f5c38f9093205500364ac80c301fa030c02089690d1a0034498894b11ae21c438f80110c66447a008c00d1262252c02089690d1a235c4398957089e0042006c041018611dc0068176802304dc49b400d808211dc4ae809d016e0a9c0f880890702259400886990019027602080088113030c15381f112a60e0426489548083030c4ae80410e12259434384a109ea2554276895b06f20a0c79c854b14f22582020c4f512aa257406189630b02255a01ac27b0bfa1ac49b3400d8e1208740618035001a0104257894912861e243ad8a4c80831c240618035001a252c067901f10e2) (ReplayFast.packedGroup 6 0x511c368812703ba0af200ac0130b4216c42d48015008200bc1ac804f007500be020802f0026001407481ff053200f42d485b10b4200141ca82b50379010610c80050b6616a400a802f0b62004c12f821501760794021403d8d7e055415d4015802a0864002802f002616a400c803d008206bc021c6bf02e901062d885b30b52004c05d403da7d2446a017c5b30b5216c40098061005e511c05d403581d2001403f80ec806334dc142402f80c2005605790e88027001495b80a1005e011400a807d005e139c00284ed002a4adc0508031022e0b5c0094031805e139c9388015000a4adc0918031028e003c00284e7000e1b4c01a8137007900d600280a101e2054426684ed0da600d4669804106860a641d04041800a03c40a8804309da1b4ca118189007e1ac40208a16808700140dc81b717b100d627384eb000a13b40b580331b5a061c0d881b88067290c0708a4514aa0aac5234031805e0054007800509ce49c426684eb256e0284a0f8033006200d40d88917283e000c3628699000a00d40d880550da6041c0c2813b038a0a2427686a519a60d0c01283fb1c762cfc021405583720b2c0dd404399fa32f4672872b1d7e1cd468d8e091d3a1aac75d4035800a06f4109806f01d20c0c6694031802a001415f8637006a00c40de4035800a13b40d8831500bd00ce08e8014805f02fc00ad2b7000a00cc02c927100c2010c0b6803509ee00bc083819b00b60f2c46e81c302e621741d48151002900be00280590066010c938806102da00d427b8129053e006415c82b1144a065c3fc8521040a042464d8219068608bc0328193080610fc02a92ad19ea00ba032c005183631e40ca8bc6805f52741178205005e001467e81530d7a124414491a500e209ba01ac003006a1b4c0028f47079e195416380cb08c20724034805105b600e201ac6d3000a00642908109193608641a1812b030210fc01a813080c300140504059800a028434d800300c2032400280332622057c0e48087008600bc144816d0d8a016402884f1029604cc0a3815502a207840328095032633f474d83d7040a326c841819906861fe467a822f00e209bc8d2806a80e32dfc47e8f1680d7380c6dc8ed3051e3b52030c00500061b5420082b1000203a413f81db040a051c61d8c79191a25440604033800a07ca013c005029900862518d34802338a40304005800a0202004c6570cba09fc185400580120014008802101d21b4401385df04321bfc0c283cd07a202ac9418c5500e6044c00e40278dfe0084368801101d200141158270800b004401080e909ea1a5c368802700d613cc27686ff006601c404d898b080651345158077079a15bc0024071a4e25132035c0fd004f009c3778008804f009c2798008804f01c404280710d2e0044001802101d2120c09084f5034201ac05680e1013e037407a810103da1e9c04e8823105a009c0968069017a152c2b48103238501c603886970022000c36884ed080901c600385bb00420c6436f885f1eb63ff40908a5515ee4a745828071027216ec18c86df10be3ff457b929d160a1b4c52a8f5b10ce20b43e980e9152e126440e8a2303ce163c2ca807907aa181c1ad8c7080f32b5421491c30812152c1b98775065501c6090831906620c148898a9680d7181434b86d103e2000c276834102c20d14111825a80cb4c4493c8bb117290086004802109da0584079402180221a5c3688065004213b4279927100465132032c0210226002436886970391013e12f800f01ed00ee05f825e80430024010803389da02fa011c0030809007e011801e8043008400480110da21a5c276803300d601dc03c86ff23ea02ec1e682a88043002400886970da200842768033250602bc8fa82bd0dfe0772019c003080a097a010c0bf09da002200ed2e50215003e007812f001e02d427684210012004e26580030d7a1acc12780130da6139c275830b19a604940de81b1122d004e1e786d3068606c40df81bc801f02d400684ed09ce0a7c08f801d0066002400686d309ce133c1e7818d0042003c8928013009e060449d8165027a4c4418e400f89ce00ec534800d079e1b4c19886f510ea208c007803f8186013a007c4eb09ce071c64d800f064204b405e403b89d6003427380f9038e326c0428321001d00860c68045001a1a9427584e70076396c72b832b008a003436984eb09ce0f3c5348071004211e46d0927102d2019415e80d90266052c0e780a6806713b400680b5099e139c275829f023e011400e86d30d4a0f3c21083190012063401d8e7300f6150c041802101d200fc0c0893b068643f47308de31cca38fc0f18e49006602940e6927101be3552010c4eb09ce071c64d80250be61bc443a887110ee208c38f8721011e043c01084b513c620044f54083863213ac573849b21ee39d4046808280f70c64275800d09ce2bdc038ca6900e201ec5a28a5f012602244f38f2f153501c604b86b915dd00ee01d809715de2b5c35c8af68077052427c80a30a8603ac213803b11da2b9c1958b23089e3b9c2f68fe30fd900ee44c887310e21fac38f817b00762b7c36e837700e105ee155852b017903ae56a809f1586092c44c401d89d6139c26583cf0da6011400e80eb061a0af4a0f81df085647cc2b482291ef103ae27384eb0da6000c276817b00b203aa0bdc0e5036a)))) (q (q (ReplayFast.packedGroup 5 0x4400984e7030604440dc838f2732007405780d502fa04342658077002d007600083fb0035005e05580d68003000400a800f000a006c0bb800b001201749418c55002204240098017003e489c0578073122e06cc8fa810d00562e641e6843703d200fc49d80b6802f003c00d800b000a01dc000801502ee002402e928318aa0044084801325ca034408a80af00e6245c00e810d053a02ac01b81e903560d0c49d80ef002d0006004800b00264fa400d805d001e00140848015027601dc0c283cd00020aa200dc00b0012017400780050212005400982710b4e026400c801d0cc6008403e84d68023002400a800502560044005400f801e1694004800b002a0014008c0db02ae056412d400f8da2197436a8009002624ec1a18bd5181e051400e8c928013002c00280a1029a4f8c00480db001d002600280a1001202fc00280a100164f8c0a680130036004413c81808023004c49d80108043000c0a6865d054600e40d280288037002c009825f27c600140a685af0b4e026c0e086bf02a203640858115053a00dc0c9818b017200461a18cca8013002c9f18003000a004c022800902620f3c32b810b003100260228015000a002c0d486d3029a004c01c818112760d0c48b817f02da042c004941e801f002c009800503b224ec029817e801700bc00a803b001e00d4002814d0015003e01780130162000414c8f250061002e00780351ec200bc009801b045e03a414c803d04fe1a6c010801101a2002c0194011801e004c9e48f61005e00d401e801104fe11dc00a8105055e010c4c58041170a1afc73f8e2d1a26072c0164041806a00bc074803d0d36093c22684e7002a041419884f10fc500b6009898b0ca22e140168169081e356c6d380ff111500f60178015000a00d408280e9001e3d843528013000e00f415780410086262c67e80450d7e1b0439b81c1147a2e1407f817301520e947c3840f1d4206442b091a6808700140d79372808300bc00a8169020900f6017801b01d20a6400a8105045e003c0098f610586473c0b480338026095c5c3814116d5006e01780e928460092007c013005e00d400d8745000a3d8400a80e9053205347928025017e01f427384eb001e060c003811100aa00cc65e80b1006100ce0098d3d0066069c5668adf16462bbc15580bc803700148be931f25ca0fec00d817101d24a0c0d1859e807705640824035806a00be002802f014200bc01d8013008e097a01dc013005e3d8412f8745002a44bc00282c1057a197401d814d02f2075c1a1893b02fd00ee0aa8ca4805f004c0029283005e02bc8f391f505823de40aa941e805f4a0c009800501da) (ReplayFast.packedGroup 4 0x440018005019e2eec004818f016604640a186b10266133c1a24009802a0044a0f8008803f058c000401d8022001400e80f103a6507c161401d802200146ea81510501005e009801100060004002915302a2063c05c8163000a000c00891530d36052c099815101b2004c0c781430002024400b80cd28061b4c22d815b06c602ec07d82bc802f0014001801122a6052c000816100221a6c00180011776139c2024015802a000400980670216474c32b86630156056c83d836c802b0b0414e86630026000403394030552135483d896e802700040289347000a004c0a580050212005400980db1276004417680030002005c324941f22a6031409d801b018e044c0038313099e046200dc2c304360b0200bc013000a036c00b8f6927320044176811b022e0014084801501b624ec0ec80010276006c05f80d30216337200dc00502760004369813f07b202ea00bc01105da015c001800502de054434c891501a1004e0028109002a0044176805700060004009816f02a2044434c8b8d02ea1b1408b801701a6002200bc6d303f100560088003000200140fb401380220bb402b8001000a058c0b0815d02ce24ec0dc806311fd0046030800f829e0002005c0630001002608582c08003000405f8001002a003c002801b02ee002c004928318aa)) (q (ReplayFast.packedGroup 3 0x42143e0841f079601d2004c007000a002400081390d361acc0058f4d000e0004007808b06121b54002817709ed00260a6807e800f000400380c700260392003c0110012001c0018001000a005400b8019020e006c00e812909ee1a6c202401d802200041728312803700140088009000e0bac00980170032067c000816102c6053c32e83ef058a1afc49d8bad03ad005e004800102c2058c0038011000a03a40b3893b002e011c65740178012001c00886b50002008c00ac009000e01140084009804e0042003c011000a005400380090296507a004c01b03dd001e0008161002a003c00b8007003e0074000801302ba) (q (ReplayFast.packedGroup 2 0xe41df8013234a05840e880e70049004e56d8b0713a6012c57c85c5104d004600580070532007c0048003009a01240038001026a101c14c80030daa00140b081ad03a20634036400b8012007c0038005000204e40b081eb03a20094005819d1e99002e0028129000e074414c80030daa051c0718151292e) (ReplayFast.packedGroup 1 0x340038c9b001e0014050800126c6002400f800f000e001400081390532000c36a8121001602fc024804d063209fc008814702aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32032 : (runProg 6 (evenMask 217) (s32032,get4 s32032 0) p32032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h70 h78 h79 h90 h91 h96 h106 h111 h112 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u6 := (R u70 Z228 70)
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have good : Claims4 f s32032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),(R (R Z5215 u91 91) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6234,Z1971,Z1971⟩,⟨(R u117 Z2844 117),Z7338,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R u70 (R Z279 u66 66) 70) u78 78),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R u70 (R Z279 u66 66) 70) u78 78),(R (R u70 (R Z279 u66 66) 70) u78 78)⟩,⟨Z1221,(R (R Z5509 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u111 Z2216 111),Z6500,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2999,(R Z7479 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),(R Z4571 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R (R Z5629 u32 32) u96 96),Z1473,Z1473⟩,⟨(R (R Z2480 u46 46) u64 64),Z6936,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R u128 Z3246 128),(R Z7778 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4862 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,(R Z5786 u106 106),Z1796,Z1796⟩,⟨Z2717,Z7128,Z2717,Z2717⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1116 70),(R (R Z5245 u32 32) u96 96),(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z2030,Z6298,Z2030,Z2030⟩,⟨(R u128 Z2896 128),(R Z7373 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4316 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z5562,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z6556 u46 46),Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z7586,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,Z4693,Z599,Z599⟩,⟨Z1520,(R (R Z5645 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2585,Z6996,Z2585,Z2585⟩,⟨Z3337,(R Z7838 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4885 u78 78) u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1834 4),Z5854,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7192,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3830,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1156,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1156,Z1156⟩,⟨Z2072,Z6354,Z2072,Z2072⟩,⟨(R u57 Z2927 57),Z7428,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1337 90),(R (R Z5597 u32 32) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2295,(R Z6638 u46 46),Z2295,Z2295⟩,⟨(R u128 Z3097 128),Z7643,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z653,(R (R Z4807 u78 78) u91 91),Z653,Z653⟩,⟨(R u79 Z1599 79),Z5698,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2660,Z7057,Z2660,Z2660⟩,Z3415⟩,⟨⟨(R u4 Z976 4),(R (R Z5092 u91 91) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6078,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R Z7244 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3874,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6426,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7454,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4455 u32 32) u96 96),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1403,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1403,Z1403⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6901,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R Z3183 u46 46),Z7699,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1735,(R Z5759 u106 106),Z1735,Z1735⟩,⟨Z2690,Z7084,Z2690,Z2690⟩,Z3470⟩,⟨⟨(R u68 Z1013 68),(R Z5131 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1945 u46 46),(R Z6156 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2806,Z7297,Z2806,Z2806⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R Z5228 u112 112),Z1087,Z1087⟩,⟨(R Z1998 u47 47),Z6250,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2857,Z7347,Z2857,Z2857⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4023 u78 78) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1231,(R (R Z5513 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u111 Z2222 111),Z6514,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3003 57),(R Z7518 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4599,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6952,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u128 Z3295 128),Z7798,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4867 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5804,Z1813,Z1813⟩,⟨(R u53 Z2725 53),Z7139,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3795,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u70 Z1121 70),Z5252,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2038,Z6310,Z2038,Z2038⟩,⟨(R u128 Z2903 128),Z7399,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4340 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1319 90),Z5582,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2261,Z6581,Z2261,Z2261⟩,⟨(R Z3073 u64 64),(R Z7593 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u90 Z1533 90),(R (R Z5649 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2610,(R Z7005 u46 46),Z2610,Z2610⟩,Z3352⟩,⟨⟨Z938,(R Z4890 u78 78),Z938,Z938⟩,⟨(R u68 Z1848 68),Z5895,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z7211 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3839,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1161,Z1161⟩,⟨(R Z2081 u112 112),Z6374,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2931 121),Z7435,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4428 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1342,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1342,Z1342⟩,⟨(R Z2320 u46 46),(R Z6660 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7653,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z677 u6 6) u46 46),(R (R Z4812 u78 78) u91 91),(R (R Z677 u6 6) u46 46),(R (R Z677 u6 6) u46 46)⟩,⟨(R u1 Z1668 1),(R Z5716 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,(R Z7064 u46 46),Z2665,Z2665⟩,Z3422⟩,⟨⟨(R u4 Z984 4),(R (R Z5115 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z6094,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),Z7252,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u70 (R u65 Z207 65) 70),Z3878,(R u70 (R u65 Z207 65) 70),(R u70 (R u65 Z207 65) 70)⟩,⟨Z1198,(R Z5476 u91 91),Z1198,Z1198⟩,⟨Z2150,Z6450,Z2150,Z2150⟩,⟨(R u57 Z2947 57),Z7461,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z503,(R (R Z4464 u32 32) u96 96),Z503,Z503⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5617 u32 32) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u111 Z2441 111),Z6910,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u128 Z3199 128),(R Z7719 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1750,(R (R Z5768 u106 106) u112 112),Z1750,Z1750⟩,⟨Z2694,Z7098,Z2694,Z2694⟩,Z3475⟩,⟨⟨(R u53 Z1027 53),(R (R Z5150 u106 106) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z1950 u6 6) u46 46),Z6178,(R (R Z1950 u6 6) u46 46),(R (R Z1950 u6 6) u46 46)⟩,⟨(R u53 Z2810 53),Z7305,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1103,Z1103⟩,⟨(R u111 Z2011 111),Z6262,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2878,Z7354,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4140 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1235,(R (R Z5517 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u111 Z2232 111),Z6534,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3013 57),(R Z7562 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4648,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6973,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),(R Z7808 u46 46),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨Z887,(R Z4873 u78 78),Z887,Z887⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨(R u53 Z2731 53),(R Z7163 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,Z5286,Z1132,Z1132⟩,⟨Z2052,Z6322,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z7412,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u70 (R u68 Z372 68) 70),(R (R Z4369 u32 32) u96 96),(R u70 (R u68 Z372 68) 70),(R u70 (R u68 Z372 68) 70)⟩,⟨(R u90 Z1326 90),(R (R Z5589 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2276,Z6594,Z2276,Z2276⟩,⟨(R u128 Z3083 128),(R Z7608 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1553,(R (R Z5665 u106 106) u112 112),Z1553,Z1553⟩,⟨Z2623,(R Z7032 u46 46),Z2623,Z2623⟩,Z3359⟩,⟨⟨Z956,(R Z4896 u78 78),Z956,Z956⟩,⟨(R u68 Z1857 68),Z6046,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z7227,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1167,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1167,Z1167⟩,⟨(R u57 Z2089 57),Z6394,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),Z7439,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4439 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R (R Z5605 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2332 111),(R Z6676 u46 46),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7663 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4822 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z5748,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7070,Z2669,Z2669⟩,Z3428⟩,⟨⟨(R u4 Z990 4),(R (R Z5119 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6122,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),(R Z7261 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3882,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1206 u32 32),(R Z5485 u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2159 u46 46),Z6462,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),Z7466,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4515 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1447,(R (R Z5621 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6922,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7736,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z771,(R Z4845 u78 78),Z771,Z771⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5774 u106 106),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2703,Z7109,Z2703,Z2703⟩,Z3493⟩,⟨⟨(R u117 Z1053 117),Z5166,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u70 Z1959 70),Z6200,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u53 Z2820 53),Z7320,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1110 70),(R (R Z5241 u32 32) u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u111 Z2020 111),(R Z6278 u46 46),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u128 Z2890 128),Z7360,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z334,(R (R Z4204 u32 32) u96 96),Z334,Z334⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5538,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2242,Z6546,Z2242,Z2242⟩,⟨(R u121 Z3027 121),Z7576,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4659 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R (R Z5641 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2581,Z6985,Z2581,Z2581⟩,⟨Z3319,(R Z7823 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z895 90),(R Z4878 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1827 4),(R Z5841 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7184 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R Z5297 u112 112),Z1146,Z1146⟩,⟨Z2059,(R Z6334 u46 46),Z2059,Z2059⟩,⟨(R u57 Z2920 57),(R Z7419 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4380,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1331 90),(R (R Z5593 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6614 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u128 Z3090 128),Z7634,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4802 u78 78) u91 91),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1571,(R Z5671 u106 106),Z1571,Z1571⟩,⟨Z2645,Z7048,Z2645,Z2645⟩,Z3388⟩,⟨⟨(R Z968 u91 91),(R Z4903 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),Z6066,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z7234 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3863,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z5460 u91 91),Z1178,Z1178⟩,⟨(R u57 Z2100 57),Z6414,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),Z7447,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,(R (R Z4447 u32 32) u96 96),Z440,Z440⟩,⟨Z1358,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1358,Z1358⟩,⟨Z2382,Z6887,Z2382,Z2382⟩,⟨(R (R Z3179 u46 46) u64 64),Z7688,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1712,(R Z5755 u106 106),Z1712,Z1712⟩,⟨Z2677,Z7077,Z2677,Z2677⟩,Z3446⟩,⟨⟨(R u68 Z1006 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6142,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2786 117),(R Z7283 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u70 Z270 70),Z3886,(R u70 Z270 70),(R u70 Z270 70)⟩,⟨Z1211,(R Z5498 u91 91),Z1211,Z1211⟩,⟨Z2198,(R Z6480 u46 46),Z2198,Z2198⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7472,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4552,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨Z2472,(R Z6928 u46 46),Z2472,Z2472⟩,⟨(R Z3237 u47 47),(R Z7755 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4853 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1787,(R Z5779 u106 106),Z1787,Z1787⟩,⟨Z2713,Z7118,Z2713,Z2713⟩,Z3500⟩,⟨⟨(R u117 Z1062 117),Z5188,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u70 Z1966 70),Z6214,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u117 Z2834 117),(R Z7328 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1070,(R Z5219 u91 91),Z1070,Z1070⟩,⟨Z1977,Z6238,Z1977,Z1977⟩,⟨(R u117 Z2845 117),(R Z7339 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u70 (R Z280 u66 66) 70) u78 78),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R u70 (R Z280 u66 66) 70) u78 78),(R (R u70 (R Z280 u66 66) 70) u78 78)⟩,⟨Z1224,(R (R Z5510 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2219,Z6502,Z2219,Z2219⟩,⟨(R u57 Z3000 57),Z7481,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4579 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R (R Z5630 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2507,Z6940,Z2507,Z2507⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7782,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4863 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z5788 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2721 53),Z7131,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1117,(R (R Z5246 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2032,Z6302,Z2032,Z2032⟩,⟨(R u128 Z2899 128),(R Z7384 u46 46),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1315 90),(R Z5570 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2249,Z6562,Z2249,Z2249⟩,⟨(R Z3050 u91 91),Z7588,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z609,Z4708,Z609,Z609⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5646 u32 32) u96 96),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2602,(R Z6997 u46 46),Z2602,Z2602⟩,⟨Z3339,(R Z7844 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4887 u78 78) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1836 4),Z5864,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7193,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1157,Z1157⟩,⟨(R Z2077 u112 112),Z6358,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2928 57),Z7429,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4420,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1338 90),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6646,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3098,Z7646,Z3098,Z3098⟩⟩,⟨⟨Z655,(R (R Z4808 u78 78) u91 91),Z655,Z655⟩,⟨(R (R Z1601 u91 91) u96 96),Z5699,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2661,Z7059,Z2661,Z2661⟩,Z3417⟩,⟨⟨(R u4 Z978 4),(R (R Z5102 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6082,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z7246,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3875,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1183,(R (R Z5470 u91 91) u106 106),Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z6430,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7455,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4456 u32 32) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1404,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1404,Z1404⟩,⟨(R u111 Z2438 111),Z6902,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u128 Z3196 128),Z7700,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1736,(R (R Z5761 u106 106) u112 112),Z1736,Z1736⟩,⟨Z2691,Z7086,Z2691,Z2691⟩,Z3471⟩,⟨⟨(R u68 Z1015 68),(R Z5138 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1946 u6 6) u46 46),Z6162,(R (R Z1946 u6 6) u46 46),(R (R Z1946 u6 6) u46 46)⟩,⟨(R u53 Z2807 53),Z7298,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1099 u6 6),Z5229,(R Z1099 u6 6),(R Z1099 u6 6)⟩,⟨(R Z2001 u47 47),Z6254,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,Z7348,Z2859,Z2859⟩⟩,⟨⟨(R Z303 u15 15),(R Z4031 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1232 u96 96),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,(R Z6518 u46 46),Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7533,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4604,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1484,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6965,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 Z3301 128),(R Z7799 u46 46),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z859,(R (R Z4869 u78 78) u112 112),Z859,Z859⟩,⟨Z1814,(R Z5821 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R Z7141 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3799,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u70 Z1122 70),(R Z5261 u112 112),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2044,Z6314,Z2044,Z2044⟩,⟨Z2904,Z7400,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4344 u91 91) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1320 90),Z5583,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2264,Z6582,Z2264,Z2264⟩,⟨(R Z3074 u64 64),Z7599,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z622 u15 15),(R (R Z4761 u78 78) u112 112),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1535,(R (R Z5650 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2611,(R Z7018 u46 46),Z2611,Z2611⟩,Z3353⟩,⟨⟨Z940,(R Z4891 u78 78),Z940,Z940⟩,⟨(R u68 Z1851 68),Z5903,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z7217,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1163,Z1163⟩,⟨(R Z2082 u112 112),Z6378,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2932 121),Z7436,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1344,(R (R Z5602 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u111 Z2322 111),Z6666,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7654,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),Z5728,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z7066,Z2666,Z2666⟩,Z3424⟩,⟨⟨(R u4 Z986 4),(R (R Z5116 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6106,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R Z7253 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u70 (R u65 Z208 65) 70),Z3879,(R u70 (R u65 Z208 65) 70),(R u70 (R u65 Z208 65) 70)⟩,⟨(R Z1203 u32 32),(R Z5478 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,Z6454,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z7462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4465 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u90 Z1435 90),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6913 u46 46),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u128 Z3200 128),(R Z7723 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4842 u78 78) u112 112),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z5769 u106 106) u112 112),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2697,Z7101,Z2697,Z2697⟩,Z3488⟩,⟨⟨(R u53 Z1032 53),(R Z5152 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z6182,Z1952,Z1952⟩,⟨(R u53 Z2817 53),Z7309,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,(R (R Z5238 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u111 Z2012 111),Z6266,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2880 u64 64),Z7356,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4151 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1248 57),(R (R Z5518 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2233 111),Z6536,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3014 57),Z7567,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4651 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R (R Z5638 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z7810,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4875 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,Z5834,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z7168 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,Z5288,Z1134,Z1134⟩,⟨Z2053,Z6326,Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z7413,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u70 (R u68 Z373 68) 70),(R (R Z4371 u32 32) u96 96),(R u70 (R u68 Z373 68) 70),(R u70 (R u68 Z373 68) 70)⟩,⟨(R u90 Z1328 90),(R (R Z5590 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2278,Z6602,Z2278,Z2278⟩,⟨(R u128 Z3084 128),(R Z7619 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4778 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1564,(R Z5666 u106 106),Z1564,Z1564⟩,⟨Z2634,Z7038,Z2634,Z2634⟩,Z3382⟩,⟨⟨(R Z964 u91 91),(R Z4898 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7229,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1174,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1174,Z1174⟩,⟨(R u57 Z2091 57),Z6402,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2936 121),(R Z7440 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R (R Z5606 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u111 Z2334 111),Z6682,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1700 65),Z5749,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z7071,Z2670,Z2670⟩,Z3430⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6130,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2783 117),(R Z7268 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3883,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R (R Z5492 u91 91) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2161 u46 46),Z6470,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2954 57),Z7468,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4524,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R (R Z5622 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6923,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R Z3233 u64 64),(R Z7737 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z773,(R Z4846 u78 78),Z773,Z773⟩,⟨Z1765,(R Z5775 u106 106),Z1765,Z1765⟩,⟨Z2704,Z7112,Z2704,Z2704⟩,Z3495⟩,⟨⟨(R u117 Z1056 117),(R Z5174 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z6202,Z1961,Z1961⟩,⟨(R u53 Z2821 53),Z7323,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3782,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R Z5242 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u111 Z2021 111),(R Z6280 u46 46),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2892,Z7364,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),(R Z4228 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5542 u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2243,Z6549,Z2243,Z2243⟩,⟨(R u121 Z3028 121),Z7578,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4669 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1508,(R (R Z5642 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2582,Z6986,Z2582,Z2582⟩,⟨Z3321,Z7825,Z3321,Z3321⟩⟩,⟨⟨(R u90 Z899 90),(R Z4879 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1828 4),(R Z5843 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7189,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨Z2062,(R Z6336 u46 46),Z2062,Z2062⟩,⟨(R u57 Z2921 57),Z7423,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,(R Z4384 u106 106),Z387,Z387⟩,⟨(R u90 Z1334 90),(R (R Z5594 u32 32) u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2292 u106 106),Z6622,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3091 128),Z7637,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z644,(R (R Z4804 u78 78) u91 91),Z644,Z644⟩,⟨(R u79 Z1593 79),Z5693,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2647,(R Z7049 u46 46),Z2647,Z2647⟩,Z3390⟩,⟨⟨(R Z969 u91 91),(R (R Z5060 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),Z6068,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z7238,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5461 u91 91),Z1179,Z1179⟩,⟨(R u121 Z2121 121),Z6416,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z7448,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4448 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1363,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1363,Z1363⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6888,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R Z3180 u64 64),Z7691,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1726,(R Z5756 u106 106),Z1726,Z1726⟩,⟨Z2680,(R Z7078 u46 46),Z2680,Z2680⟩,Z3451⟩,⟨⟨(R u68 Z1008 68),(R (R Z5124 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6146,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2787 117),(R Z7288 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u70 (R Z275 u66 66) 70) u78 78),(R (R Z3922 u32 32) u96 96),(R (R u70 (R Z275 u66 66) 70) u78 78),(R (R u70 (R Z275 u66 66) 70) u78 78)⟩,⟨Z1212,(R Z5501 u91 91),Z1212,Z1212⟩,⟨(R Z2210 u47 47),Z6486,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),Z7474,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4555 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,(R (R Z5626 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6933,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7757,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4858 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1788,(R Z5780 u106 106),Z1788,Z1788⟩,⟨Z2714,Z7119,Z2714,Z2714⟩,Z3501⟩,⟨⟨(R u117 Z1064 117),(R Z5208 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u70 Z1968 70),(R Z6218 u46 46),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u117 Z2835 117),Z7333,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1076,(R (R Z5222 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1984,Z6242,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z7343,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,(R (R Z4009 u78 78) u106 106),Z281,Z281⟩,⟨(R Z1229 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2220 111),Z6506,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3001 57),(R Z7484 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4588 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,(R (R Z5631 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6941,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 Z3291 128),(R Z7783 u46 46),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4864 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5790,Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R Z7133 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3540⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3792,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u70 Z1118 70),Z5247,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z2033,Z6304,Z2033,Z2033⟩,⟨(R u128 Z2900 128),(R Z7388 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1316 90),(R Z5571 u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2254,Z6570,Z2254,Z2254⟩,⟨Z3052,Z7591,Z3052,Z3052⟩⟩,⟨⟨Z619,Z4720,Z619,Z619⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5647 u32 32) u96 96),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2607,Z6999,Z2607,Z2607⟩,Z3341⟩,⟨⟨Z917,(R (R Z4888 u78 78) u112 112),Z917,Z917⟩,⟨(R u4 Z1837 4),Z5865,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z7197,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1158,Z1158⟩,⟨(R Z2078 u112 112),Z6362,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2929 57),(R Z7430 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4425 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1339 90),(R (R Z5599 u32 32) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6654,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3102,Z7647,Z3102,Z3102⟩⟩,⟨⟨Z658,(R (R Z4809 u78 78) u91 91),Z658,Z658⟩,⟨(R u1 Z1663 1),(R Z5708 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z7060,Z2662,Z2662⟩,Z3418⟩,⟨⟨(R u4 Z980 4),(R Z5108 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z6086 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z7248,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u70 (R u65 Z202 65) 70),Z3876,(R u70 (R u65 Z202 65) 70),(R u70 (R u65 Z202 65) 70)⟩,⟨Z1186,(R (R Z5471 u91 91) u106 106),Z1186,Z1186⟩,⟨(R Z2131 u106 106),(R Z6434 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),Z7456,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z4457 u32 32) u96 96),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5615 u32 32) u96 96) u106 106),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u111 Z2439 111),Z6904,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u128 Z3197 128),(R Z7701 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1738,(R Z5765 u106 106),Z1738,Z1738⟩,⟨Z2692,Z7087,Z2692,Z2692⟩,Z3472⟩,⟨⟨(R u68 Z1016 68),(R Z5141 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1948 u6 6) u46 46),Z6170,(R (R Z1948 u6 6) u46 46),(R (R Z1948 u6 6) u46 46)⟩,⟨(R u53 Z2808 53),Z7301,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1100 u6 6),(R (R Z5235 u32 32) u96 96),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨(R u111 Z2008 111),Z6258,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2869,(R Z7349 u46 46),Z2869,Z2869⟩⟩,⟨⟨Z304,Z4136,Z304,Z304⟩,⟨(R Z1233 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2226 111),(R Z6520 u46 46),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3011 57),(R Z7535 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4624 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6966,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 (R Z3311 u112 112) 128),Z7803,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨Z864,(R Z4870 u78 78),Z864,Z864⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z7148 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3800,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R (R Z5270 u106 106) u112 112),Z1124,Z1124⟩,⟨Z2047,Z6316,Z2047,Z2047⟩,⟨(R u128 Z2905 128),(R Z7407 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4352 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1322 90),(R (R Z5587 u32 32) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2266,(R Z6586 u46 46),Z2266,Z2266⟩,⟨(R Z3075 u64 64),Z7600,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4764 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u90 Z1544 90),(R (R Z5651 u32 32) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2613,(R Z7023 u46 46),Z2613,Z2613⟩,Z3355⟩,⟨⟨Z942,(R Z4894 u78 78),Z942,Z942⟩,⟨(R u68 Z1853 68),Z6034,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z7221,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1164,Z1164⟩,⟨Z2083,Z6382,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z7437,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4433 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R (R Z5603 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2323 111),(R Z6673 u46 46),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7655,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4818 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1692 65),(R Z5734 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z7068,Z2667,Z2667⟩,Z3425⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6110,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2780 117),Z7259,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3880,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1204 u32 32),(R Z5479 u91 91),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2157 u46 46),Z6458,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2949 57),Z7463,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4467 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u90 Z1436 90),(R (R Z5619 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6919,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3209,(R Z7728 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z752 79),(R Z4843 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u66 66),(R (R Z5772 u106 106) u112 112),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2700,(R Z7103 u46 46),Z2700,Z2700⟩,Z3489⟩,⟨⟨(R u53 Z1038 53),Z5159,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u70 Z1954 70),Z6190,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u53 Z2818 53),Z7314,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1105 70),(R (R Z5239 u32 32) u96 96),(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨(R u111 Z2014 111),Z6270,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2881 u64 64),Z7357,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4201 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u57 Z1253 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 Z2234 111),Z6538,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3015 57),Z7569,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4655 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R (R Z5639 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2576,Z6977,Z2576,Z2576⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7818,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z4876 u78 78) u112 112),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1822 4),(R Z5838 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7182,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R Z5294 u112 112),Z1135,Z1135⟩,⟨Z2055,Z6329,Z2055,Z2055⟩,⟨(R u57 Z2917 57),Z7417,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4372 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1329 90),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6606,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3085 128),(R Z7623 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4799 u78 78) u91 91),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1566,(R Z5667 u106 106),Z1566,Z1566⟩,⟨Z2635,Z7042,Z2635,Z2635⟩,Z3385⟩,⟨⟨Z966,(R Z4899 u78 78),Z966,Z966⟩,⟨(R u68 Z1860 68),Z6054,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z7230,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨(R u57 Z2093 57),Z6406,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2937 121),Z7444,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1353,(R (R Z5607 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2336 111),(R Z6694 u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7678 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1703 65),Z5752,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z7073,Z2671,Z2671⟩,Z3441⟩,⟨⟨(R u68 Z1002 68),(R (R Z5121 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z6136,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2784 117),(R Z7274 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u70 Z257 70),Z3884,(R u70 Z257 70),(R u70 Z257 70)⟩,⟨(R Z1208 u32 32),(R (R Z5493 u91 91) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2162 u46 46),Z6473,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2973 121),Z7469,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z546,Z4531,Z546,Z546⟩,⟨Z1453,(R (R Z5623 u32 32) u96 96),Z1453,Z1453⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6926,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7750 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4849 u78 78) u106 106),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1770,(R Z5776 u106 106),Z1770,Z1770⟩,⟨Z2709,Z7113,Z2709,Z2709⟩,Z3496⟩,⟨⟨(R u117 Z1058 117),(R Z5176 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u70 Z1963 70),Z6206,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u53 Z2822 53),Z7326,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1114 70),(R (R Z5243 u32 32) u96 96),(R u70 Z1114 70),(R u70 Z1114 70)⟩,⟨(R u111 Z2023 111),Z6286,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u128 Z2893 128),Z7365,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4237,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5544 u106 106) u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2245,Z6550,Z2245,Z2245⟩,⟨(R u121 Z3036 121),Z7582,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4672 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5643 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2583,Z6992,Z2583,Z2583⟩,⟨Z3327,(R Z7833 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z901 90),(R (R Z4883 u78 78) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1831 4),(R Z5845 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z7190,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3828,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1153,(R (R Z5424 u91 91) u112 112),Z1153,Z1153⟩,⟨Z2066,Z6342,Z2066,Z2066⟩,⟨(R u57 Z2922 57),Z7424,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1335 90),(R (R Z5595 u32 32) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2293 u112 112),Z6630,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3095 128),(R Z7639 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z645,(R (R Z4805 u78 78) u91 91),Z645,Z645⟩,⟨Z1594,Z5694,Z1594,Z1594⟩,⟨Z2649,Z7053,Z2649,Z2649⟩,Z3412⟩,⟨⟨Z970,Z5067,Z970,Z970⟩,⟨Z1865,Z6070,Z1865,Z1865⟩,⟨(R u53 Z2756 53),Z7242,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3868,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1180,(R Z5462 u91 91),Z1180,Z1180⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),(R Z7449 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z462,(R (R Z4449 u32 32) u96 96),Z462,Z462⟩,⟨Z1367,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1367,Z1367⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6892,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7692,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1729,(R Z5757 u106 106),Z1729,Z1729⟩,⟨Z2681,Z7080,Z2681,Z2681⟩,Z3454⟩,⟨⟨(R u68 Z1010 68),(R (R Z5125 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1919,Z6150,Z1919,Z1919⟩,⟨(R u117 Z2788 117),Z7295,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3707⟩⟩,⟨⟨⟨(R (R u70 (R Z276 u66 66) 70) u78 78),(R Z3995 u78 78),(R (R u70 (R Z276 u66 66) 70) u78 78),(R (R u70 (R Z276 u66 66) 70) u78 78)⟩,⟨Z1215,(R Z5504 u91 91),Z1215,Z1215⟩,⟨(R Z2212 u47 47),Z6494,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7475 u46 46),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4561 u106 106) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,(R (R Z5627 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6934,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3244 128),(R Z7759 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4859 u78 78) u106 106),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1789,(R Z5781 u106 106),Z1789,Z1789⟩,⟨Z2715,Z7122,Z2715,Z2715⟩,Z3503⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u70 Z1969 70),(R Z6220 u46 46),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u117 Z2836 117),Z7334,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1077,(R Z5225 u106 106),Z1077,Z1077⟩,⟨Z1990,Z6246,Z1990,Z1990⟩,⟨(R u117 Z2848 117),Z7344,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z291,(R (R Z4011 u78 78) u106 106),Z291,Z291⟩,⟨(R Z1230 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2221 111),Z6510,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3002 57),(R Z7508 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4596 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 Z3292 128),(R Z7787 u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4865 u78 78) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5800 u112 112),Z1808,Z1808⟩,⟨(R u53 Z2724 53),Z7135,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3794,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u70 Z1119 70),(R Z5251 u112 112),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2035,Z6306,Z2035,Z2035⟩,⟨(R u128 Z2902 128),(R Z7393 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u70 (R u68 Z361 68) 70),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u70 (R u68 Z361 68) 70),(R u70 (R u68 Z361 68) 70)⟩,⟨(R u90 Z1317 90),Z5573,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2259,Z6578,Z2259,Z2259⟩,⟨Z3072,Z7592,Z3072,Z3072⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4753 u78 78) u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u90 Z1531 90),(R (R Z5648 u32 32) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2608,Z7004,Z2608,Z2608⟩,Z3351⟩,⟨⟨Z935,(R Z4889 u78 78),Z935,Z935⟩,⟨(R u4 Z1838 4),Z5868,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z7198 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1160,Z1160⟩,⟨(R Z2080 u112 112),Z6370,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2930 121),Z7434,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4427 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1340 90),(R (R Z5600 u32 32) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6658 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7648 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z664,(R (R Z4811 u78 78) u91 91),Z664,Z664⟩,⟨(R u1 Z1666 1),(R Z5715 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z7062,Z2663,Z2663⟩,Z3420⟩,⟨⟨(R u4 Z982 4),Z5111,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),(R Z6088 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z7251,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u70 (R u65 Z206 65) 70),Z3877,(R u70 (R u65 Z206 65) 70),(R u70 (R u65 Z206 65) 70)⟩,⟨Z1195,(R (R Z5474 u91 91) u112 112),Z1195,Z1195⟩,⟨Z2138,Z6442,Z2138,Z2138⟩,⟨Z2946,(R Z7457 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z493,(R (R Z4461 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1419 u32 32),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6907,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u128 Z3198 128),Z7713,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1744,(R Z5766 u106 106),Z1744,Z1744⟩,⟨Z2693,(R Z7091 u46 46),Z2693,Z2693⟩,Z3473⟩,⟨⟨Z1023,(R Z5148 u106 106),Z1023,Z1023⟩,⟨(R (R Z1949 u6 6) u46 46),Z6174,(R (R Z1949 u6 6) u46 46),(R (R Z1949 u6 6) u46 46)⟩,⟨(R u53 Z2809 53),(R Z7303 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1101 u6 6),(R (R Z5236 u32 32) u96 96),(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨Z2010,Z6260,Z2010,Z2010⟩,⟨Z2871,Z7353,Z2871,Z2871⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4137 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1234 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u111 Z2228 111),Z6526,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3012 57),(R Z7542 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4636,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7806,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4871 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1816,Z5824,Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R Z7159 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,(R Z5275 u106 106),Z1129,Z1129⟩,⟨Z2050,Z6318,Z2050,Z2050⟩,⟨Z2908,Z7411,Z2908,Z2908⟩⟩,⟨⟨(R u70 (R u68 Z371 68) 70),(R Z4368 u91 91),(R u70 (R u68 Z371 68) 70),(R u70 (R u68 Z371 68) 70)⟩,⟨(R u90 Z1325 90),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2267,(R Z6588 u46 46),Z2267,Z2267⟩,⟨(R Z3078 u64 64),(R Z7601 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4766 u78 78),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2622,(R Z7027 u46 46),Z2622,Z2622⟩,Z3357⟩,⟨⟨Z950,(R Z4895 u78 78),Z950,Z950⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R Z7223 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1166,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1166,Z1166⟩,⟨(R u57 Z2086 57),(R Z6386 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z7438,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4437 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R (R Z5604 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2325 111),(R Z6674 u46 46),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7656 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4819 u78 78) u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1694 65),(R Z5736 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z7069,Z2668,Z2668⟩,Z3427⟩,⟨⟨(R u4 Z989 4),(R (R Z5118 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z6118,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2781 117),Z7260,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3881,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1205,(R Z5484 u91 91),Z1205,Z1205⟩,⟨(R Z2158 u46 46),Z6460,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7464 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z517,(R (R Z4468 u32 32) u96 96),Z517,Z517⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5620 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 Z2444 111),Z6920,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3211,Z7735,Z3211,Z3211⟩⟩,⟨⟨Z758,(R Z4844 u78 78),Z758,Z758⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z5773 u106 106) u112 112),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2701,Z7108,Z2701,Z2701⟩,Z3491⟩,⟨⟨Z1044,(R Z5165 u112 112),Z1044,Z1044⟩,⟨(R u70 Z1957 70),Z6194,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u53 Z2819 53),(R Z7316 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1108 70),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u111 Z2018 111),Z6274,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2883 u64 64),(R Z7358 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z330,(R (R Z4203 u32 32) u96 96),Z330,Z330⟩,⟨(R u57 Z1254 57),(R (R Z5520 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,Z6542,Z2239,Z2239⟩,⟨(R u121 Z3026 121),(R Z7574 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4657 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R (R Z5640 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2580,(R Z6978 u46 46),Z2580,Z2580⟩,⟨(R u128 (R (R Z3316 u96 96) u112 112) 128),(R Z7819 u46 46),(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u90 Z892 90),(R Z4877 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1825 4),(R Z5839 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7183,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,(R Z5296 u112 112),Z1137,Z1137⟩,⟨Z2056,Z6330,Z2056,Z2056⟩,⟨(R u57 Z2918 57),Z7418,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4377,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1330 90),(R (R Z5592 u32 32) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6610,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 Z3089 128),(R Z7628 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u79 Z640 79),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1568,(R Z5669 u106 106),Z1568,Z1568⟩,⟨Z2639,Z7047,Z2639,Z2639⟩,Z3386⟩,⟨⟨(R Z967 u91 91),(R Z4902 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),Z6058,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7231,Z2753,Z2753⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R (R Z5447 u91 91) u112 112),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z7446,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,(R (R Z4445 u32 32) u96 96),Z436,Z436⟩,⟨Z1355,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1355,Z1355⟩,⟨Z2346,Z6886,Z2346,Z2346⟩,⟨Z3158,(R Z7683 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1706,(R (R Z5754 u106 106) u112 112),Z1706,Z1706⟩,⟨Z2672,Z7076,Z2672,Z2672⟩,Z3445⟩,⟨⟨(R u68 Z1004 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z6138,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R Z7279 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u70 Z264 70),Z3885,(R u70 Z264 70),(R u70 Z264 70)⟩,⟨Z1209,(R Z5494 u91 91),Z1209,Z1209⟩,⟨Z2189,(R Z6478 u46 46),Z2189,Z2189⟩,⟨(R u121 Z2974 121),(R Z7470 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4536,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1455,(R (R Z5624 u32 32) u96 96),Z1455,Z1455⟩,⟨(R (R u111 Z2448 111) u112 112),Z6927,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7754,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4851 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1782,(R Z5778 u106 106),Z1782,Z1782⟩,⟨Z2710,(R Z7114 u46 46),Z2710,Z2710⟩,Z3498⟩,⟨⟨(R u117 Z1059 117),Z5179,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u70 Z1965 70),Z6210,(R u70 Z1965 70),(R u70 Z1965 70)⟩,⟨(R u117 Z2833 117),Z7327,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R Z5244 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2026,Z6294,Z2026,Z2026⟩,⟨(R u128 Z2894 128),(R Z7366 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4252,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5547 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,(R Z6554 u46 46),Z2247,Z2247⟩,⟨(R u121 Z3037 121),(R Z7584 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z595,Z4676,Z595,Z595⟩,⟨Z1510,(R (R Z5644 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2584,Z6995,Z2584,Z2584⟩,⟨Z3331,Z7835,Z3331,Z3331⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4884 u78 78) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1833 4),(R Z5852 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z7191,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3829,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1155,(R Z5427 u91 91),Z1155,Z1155⟩,⟨Z2068,Z6350,Z2068,Z2068⟩,⟨(R u57 Z2926 57),Z7425,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4400,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1336 90),(R (R Z5596 u32 32) u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6634,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u128 Z3096 128),Z7641,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1595 79),Z5695,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2658,Z7056,Z2658,Z2658⟩,Z3413⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z7243,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3641⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1181,(R (R Z5464 u91 91) u106 106),Z1181,Z1181⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7451,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4453 u32 32) u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1394,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6897 u46 46),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7693 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,(R Z5758 u106 106),Z1734,Z1734⟩,⟨Z2689,Z7083,Z2689,Z2689⟩,Z3469⟩,⟨⟨(R u68 Z1012 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,(R Z6154 u46 46),Z1924,Z1924⟩,⟨(R u117 Z2789 117),Z7296,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u70 (R Z277 u66 66) 70),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u70 (R Z277 u66 66) 70),(R u70 (R Z277 u66 66) 70)⟩,⟨Z1218,(R Z5506 u91 91),Z1218,Z1218⟩,⟨Z2213,Z6498,Z2213,Z2213⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7477,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4563 u106 106) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,(R (R Z5628 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6935,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u128 (R u111 Z3245 111) 128),(R Z7764 u46 46),(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨Z811,(R (R (R Z4861 u78 78) u106 106) u112 112),Z811,Z811⟩,⟨Z1793,(R Z5783 u106 106),Z1793,Z1793⟩,⟨Z2716,(R Z7124 u46 46),Z2716,Z2716⟩,Z3517⟩,⟨⟨(R u117 Z1067 117),(R Z5211 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u70 Z1970 70),Z6226,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u117 Z2843 117),Z7337,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32032 ok32032)
