import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s34991 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 8560226081394077073430) (lf 155653)) (node (lf 127005338443943) (lf 1135033558256893957) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 981886981401952314) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022439174357893188) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624270987) (lf 3424633) (lf 936836688792485920) (lf 13624270987)) (node (lf 1062946280693858444) (lf 8855401020266358947884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206735) (lf 1080981566367072342) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 7010555458514021908492) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 8560289150480558047288) (lf 810731505810817156)) (node (lf 99517816152213) (lf 963865985822670894) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1022421578413490188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 7969786151448175050766) (lf 8121131109) (lf 8121131109))) (node (node (lf 499725) (lf 1008923973335646294) (lf 499725) (lf 499725)) (node (lf 8523341879) (lf 9298239976024551850036) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621479630) (lf 124804905009178) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 139654890127584) (lf 7969822183543728963604) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1597587) (lf 3178833) (lf 747682204565684250) (lf 1597587)) (node (lf 7046897705) (lf 138546787581959) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 9371981919621785370682) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 6124958620587021942796) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 8191327234213792120864) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 8855464070661142249516) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 1080983765390327898) (lf 1761491) (lf 1761491)) (node (lf 17114718383) (lf 5903624714399380570126) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 102263507337270) (lf 7969930297422576746566) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 1026916380605972526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376087627) (lf 1022413881966198798) (lf 6376087627) (lf 6376087627)) (node (lf 8523800679) (lf 8560145012202737745934) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375563279) (lf 1080983766396960858) (lf 6375563279) (lf 6375563279)) (node (lf 104465954111648) (lf 1080977167783411766) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025113761) (lf 1022418281220735008) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178773) (lf 693636810013884438) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3473755) (lf 7969849208440028119066) (lf 1171591)) (node (lf 3154468875) (lf 9297942734051098345516) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 8412697195586731589710) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 1035922479140667397) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 8043591159733843034158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134154915823812) (lf 9298240000213807661152) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175145137) (lf 7674521152677973508110) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269787) (lf 138547525812278) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1135006070465806388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034767) (lf 1022407285298987028) (lf 53332690034767) (lf 53332690034767)) (node (lf 1040507) (lf 8191029990041315360788) (lf 1040507) (lf 1040507))) (node (node (lf 1335331) (lf 1035951068523839584) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 1026943867054456886) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280612) (lf 1022421580024102948) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522847) (lf 8560009908611962896406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646725) (lf 3391851) (lf 8560036935707285307424) (lf 1646725)) (node (lf 33538393350157) (lf 1080958476085542956) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439694991) (lf 8412697199984778100822) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584194605) (lf 8559982881516640485388) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 882802288551755824) (lf 10134659219)) (node (lf 3959873587) (lf 8043618181331607306286) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 1135033558257041510) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056437) (lf 6493974567954688507918) (lf 2056437) (lf 2056437))) (node (node (lf 270363) (lf 1008919575154917454) (lf 270363) (lf 270363)) (node (lf 4094124077) (lf 9298140896832749518900) (lf 4094124077) (lf 4094124077)) (node (lf 6376054863) (lf 82470016352278) (lf 6376054863) (lf 6376054863)) (node (lf 17114783983) (lf 7010483405318030360596) (lf 17114783983) (lf 17114783983))) (node (node (lf 99517413531813) (lf 1035953267681312868) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093574) (lf 138546787582006) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 124806918275128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 7969822184643240591382) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 6051252716781923729434) (lf 1138821)) (node (lf 1035923583082487942) (lf 1144040758115811430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 8486511182484352008250) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 1022439174492110918) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3219847) (lf 7305766425083811184672) (lf 1155085)) (node (lf 34637904994319) (lf 8265123224305089069100) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 1144031961552978006) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 828739301277106188) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 981883683739484212) (lf 1044939574134423612) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 8412697177994545545262) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426882073) (lf 1022439170599796748) (lf 66526426882073) (lf 66526426882073)) (node (lf 7852564533) (lf 7010591488410552565774) (lf 7852564533) (lf 7852564533))) (node (node (lf 4228128795) (lf 117656804851798) (lf 4228128795) (lf 4228128795)) (node (lf 17114325167) (lf 9372080995515052818484) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 1022424877887946778) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 972858889278554132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3408215) (lf 7010555466210603302938) (lf 172037)) (node (lf 15637749927) (lf 139646433427463) (lf 15637749927) (lf 15637749927)) (node (lf 14027415693) (lf 1135009369001230394) (lf 14027415693) (lf 14027415693)) (node (lf 909421) (lf 8190993956846249820172) (lf 909421) (lf 909421))) (node (node (lf 927820697673220230) (lf 126452897726469) (lf 792723698397610020) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 9298194935630231552044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1144034160576233562) (lf 14698602707) (lf 14698602707)) (node (lf 62129722499121) (lf 666610814203101198) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5973155865) (lf 119855693643830) (lf 8191327260602071187536) (lf 5973155865)) (node (lf 31339772813337) (lf 9371981913024715604014) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245001371) (lf 1022424877082640398) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798647) (lf 8560226076996030562318) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858199) (lf 1135026961187028997) (lf 6375858199) (lf 6375858199)) (node (lf 13624729795) (lf 1008923970718318646) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 1130507970812559392) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 7969687076654419230742) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3514795) (lf 8191291202118238208026) (lf 335889)) (node (lf 11611234467) (lf 7600869300864496861228) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 9371927887421373104206) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 6789077436038792790028) (lf 2056431) (lf 2056431))) (node (node (lf 10805715087) (lf 1080958476085460999) (lf 8560118003799113007142) (lf 10805715087)) (node (lf 11879702697) (lf 9297969756748374245422) (lf 11879702697) (lf 11879702697)) (node (lf 134154513055892) (lf 9372081019704308629600) (lf 134154513055892) (lf 134154513055892)) (node (lf 974965) (lf 5903651735997144842254) (lf 974965) (lf 974965))) (node (node (lf 6107389979) (lf 981886982408585274) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124557991190806554) (lf 8264979113515059462196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 1022421578950361108) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089211) (lf 693635710502256660) (lf 2089211) (lf 2089211))) (node (node (lf 12013838499) (lf 123154228772960) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1135030259721961526) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 1022418281623388198) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260709) (lf 7010510428015306260502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384601) (lf 3375473) (lf 7674638256163890004000) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 7600896322462261133356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 9298140915524447191126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 7305631306099873546252) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 1008901983103090734) (lf 999895880608219184) (lf 10403111059)) (node (lf 12550824099) (lf 837765196256067630) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1144046255204139120) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 7305631307199385174030) (lf 2056439) (lf 2056439))) (node (node (lf 4093861901) (lf 1035941170838618117) (lf 4093861901) (lf 4093861901)) (node (lf 68723570810925) (lf 9298167918430513791028) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195727) (lf 1022425977131155478) (lf 123710025195727) (lf 123710025195727)) (node (lf 17114587327) (lf 8191075026037589147668) (lf 17114587327) (lf 17114587327))) (node (node (lf 8412526037914533249156) (lf 125353386246244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 8486430117691059191866) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 138001460478012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408183) (lf 936831191234347030) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 720660606801412122) (lf 1138823)) (node (lf 3288670247) (lf 131950456012912) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 9371954898024021098554) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 1130525566220091472) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11610988683) (lf 3441021) (lf 8560145022098342395936) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 9298140892434703007788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174948497) (lf 1008926171352268890) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 936825693676208140) (lf 16175194343) (lf 16175194343))) (node (node (lf 117657945956486) (lf 1035926879268028468) (lf 1044949469739221052) (lf 117657945956486)) (node (lf 1098977826827436180) (lf 9371927869829187059758) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449987383320) (lf 1022399588314824718) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007269) (lf 855761998687207438) (lf 2007269) (lf 2007269))) (node (node (lf 6375612439) (lf 1144031962157006934) (lf 6375612439) (lf 6375612439)) (node (lf 12819308705) (lf 1026922976333217846) (lf 12819308705) (lf 12819308705)) (node (lf 6510288977) (lf 1022435873004388378) (lf 6510288977) (lf 6510288977)) (node (lf 3211529) (lf 7969849205141493235732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3178841) (lf 7010591495007622332442) (lf 1220741)) (node (lf 12416589993) (lf 1144052852273938439) (lf 12416589993) (lf 12416589993)) (node (lf 15906513037) (lf 8265105228598277226574) (lf 15906513037) (lf 15906513037)) (node (lf 909387) (lf 6493920523659648335884) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 94566925910060) (lf 828752495416639524) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9372026947921477763116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1026943868396666976) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510795824) (lf 5682272792713718054926) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 125353251864630) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 1135002771931463726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 1022435872199081998) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16577781975) (lf 5682272796012252938260) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613844475918) (lf 1144034160575987717) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1459205866317692932) (lf 117655797940278) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 843875) (lf 1022431475360464928) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 6493974572352735019030) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 738678303845810208) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 810742498980167724) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945547) (lf 9371954909019137376334) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 8191029985643268849676) (lf 1859755) (lf 1859755))) (node (node (lf 11879456909) (lf 1135001673023848492) (lf 7674701309857208188966) (lf 11879456909)) (node (lf 132503030833321) (lf 981880382318624814) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 1080989262948466788) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 693632411967373326) (lf 974947) (lf 974947))) (node (node (lf 119857170497674) (lf 1080966174076698682) (lf 119857170497674) (lf 119857170497674)) (node (lf 1126004372998078634) (lf 9371783757939645825076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523620447) (lf 1022439171136667668) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347516) (lf 7969687075554907602964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 1135030260326170720) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 125352379449398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229124) (lf 1044959919260631078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 792716001816215574) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3482023) (lf 828750296393383968) (lf 1138699)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 1008923972329013334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 8560009903114404757516) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 95666438078510) (lf 8191210149419573297200) (lf 14161240211)) (node (lf 33538930286613) (lf 8043708253324154880046) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068487) (lf 1022398488668962828) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056403) (lf 8560009904213916385294) (lf 2056403) (lf 2056403))) (node (node (lf 4093911061) (lf 113258758340686) (lf 4093911061) (lf 4093911061)) (node (lf 34638576148527) (lf 1026919679140855860) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862863) (lf 1022439171270885398) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833121) (lf 6494001592850987663380) (lf 17114833121) (lf 17114833121))) (node (node (lf 30239724216359) (lf 1144039658134208517) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 8043744288718243676218) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 138003608223804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277113) (lf 7674701301061115166742) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 7969714100451206758426) (lf 1204363)) (node (lf 3825541157) (lf 1144046255204073479) (lf 3825541157) (lf 3825541157)) (node (lf 1794251) (lf 9371972912422530613306) (lf 1794251) (lf 1794251)) (node (lf 132506789404901) (lf 1044959922616074328) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3154255887) (lf 3383707) (lf 8560181050895361425440) (lf 3154255887)) (node (lf 97318524510351) (lf 8855446056262632734764) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151171) (lf 9298185953719744233562) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 8191210129628363997196) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 7969930293024530235454) (lf 2214797335)) (node (lf 31339772698647) (lf 1008901982096457774) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 1022405085873045518) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 1044913185855340558) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127759) (lf 1026940570868416602) (lf 1812127759) (lf 1812127759)) (node (lf 12416589985) (lf 1144016568389681206) (lf 12416589985) (lf 12416589985)) (node (lf 123710025179345) (lf 1044959918455324698) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326217) (lf 5903651740395191353366) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3293529) (lf 972862187813437466) (lf 122887)) (node (lf 3154485291) (lf 8043564137036567134252) (lf 3154485291) (lf 3154485291)) (node (lf 1062963874826322060) (lf 963883578008715342) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 614443) (lf 7305577262904345001996) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 1008900883457245228) (lf 999889283538452516) (lf 5435957263)) (node (lf 62125695688721) (lf 810743594062610478) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443449541) (lf 1035951067651424352) (lf 16443449541) (lf 16443449541)) (node (lf 16175177961) (lf 6789077437138304417806) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416458905) (lf 131950455947318) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1008905279020384308) (lf 12416622745) (lf 12416622745)) (node (lf 1024091) (lf 1022399588717477908) (lf 1024091) (lf 1024091)) (node (lf 13872496543863466164312) (lf 675621311992741908) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 794657) (lf 1026943867054456837) (lf 794657) (lf 794657)) (node (lf 1614019) (lf 1080983764853276726) (lf 1614019) (lf 1614019)) (node (lf 1859747) (lf 1044959918857977888) (lf 1859747) (lf 1859747)) (node (lf 3359007) (lf 7305631311597431685142) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646727) (lf 3424615) (lf 7010510433512864399392) (lf 1646727)) (node (lf 6862972516324592599178) (lf 963864884029079596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131406606508239) (lf 9372026966613175435342) (lf 131406606508239) (lf 131406606508239)) (node (lf 9224444023323630321834) (lf 693631312455745548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 7231952435987167510576) (lf 14027202705)) (node (lf 16174686353) (lf 1135002771930923054) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 1144039658134372452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811059) (lf 7969687072256372719630) (lf 811059) (lf 811059))) (node (node (lf 981886983751221386) (lf 963883579015348302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 9298122882434240004148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1022405086409916438) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 6125039689778361270292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517145063587) (lf 1144037459580928096) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023109831) (lf 1144040757645852726) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1022425978875985968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 8191147084731138834454) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476770955) (lf 3539315) (lf 7969822190140798730272) (lf 11476770955)) (node (lf 1062946280693907620) (lf 9298086849239174463532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 8191093036038052151308) (lf 1941677) (lf 1941677))) (node (node (lf 99516071190675) (lf 1135002772669693998) (lf 855785088431390776) (lf 99516071190675)) (node (lf 93091568007182266614972436) (lf 8043744282121173909550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 1022407284762116108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 8191102044336818536462) (lf 1728691) (lf 1728691))) (node (node (lf 499745) (lf 1144027564110495822) (lf 499745) (lf 499745)) (node (lf 69823216705583) (lf 1035926878395613236) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579599) (lf 1130491477735243802) (lf 140202699579599) (lf 140202699579599)) (node (lf 16980517089) (lf 792714902304587796) (lf 16980517089) (lf 16980517089))) (node (node (lf 88858040197222780681601030) (lf 1080990361923141637) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 9298122885732774887482) (lf 7047159881) (lf 7047159881)) (node (lf 8781695141208057757862) (lf 1130525565012131902) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440955) (lf 8191237156723686408214) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 8191327228716233981974) (lf 548869)) (node (lf 783718705347707014) (lf 1135033558861054054) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 9298140900131284402234) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1044959921273897028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476885643) (lf 3449251) (lf 972865486348320800) (lf 11476885643)) (node (lf 1433647) (lf 963864886311043116) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 9298239994716249522262) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 7969786150348663422988) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 927840488210939956) (lf 936853181466918972) (lf 1237015)) (node (lf 101716973625493) (lf 9298122879135705120814) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 8191147080333092323342) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020867438598586380) (lf 1026938371845161046) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 8523341871) (lf 9372026952319524274228) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621446862) (lf 137999044542490) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3244369) (lf 7010510430214329516058) (lf 1597603)) (node (lf 11342766245) (lf 138547525812344) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1080966173204283450) (lf 14698504387) (lf 14698504387)) (node (lf 1049465172316979368) (lf 639588116927201292) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113811198713999) (lf 3539327) (lf 8560262115688654241824) (lf 113811198713999)) (node (lf 105015105872015) (lf 1026915281094344748) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 9298239996915272777818) (lf 1794259) (lf 1794259)) (node (lf 16040714415) (lf 6124985643284297842702) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 113258623778870) (lf 8560226107782356140102) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 9298185929530488422446) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376087579) (lf 1022418280012775438) (lf 6376087579) (lf 6376087579)) (node (lf 8523800663) (lf 8560181040999756775438) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858203) (lf 119854821228549) (lf 6375858203) (lf 6375858203)) (node (lf 4765294659) (lf 113257751363638) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 124805307662368) (lf 15101321377) (lf 15101321377)) (node (lf 3195157) (lf 7010456384819777716246) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3490139) (lf 8191210137324945391642) (lf 1237127)) (node (lf 3959775267) (lf 9371729710346070769708) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784583) (lf 8855419053356566134862) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 5682272791614206427148) (lf 1941707) (lf 1941707))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 828753594928267302) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 8264952088618760306734) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118761350267028) (lf 9372026976508780085344) (lf 118761350267028) (lf 118761350267028)) (node (lf 132506789224625) (lf 7969669057857863204878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 483355) (lf 139646903238710) (lf 483355) (lf 483355)) (node (lf 94905178124558541550665754) (lf 1144013269854765108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 1022408384810631188) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007707) (lf 5903651739295679725588) (lf 1007707) (lf 1007707))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 1876165) (lf 1035951066443415606) (lf 1876165) (lf 1876165)) (node (lf 107598382910851810972958756) (lf 1022431475628900388) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178789) (lf 738672806287671318) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3457387) (lf 6789194540624220913696) (lf 1253521)) (node (lf 33538124849165) (lf 94566053494828) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439662223) (lf 8486484176279750525014) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 6493974566855176880140) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 963865986695086126) (lf 891809487940714544) (lf 10403094675)) (node (lf 12550840499) (lf 8264979110216524578862) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1144040757646000230) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007267) (lf 6789122473134578204686) (lf 2007267) (lf 2007267))) (node (node (lf 1812111373) (lf 1008919575289135182) (lf 1812111373) (lf 1812111373)) (node (lf 68723570860077) (lf 9371927873127721943092) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 124804636573718) (lf 8523604055) (lf 8523604055)) (node (lf 17114783967) (lf 7305631310497920057364) (lf 17114783967) (lf 17114783967))) (node (node (lf 125906229502117) (lf 1080989263820882020) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 139646433427510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 1022431476971077688) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 8191183113528157863958) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 6125039693076896153626) (lf 1204357)) (node (lf 1035923583015338118) (lf 1144040757645852679) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 8855446063959214129210) (lf 15638077641) (lf 15638077641)) (node (lf 66527500754985) (lf 1044959921408114758) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 7674701306558673305632) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 8412697176895033917484) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948553) (lf 9372081014206750490710) (lf 16174948553) (lf 16174948553)) (node (lf 8523735119) (lf 7231952416195958210572) (lf 8523735119) (lf 8523735119))) (node (node (lf 83573018345606) (lf 1008905281503756340) (lf 1044943972181000252) (lf 83573018345606)) (node (lf 1098979476296319140) (lf 8855419035764380090414) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691792317210438467608) (lf 1130525561656688652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549861) (lf 7674674275065304383502) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375612443) (lf 1135024762768031830) (lf 6375612443) (lf 6375612443)) (node (lf 140200551866543) (lf 927843783054671926) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 1022425977399590938) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 999880487445430292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3424599) (lf 7969786158045244817434) (lf 303109)) (node (lf 11879653541) (lf 139647037456504) (lf 11879653541) (lf 11879653541)) (node (lf 13624713357) (lf 1144016568390189114) (lf 13624713357) (lf 13624713357)) (node (lf 893003) (lf 5682263784414951669772) (lf 893003) (lf 893003))) (node (node (lf 7600842263877932630150) (lf 131950455947269) (lf 7969786163542802956324) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 9371981911925203976236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 9372081016405773746266) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 7010429358823966933006) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 123151745204229) (lf 8560262142076933308496) (lf 10268893333)) (node (lf 66524279136309) (lf 1080959576134516782) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868874) (lf 1022425976594284558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 7986667575) (lf 8191327224318187470862) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858191) (lf 1135026961791287386) (lf 6375858191) (lf 6375858191)) (node (lf 14161600707) (lf 1026938369496236086) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1022424878290599968) (lf 15101206689) (lf 15101206689)) (node (lf 3326229) (lf 8191048005539336503318) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3375461) (lf 8191327230915257237530) (lf 598033)) (node (lf 12550774955) (lf 8043591158634331406380) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 8855446074954330406990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 675616913946230796) (lf 1958091) (lf 1958091))) (node (node (lf 11879456911) (lf 94566926450732) (lf 855775192826740774) (lf 11879456911)) (node (lf 11879702673) (lf 9371756733043346669614) (lf 11879702673) (lf 11879702673)) (node (lf 134154915709076) (lf 1035953266674679908) (lf 134154915709076) (lf 134154915709076)) (node (lf 958563) (lf 6125012664882062114830) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 1008908580038639674) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 8486340042399976734772) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338135) (lf 1022424877485293588) (lf 6510338135) (lf 6510338135)) (node (lf 2056411) (lf 7010456383720266088468) (lf 2056411) (lf 2056411))) (node (node (lf 11476983971) (lf 123153356161031) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1144037459110920246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 124805710315558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 7305658333195195957270) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3408241) (lf 7969786161343779700768) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 8264979109117012951084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 9371927891819419615318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974509) (lf 7674566187574735667212) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 1026916381478387758) (lf 1044931877553012784) (lf 12013723795)) (node (lf 12550824083) (lf 9297996778346138517550) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 9372081028500401651824) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7674566188674247294990) (lf 2023651) (lf 2023651))) (node (node (lf 221197) (lf 1035941172919189582) (lf 221197) (lf 221197)) (node (lf 8389107765) (lf 9371954894725486215220) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 1022431474689376278) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204310388927) (lf 8560009907512451268628) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8412526040113556504708) (lf 1135032458745249797) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 8855364999165921312826) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 124807857881148) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424567) (lf 972859988790181910) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 7010483408616565243930) (lf 1204359)) (node (lf 3825541159) (lf 1135039056419192944) (lf 3825541159) (lf 3825541159)) (node (lf 6107521091) (lf 8486529196882861523002) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 1044959922079203408) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11611021453) (lf 3473789) (lf 7674737335355692335136) (lf 11611021453)) (node (lf 91277957943850287122137102) (lf 9371927868729675431980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8855446076609906933904) (lf 9298167939321234718810) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114734831) (lf 972854491232043020) (lf 17114734831) (lf 17114734831))) (node (node (lf 117657878806662) (lf 1080962875541815348) (lf 999917870841004092) (lf 117657878806662)) (node (lf 1098979476296204436) (lf 8412724199592309817390) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101272279) (lf 1130485979371716622) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 936826793187835918) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128783) (lf 1008926172224684122) (lf 4228128783) (lf 4228128783)) (node (lf 1564857) (lf 1080966172666970166) (lf 1564857) (lf 1564857)) (node (lf 6510288929) (lf 1130522264061280282) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 8191210134026410508308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3211609) (lf 8191183115727181119514) (lf 1351813)) (node (lf 15637815465) (lf 1144052852877934716) (lf 15637815465) (lf 15637815465)) (node (lf 15906414733) (lf 8412679181188222074958) (lf 15906414733) (lf 15906414733)) (node (lf 909355) (lf 6789068428839538032652) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 837764097616855084) (lf 7231952429390097743908) (lf 1140973581)) (node (lf 1450033) (lf 1135001672419835948) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 9298185957018279116896) (lf 14564352197) (lf 14564352197)) (node (lf 16175194345) (lf 5903633721598635327502) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805780629) (lf 125353386082358) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 1144009971320422446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 1022439170734014478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139654554501334) (lf 5903633724897170210836) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10551960982613441822734) (lf 1144034161046044762) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 11953940559313576148996) (lf 1135024762163740726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 1130517866417356832) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 6789122477532624715798) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187975) (lf 3539301) (lf 6494001599448057430048) (lf 1187975)) (node (lf 11745452171) (lf 9297969755648862617644) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 8855464089352839921742) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 5903651734897633214476) (lf 2056395) (lf 2056395))) (node (node (lf 14026940557) (lf 1135001673158066220) (lf 8191210143922015158310) (lf 14026940557)) (node (lf 11879686289) (lf 1008901980485500974) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 9298240002412830916708) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 7010456380421731205134) (lf 974931) (lf 974931))) (node (node (lf 119859250946194) (lf 102263507845178) (lf 119859250946194) (lf 119859250946194)) (node (lf 1126004372998078618) (lf 927840487338524724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 1130525562193559572) (lf 52232909938767) (lf 52232909938767)) (node (lf 139105000128748) (lf 8191048004439824875540) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 55528894341157) (lf 1135030259721961479) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 1135032458745249846) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 124806381404208) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375405) (lf 7010555464011580047382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 7010591498306157215776) (lf 1006739467)) (node (lf 130304007577741) (lf 7896134299634698403884) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 6789140486433576091660) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1135002771930857477) (lf 8560145030894435418160) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 8412643134799017001006) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1022399588180606988) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 738668408241160206) (lf 2056371) (lf 2056371))) (node (node (lf 270357) (lf 1135020364721520718) (lf 270357) (lf 270357)) (node (lf 4228341815) (lf 9298185932829023305780) (lf 4228341815) (lf 4228341815)) (node (lf 122610245099727) (lf 1130525562327777302) (lf 122610245099727) (lf 122610245099727)) (node (lf 2089213) (lf 6789149498030877360148) (lf 2089213) (lf 2089213))) (node (node (lf 56628540153895) (lf 1144039658604183652) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 135805189808295) (lf 127558583386172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309881) (lf 7969849206241004863510) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 8191075029336124031002) (lf 1335435)) (node (lf 7046766629) (lf 1144046255808168048) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 8855473085556978401338) (lf 1663115) (lf 1663115)) (node (lf 132506789404841) (lf 1044959923018727518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301739535) (lf 3408255) (lf 7969930276531855818784) (lf 5301739535)) (node (lf 105015240155303) (lf 1008900882584829996) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151123) (lf 9371972930014716657754) (lf 5839151123) (lf 5839151123)) (node (lf 16040911055) (lf 8191327223218675843084) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 1144013269854748677) (lf 8191291221909447508030) (lf 3825410071)) (node (lf 34638307581975) (lf 9298167915131978907694) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 1130491476929937422) (lf 15101272217) (lf 15101272217)) (node (lf 8121147495) (lf 7674701296663068655630) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228079639) (lf 1035947767908483077) (lf 4228079639) (lf 4228079639)) (node (lf 1515697) (lf 981897974504865846) (lf 1515697) (lf 1515697)) (node (lf 15101321433) (lf 1022407286104293408) (lf 15101321433) (lf 15101321433)) (node (lf 3244301) (lf 6125012669280108625942) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3342681) (lf 999883785980313626) (lf 188423)) (node (lf 3959791659) (lf 8264925065921484406828) (lf 3959791659) (lf 3959791659)) (node (lf 129756332376204) (lf 9298122896727891165262) (lf 129756332376204) (lf 129756332376204)) (node (lf 109412288176133264657432618) (lf 7674512144379207122956) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 62125695672361) (lf 6862999539014284247086) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564237461) (lf 9298194964217533874272) (lf 14564237461) (lf 14564237461)) (node (lf 16175177937) (lf 675618013457858574) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563942553) (lf 8053506053) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 1026919677798301748) (lf 101716906541208) (lf 101716906541208)) (node (lf 1024097) (lf 1022401787740766228) (lf 1024097) (lf 1024097)) (node (lf 13872496543863466164280) (lf 7010438369321756573716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830169) (lf 1026943869269082208) (lf 6509830169) (lf 6509830169)) (node (lf 15369543875) (lf 119854821228598) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 1022408385884373028) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 7674566193072293806102) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187973) (lf 3457383) (lf 7674593220167616217120) (lf 1187973)) (node (lf 1417261) (lf 981879282806997036) (lf 1417261) (lf 1417261)) (node (lf 122609573945487) (lf 1135020364117508174) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 7010456379322219577356) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 95661135872005) (lf 7674674293757002055728) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 1144009971319881774) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038389123694614) (lf 9372081021903331885156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 8191048001141289992206) (lf 679987) (lf 679987))) (node (node (lf 2214813717) (lf 981897977390645326) (lf 2214813717) (lf 2214813717)) (node (lf 33539064504365) (lf 8265123228703135580212) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087631) (lf 1130491477466808342) (lf 6376087631) (lf 6376087631)) (node (lf 14093884496544902398014) (lf 6493974571253223391252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499043) (lf 1144037459715145824) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 131949449314358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1022431476434206768) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 828744798835245078) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 8191183119025716002848) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8043744281021662281772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502259728) (lf 1026938370838528086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1957999) (lf 7010510422517748121612) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 1144009971790233646) (lf 1044936275599523896) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 8265105211006091182126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 1022408384273760268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 792711603769704462) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093812749) (lf 981902375437156438) (lf 4093812749) (lf 4093812749)) (node (lf 8523341883) (lf 9298194940028278063156) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194702) (lf 1022407285701640218) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2072817) (lf 7010555462912068419604) (lf 2072817) (lf 2072817))) (node (node (lf 88859811084653856798556166) (lf 1080990363332509798) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 8265123232001670463546) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 1044959920871243838) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 8191246163922941165590) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548875) (lf 3178821) (lf 8560262110191096102934) (lf 548875)) (node (lf 8486285992611741450374) (lf 1135033558995271782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9371927876426256826426) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1022431477910601798) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624369291) (lf 3473785) (lf 999887084515196960) (lf 13624369291)) (node (lf 34637904994343) (lf 9298122878036193493036) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448465) (lf 9372026971011221946454) (lf 14027448465) (lf 14027448465)) (node (lf 8523735143) (lf 8191147079233580695564) (lf 8523735143) (lf 8523735143))) (node (node (lf 3691175955) (lf 963869285229969460) (lf 972881979022753852) (lf 3691175955)) (node (lf 134702591025317) (lf 9371909855430677545006) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 1022425976460066828) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566565) (lf 8560081961807954444302) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813719) (lf 1080981567239487574) (lf 2214813719) (lf 2214813719)) (node (lf 12819325103) (lf 1135006070466347060) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915530088654) (lf 1022421579353014298) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293443) (lf 855765297222090772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 8191102050933888303130) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 139646433427461) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 9298239979323086733370) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110232232) (lf 7010402336126691033100) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 113811198697611) (lf 113258757996549) (lf 8560289137286418513952) (lf 113811198697611)) (node (lf 131403384938639) (lf 9298185928430976794668) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 9372026973210245202010) (lf 1728707) (lf 1728707)) (node (lf 9372026984762097385646) (lf 6493920524759159963662) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825475609) (lf 113258757996598) (lf 8191327255104513048646) (lf 3825475609)) (node (lf 1515577) (lf 9371972905825460846638) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 124804099702798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800631) (lf 7969930266636251168782) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228046863) (lf 119855693889626) (lf 4228046863) (lf 4228046863)) (node (lf 5570601027) (lf 1135020364117164086) (lf 5570601027) (lf 5570601027)) (node (lf 15101272273) (lf 137999447195680) (lf 15101272273) (lf 15101272273)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3539291) (lf 8191246166121964421146) (lf 1368199)) (node (lf 3959775243) (lf 810742494550982700) (lf 3959775243) (lf 3959775243)) (node (lf 44535523106831) (lf 981897976518230094) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 5903633720499123699724) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 1035922479140667399) (lf 7010591501604692099110) (lf 5436219409)) (node (lf 11879702701) (lf 8412526041208705155118) (lf 11879702701) (lf 11879702701)) (node (lf 134154915823764) (lf 1135030259722158176) (lf 134154915823764) (lf 134154915823764)) (node (lf 16174948529) (lf 8191029986742780477454) (lf 16174948529) (lf 16174948529))) (node (node (lf 745499) (lf 139647037456438) (lf 745499) (lf 745499)) (node (lf 94905178124558541550600218) (lf 7600896326860307644468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338139) (lf 1022418280415428628) (lf 6510338139) (lf 6510338139)) (node (lf 1007675) (lf 6493947549655459119124) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1080987064931844192) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1080987063388209206) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1044959919126413348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 8191093041535610290198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3539307) (lf 792721499374354464) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1135001672419295276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 8855419057754612645974) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693613) (lf 720652910220017676) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 981880385338818606) (lf 936845484885508144) (lf 12013707411)) (node (lf 12148170915) (lf 8412553062806469427246) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 9372081023002843512934) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 720654009731645454) (lf 2007251) (lf 2007251))) (node (node (lf 4093861909) (lf 1026933971449659397) (lf 4093861909) (lf 4093861909)) (node (lf 8389107771) (lf 8486511179185817124916) (lf 8389107771) (lf 8389107771)) (node (lf 8523604047) (lf 1130507970141470742) (lf 8523604047) (lf 8523604047)) (node (lf 17114783935) (lf 7674566191972782178324) (lf 17114783935) (lf 17114783935))) (node (node (lf 6641602578041397330052) (lf 1080989263955099748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1144052852273938486) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 1044959920468590648) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424565) (lf 8560117995003019984918) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 6493974574551758274586) (lf 1335429)) (node (lf 1384489) (lf 1144040758250029158) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1008908579166224442) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642341) (lf 1022435876628267088) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95117487743115) (lf 3391869) (lf 7969849211738563002400) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 8855419034664868462636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16175079633) (lf 8412724223781565628506) (lf 16175079633) (lf 16175079633)) (node (lf 8523735087) (lf 855760899175579660) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 1026919680013271092) (lf 972891874627551292) (lf 963853893275631750)) (node (lf 1098979476296319124) (lf 981880384332185646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900403601495359512) (lf 1044959917515800588) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 8191183109130111352846) (lf 2072821) (lf 2072821))) (node (node (lf 2214780943) (lf 1135024762902249558) (lf 2214780943) (lf 2214780943)) (node (lf 139650796044462) (lf 981886979388424246) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338081) (lf 1022431474957811738) (lf 6510338081) (lf 6510338081)) (node (lf 3383707) (lf 1044916484390223892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3473751) (lf 8191147086930162090010) (lf 565253)) (node (lf 12416524453) (lf 1144052852273938437) (lf 12416524453) (lf 12416524453)) (node (lf 15906513093) (lf 9372080998813587701818) (lf 15906513093) (lf 15906513093)) (node (lf 892971) (lf 5903624713299868942348) (lf 892971) (lf 892971))) (node (node (lf 927837190414786694) (lf 783720902088310828) (lf 8191147092427720228900) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 1080958476622889004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 7674512145478718750734) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 123154228576310) (lf 8560289163674697580624) (lf 10805780631)) (node (lf 66524279136297) (lf 9298239972726016966702) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331868826) (lf 1022431474152505358) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114783975) (lf 8560262105793049591822) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613844508694) (lf 1135026961187028999) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8338874188302428700867) (lf 1035945568885194806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 1022425977802244128) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162391) (lf 8559982887014198624278) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3391845) (lf 8560289133987883630618) (lf 335897)) (node (lf 11611234443) (lf 8264952087519248678956) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 1008919574282502222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 7010438364923710062604) (lf 1958059) (lf 1958059))) (node (node (lf 14026940559) (lf 94566053412871) (lf 999890383050080294) (lf 14026940559)) (node (lf 16174686383) (lf 837765192095285294) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 9298194966416557129828) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 6493947546356924235790) (lf 958547) (lf 958547))) (node (node (lf 120409073868939) (lf 1008908580172857402) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 8855274923874838855732) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 1022425976996937748) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056379) (lf 7305604288900155785236) (lf 2056379) (lf 2056379))) (node (node (lf 12013854883) (lf 123154362990688) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1035953265466703926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 1022421580158320678) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 7674593214670058078230) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646761) (lf 3441009) (lf 8191147090228696973344) (lf 1646761)) (node (lf 97318390292621) (lf 837764096744439852) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297806) (lf 8486511197877514797142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 7969714092754625363980) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1035923578652311557) (lf 7674701315354766327856) (lf 14161207443)) (node (lf 1482805) (lf 9371783754641110941742) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1144052852273938552) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 7969714093854136991758) (lf 2023635) (lf 2023635))) (node (node (lf 499739) (lf 1080977169192976462) (lf 499739) (lf 499739)) (node (lf 8389107757) (lf 8486529193584326639668) (lf 8389107757) (lf 8389107757)) (node (lf 123710025162959) (lf 1130517865746268182) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204310257855) (lf 738671706776043540) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526040113757855876) (lf 1135032459349426276) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 927843785873408058) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 124808529051708) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473719) (lf 999881586957058070) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 7305631313796454940698) (lf 1335431)) (node (lf 7046766631) (lf 1135039056553410672) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 8855464078357723643962) (lf 1695947) (lf 1695947)) (node (lf 108807751456828358694338600) (lf 1022439175700070488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 774698310208405636) (lf 3539325) (lf 7969885240535582031904) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 8412724198492798189612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 999876089398919180) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 98964972961844) (lf 1044957166320730172) (lf 1253401)) (node (lf 34638441930791) (lf 8486511175887282241582) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 1022401787338113038) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 972855590743670798) (lf 2007221) (lf 2007221))) (node (node (lf 6375612431) (lf 1008926172358901850) (lf 6375612431) (lf 6375612431)) (node (lf 1564849) (lf 102262634922038) (lf 1564849) (lf 1564849)) (node (lf 6510223393) (lf 1022439171539320858) (lf 6510223393) (lf 6510223393)) (node (lf 3260681) (lf 8560145015501272629268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3227993) (lf 855768595756974106) (lf 1613957)) (node (lf 15637881001) (lf 783720896786710572) (lf 15637881001) (lf 15637881001)) (node (lf 129756332376260) (lf 8486466157483194499150) (lf 129756332376260) (lf 129756332376260)) (node (lf 811083) (lf 666609714691473420) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 981879285692973100) (lf 855774093315112996) (lf 2214731791)) (node (lf 62125695688749) (lf 1144008871808794668) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564352149) (lf 9371972933313251541088) (lf 14564352149) (lf 14564352149)) (node (lf 16175194321) (lf 6124994650483552600078) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393365) (lf 126450682740741) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389402715) (lf 1130525561790906382) (lf 8389402715) (lf 8389402715)) (node (lf 66528305946681) (lf 6124994653782087483412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270361) (lf 1144034160575987719) (lf 270361) (lf 270361)) (node (lf 1459221259681832964) (lf 1008926169741606966) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 720658407778156566) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3359079) (lf 6789149504627947126816) (lf 1253511)) (node (lf 12550758563) (lf 9371756731943835041836) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 1080977168320561230) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 6493947545257412608012) (lf 2056363) (lf 2056363))) (node (node (lf 11879587985) (lf 1144008872278605868) (lf 7969930279830390702118) (lf 11879587985)) (node (lf 16174686381) (lf 1026916379263418414) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 7305604285601620901902) (lf 974899) (lf 974899))) (node (node (lf 119859250946186) (lf 1135009369605242938) (lf 119859250946186) (lf 119859250946186)) (node (lf 1126004372998013082) (lf 9298086853637220974644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451415) (lf 1022401787874983958) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 8559982885914686996500) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 1135030260460388448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 1144039658134208566) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 138000520937520) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 7674638250666331865110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597722763) (lf 3391859) (lf 7305739403486046912544) (lf 9597722763)) (node (lf 130303739076749) (lf 8412643133699505373228) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 9371954913417183887446) (lf 62127843434569) (lf 62127843434569)) (node (lf 2072813) (lf 738667308729532428) (lf 2072813) (lf 2072813))) (node (node (lf 1220629) (lf 1135002772535476270) (lf 7969930285327948841008) (lf 1220629)) (node (lf 33538661720085) (lf 9298086850338686091310) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 1022401787203895308) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 747675607495917582) (lf 1859795) (lf 1859795))) (node (node (lf 4093911053) (lf 1135020364855738446) (lf 4093911053) (lf 4093911053)) (node (lf 69823216705591) (lf 9371972909123995729972) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 1044959918186889238) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089201) (lf 747678906030800916) (lf 2089201) (lf 2089201))) (node (node (lf 30239724199971) (lf 1144039658134208519) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 1022431477373730878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 8191210135125922136086) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 8560009910810986151962) (lf 1597579)) (node (lf 3825606697) (lf 138546787581957) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1035930176930496570) (lf 13893198019) (lf 13893198019)) (node (lf 1080992019110461640) (lf 5460875833932270125068) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3154239499) (lf 3441023) (lf 8191291205416773091360) (lf 3154239499)) (node (lf 97318524477583) (lf 9298167914032467279916) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 8855473103149164445786) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 5534689832924518449166) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 8191327250706466537534) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 9371954891426951331886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1022407284896333838) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 7969849201842958352398) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375563287) (lf 1035947769988956250) (lf 6375563287) (lf 6375563287)) (node (lf 1515681) (lf 1008919572671742006) (lf 1515681) (lf 1515681)) (node (lf 123710025179297) (lf 1022408385615937568) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 6493947550754970746902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3391835) (lf 1044919782925107226) (lf 319495)) (node (lf 3154468899) (lf 8412499018511429255212) (lf 3154468899) (lf 3154468899)) (node (lf 129755929673868) (lf 9371909873022863589454) (lf 129755929673868) (lf 129755929673868)) (node (lf 1958125) (lf 7969660049559096819724) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 1026915281966759980) (lf 792724797909237798) (lf 3288473613)) (node (lf 62125695672337) (lf 7600869301964008489006) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443449493) (lf 9371981940512506298464) (lf 16443449493) (lf 16443449493)) (node (lf 16175177905) (lf 7010438366023221690382) (lf 16175177905) (lf 16175177905))) (node (node (lf 14564139161) (lf 8926462006) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1080962874132054068) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 7674521155976508391444) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 1135026961187029046) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 1022418281489170468) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440927) (lf 7969714098252183502870) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1253509) (lf 3309929) (lf 7969741125347505913888) (lf 1253509)) (node (lf 33538393350181) (lf 1008900880973873196) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439695047) (lf 9372081009808703979598) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194661) (lf 7674539165976971395084) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 95666437537838) (lf 8560118009296671146032) (lf 1204243)) (node (lf 3691421747) (lf 7600896323561772761134) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 9298240003512342544486) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 8559982882616152113166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214813709) (lf 981897977524863054) (lf 2214813709) (lf 2214813709)) (node (lf 4094124085) (lf 8855419039062914973748) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 1022408384944848918) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544365527102) (lf 6789122476433113088020) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692565667) (lf 1035953265466703877) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 1135039055815114806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1022439173015715888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 7010591492808599076886) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10403045515) (lf 3375481) (lf 8560118000500578123808) (lf 10403045515)) (node (lf 1062946280693907596) (lf 8265105209906579554348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 9298185951520720978006) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 6789194529629104635916) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 1144009971924451374) (lf 7674701319752812838968) (lf 12147925139)) (node (lf 101716973740197) (lf 8412679163596036030510) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022413881831981068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 7010555459613533536270) (lf 2007157) (lf 2007157))) (node (node (lf 172045) (lf 981902375571374166) (lf 172045) (lf 172045)) (node (lf 4228309039) (lf 9371981916323250487348) (lf 4228309039) (lf 4228309039)) (node (lf 1008928926708973774) (lf 1022408385213284378) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2072801) (lf 828743699323617300) (lf 2072801) (lf 2072801))) (node (node (lf 88859811120682653817520134) (lf 126451891093509) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 8486484160886587736122) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 7969930271034297679894) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 8560289131788860375062) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1144040757645852677) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 8412724206189379584058) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642343) (lf 1022435875957178438) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1044923081459990560) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 9371909854331165917228) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 1135024762164019286) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 8560081960708442816524) (lf 7449927759) (lf 7449927759))) (node (node (lf 5838921751) (lf 963869285364187188) (lf 999903577189630012) (lf 5838921751)) (node (lf 134702322458773) (lf 8265123225404600696878) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 1022431474018287628) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389566517) (lf 828740400788733966) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214813711) (lf 1080981567373705302) (lf 2214813711) (lf 2214813711)) (node (lf 17114325179) (lf 1144013269855305780) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1130507970409906202) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 936830091722719252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106501) (lf 3342673) (lf 792718200839471130) (lf 106501)) (node (lf 12416524455) (lf 139646903238776) (lf 12416524455) (lf 12416524455)) (node (lf 14027415749) (lf 9372026955618059157562) (lf 14027415749) (lf 14027415749)) (node (lf 1080992018976014504) (lf 7674485122781442850828) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 783705509597364358) (lf 125353386082309) (lf 6789194542823244169252) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 9371972904725949218860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 1135026961187274842) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 6789068429939049660430) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 117656804573238) (lf 8560262136579375169606) (lf 5972959257)) (node (lf 31339772813353) (lf 9298194936729743179822) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 1022421578547707918) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798679) (lf 8191291195521168441358) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375530511) (lf 119855828107354) (lf 6375530511) (lf 6375530511)) (node (lf 13356277955) (lf 981902372551442486) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 1022421579755667488) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 7674539171474529533974) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7969930273233320935450) (lf 1630343)) (node (lf 11745468587) (lf 6862999537914772619308) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784527) (lf 9298140911126400680014) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 6493929530858903093260) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 1080958477495304236) (lf 7674674288259443916838) (lf 9731956877)) (node (lf 132503030849709) (lf 810743598491795502) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070428668052) (lf 1144037459111116896) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8892402629997261095088) (lf 8559964868217642598414) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6107389979) (lf 981886982274367546) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 8043618184630142189620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001999) (lf 124804502355988) (lf 53332690001999) (lf 53332690001999)) (node (lf 2072827) (lf 6789095454835348815892) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 123153356161029) (lf 11476967587) (lf 11476967587)) (node (lf 56630151012419) (lf 123153356161078) (lf 56630151012419) (lf 56630151012419)) (node (lf 130307766132933) (lf 1022413883576811558) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 747680005542428694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646737) (lf 3285391) (lf 7010555469509138186272) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 1144008871808253996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 981902374564741206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389500973) (lf 7010483400919983849484) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 1008901980485435397) (lf 972874282441343024) (lf 14161191059)) (node (lf 12148170899) (lf 8855274920576303972398) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1135039055815180400) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 7010483402019495477262) (lf 2007219) (lf 2007219))) (node (node (lf 221205) (lf 1026933973798649934) (lf 221205) (lf 221205)) (node (lf 4094074925) (lf 1008905280631341108) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195735) (lf 1022424877619511318) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114718431) (lf 7969714097152671875092) (lf 17114718431) (lf 17114718431))) (node (node (lf 8412490009117514285188) (lf 125353252028516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 8043708259921224646714) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 124807320944700) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 855766396733718550) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 6789122479731647971354) (lf 1597573)) (node (lf 2751782949) (lf 131950321795184) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1022439175163199568) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731940491) (lf 3416479) (lf 8191210140623480274976) (lf 9731940491)) (node (lf 91277957943850287122169894) (lf 981879284820557868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 8855446081551400173658) (lf 15101206673) (lf 15101206673)) (node (lf 7449731119) (lf 891789696731414540) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 1035926877187244037) (lf 999913472794427452) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 9298140893534214635566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 1022398488803180558) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549813) (lf 8560117990604973473806) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228128791) (lf 1144031962022789206) (lf 4228128791) (lf 4228128791)) (node (lf 12819308721) (lf 1008908577555300406) (lf 12819308721) (lf 12819308721)) (node (lf 53332690018385) (lf 1130517866014703642) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 7674701299961603538964) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3539287) (lf 828746997858500634) (lf 1155205)) (node (lf 15637749925) (lf 1144052852743716988) (lf 15637749925) (lf 15637749925)) (node (lf 14027366541) (lf 8043744299713359953998) (lf 14027366541) (lf 14027366541)) (node (lf 909411) (lf 6051198665889813790732) (lf 909411) (lf 909411))) (node (node (lf 927837190347636870) (lf 810742499852582956) (lf 8560081973902582349860) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 9298239971626505338924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 8855464099248444571744) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992432) (lf 8191020979543525720078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 123154362794038) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 9372026949020989390894) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331803290) (lf 1130517865209397262) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114783959) (lf 8560289127390813863950) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960982613844508686) (lf 1135026961925505114) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1613893) (lf 1080981565829988406) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 1130512368859136032) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 6125039690877872898070) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3424613) (lf 6789140497428692369440) (lf 598057)) (node (lf 11745452195) (lf 8855247897879028072492) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300615) (lf 9298167932724164952142) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 7674521151578461880332) (lf 1859787) (lf 1859787))) (node (node (lf 10805715085) (lf 1135001672419213317) (lf 1044926379994873894) (lf 10805715085)) (node (lf 11879686313) (lf 927837185984872494) (lf 11879686313) (lf 11879686313)) (node (lf 52232775721031) (lf 9371981942711529554020) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 6789095451536813932558) (lf 958515) (lf 958515))) (node (node (lf 102264984453258) (lf 1026922978548154426) (lf 102264984453258) (lf 102264984453258)) (node (lf 102816351084699) (lf 9297996781644673400884) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338127) (lf 1022431474555158548) (lf 6510338127) (lf 6510338127)) (node (lf 2072701) (lf 7674539170375017906196) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 1135030259721961477) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1080989262411497526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 1022431475763118118) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227943) (lf 8191102048734865047574) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379454317793767374980) (lf 3457393) (lf 8560081971703559094304) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 9297996777246626889772) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 8855446079352376918102) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 8191075021639542636556) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013756563) (lf 1080959577006932014) (lf 7969849220534656024624) (lf 12013756563)) (node (lf 33538930286629) (lf 7896134300734210031662) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631447) (lf 1022395190134030348) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 8191075022739054264334) (lf 2023603) (lf 2023603))) (node (node (lf 2214764557) (lf 1080977169327194190) (lf 2214764557) (lf 2214764557)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 1022435872735952918) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 8560027921910960783380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1135032459483644004) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9298086856935755857978) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 124809468690492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 1044917583901851670) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 7674566195271317061658) (lf 1597575)) (node (lf 3288670245) (lf 1144046255673950320) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 9298185936127558189114) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 1130525566756962392) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171471) (lf 3359103) (lf 8191246169420499304480) (lf 1171471)) (node (lf 97318524510375) (lf 8486511174787770613804) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 8855464095949909688410) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 1044912086343712780) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 1135006070465789957) (lf 8191246185913173721150) (lf 1677910037)) (node (lf 34638441930775) (lf 8855446057362144362542) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 1130488178395004942) (lf 14564384921) (lf 14564384921)) (node (lf 2023543) (lf 999877188910546958) (lf 2023543) (lf 2023543))) (node (node (lf 6375858209) (lf 1026940570734198874) (lf 6375858209) (lf 6375858209)) (node (lf 1564833) (lf 1135009369000722486) (lf 1564833) (lf 1564833)) (node (lf 53332287299617) (lf 1130525562596212762) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 7969930269934786052116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3277145) (lf 936833390257602586) (lf 1105927)) (node (lf 1400875) (lf 6862972516317008347180) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 8855401038958056620110) (lf 114362766885004) (lf 114362766885004)) (node (lf 811051) (lf 7010429357724455305228) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 1008900880973791237) (lf 972867685371576356) (lf 3288473615)) (node (lf 62125695688745) (lf 9372080991117006307372) (lf 62125695688745) (lf 62125695688745)) (node (lf 14161584277) (lf 8855473106447699329120) (lf 14161584277) (lf 14161584277)) (node (lf 16175194289) (lf 6493929531958414721038) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877013) (lf 131950321729590) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 837768490630168628) (lf 12416622761) (lf 12416622761)) (node (lf 794715) (lf 1044959917650018318) (lf 794715) (lf 794715)) (node (lf 66527500640313) (lf 6789077440436839301140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270353) (lf 1144034161180262490) (lf 270353) (lf 270353)) (node (lf 125907571876035) (lf 1026940568519524406) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859779) (lf 1130525562998865952) (lf 1859779) (lf 1859779)) (node (lf 3391773) (lf 7010483406417541988374) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384583) (lf 3408231) (lf 747685503100567584) (lf 1384583)) (node (lf 12550758539) (lf 837764092583657516) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 9298239990318203011150) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 6789095450437302304780) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 1144008871808172039) (lf 828759092486406192) (lf 14027071633)) (node (lf 16174686377) (lf 95665565122606) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 1135032458745413732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 7674539167076483022862) (lf 811091) (lf 811091))) (node (node (lf 981886983751221386) (lf 963883578881130574) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126002723126591642) (lf 963869284357554228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087639) (lf 1130488178931875862) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544902529118) (lf 6051252713483388846100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 1144037459110920197) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 126451891093558) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1022421580829409328) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 7969786155846221561878) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10403029131) (lf 3424627) (lf 7674674284960909033504) (lf 10403029131)) (node (lf 792728653582860428) (lf 927836089292013612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 8486529212276024311894) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 7969732107153134878732) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 1135002771930857479) (lf 8191291214212866113584) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 9371873826633658515502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1022405085738827788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 7305658328797149446158) (lf 1859763) (lf 1859763))) (node (node (lf 270349) (lf 1144027563976278094) (lf 270349) (lf 270349)) (node (lf 4228341807) (lf 8855473082258443518004) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612367) (lf 1022405086678351898) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089185) (lf 7010510426915794632724) (lf 2089185) (lf 2089185))) (node (node (lf 56628540203047) (lf 1144039658738401380) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 963872582892437562) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 1022439173955239998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391803) (lf 8560145016600784257046) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 738675005310926874) (lf 1335443)) (node (lf 7046832169) (lf 138547391594616) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 9298194943326812946490) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 5903597691702104670220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5301985295) (lf 3473791) (lf 8560226086891635212320) (lf 5301985295)) (node (lf 105015240155279) (lf 9371954890327439704108) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586579) (lf 9371981937213971415130) (lf 6107586579) (lf 6107586579)) (node (lf 17114718415) (lf 5682263785514463297550) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797333) (lf 1144013269854748679) (lf 8560262132181328658494) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 8855464071760653877294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1022408384407977998) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 8191210130727875624974) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228079631) (lf 1035947770123173978) (lf 4228079631) (lf 4228079631)) (node (lf 1450145) (lf 1026933971449659446) (lf 1450145) (lf 1450145)) (node (lf 15101321425) (lf 1022413883174158368) (lf 15101321425) (lf 15101321425)) (node (lf 3244303) (lf 6789095455934860443670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3440987) (lf 7674701303260138422298) (lf 581639)) (node (lf 3959808043) (lf 783720901215895596) (lf 3959808043) (lf 3959808043)) (node (lf 129756332327052) (lf 8265123242996786741326) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941731) (lf 8191020978444014092300) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 1026915279751708679) (lf 8191147093527231856678) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 7896017207143898185774) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443285653) (lf 1080987063925211232) (lf 16443285653) (lf 16443285653)) (node (lf 16175145169) (lf 7305586271203111387150) (lf 16175145169) (lf 16175145169))) (node (node (lf 7969822190145161576596) (lf 138547391594550) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 98964100005940) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 1022405086275698708) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024123) (lf 7969669061156398088212) (lf 1024123) (lf 1024123))) (node (node (lf 123156108083344) (lf 1035951066443415557) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646789) (lf 1144034160575987766) (lf 1646789) (lf 1646789)) (node (lf 107598678076773038304280644) (lf 124805576097828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490079) (lf 8191075027137100775446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384581) (lf 3359083) (lf 8191102054232423186464) (lf 1384581)) (node (lf 26941055082509) (lf 1026915279751790636) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 8265123247394833252438) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389533805) (lf 8191048000041778364428) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 95666571755566) (lf 855780690384879664) (lf 1543675923)) (node (lf 3959857203) (lf 7896044228741662457902) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 9372026979807314968678) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 6125039686479826386958) (lf 2023669) (lf 2023669))) (node (node (lf 4093911067) (lf 1008919572671741957) (lf 4093911067) (lf 4093911067)) (node (lf 68723570860085) (lf 981883682867068980) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 1022413882503069718) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 720657308266528788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229436579) (lf 1035953267547095140) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 1144046255204073526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 7674674279463350894614) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11476787339) (lf 3408249) (lf 855771894291857440) (lf 11476787339)) (node (lf 1062944631225090188) (lf 8412679162496524402732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473473078722576) (lf 9298194958719975735382) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523751535) (lf 792710504258076684) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 98964972421172) (lf 8191210153817619808312) (lf 12147957909)) (node (lf 101716973740181) (lf 8855401021365870575662) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 124803965485068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599349) (lf 7674638246268285353998) (lf 8389599349) (lf 8389599349))) (node (node (lf 499733) (lf 1008923973201428566) (lf 499733) (lf 499733)) (node (lf 69823216672815) (lf 1080962874669400116) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621479638) (lf 1022413882771505178) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1974497) (lf 7010591491709087449108) (lf 1974497) (lf 1974497))) (node (node (lf 88859811120685952419553286) (lf 126452763656294) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 8855419042361449857082) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1022435875822960708) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 8191291199919214952470) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p34991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223c3f1483590f620d23cec8870f394a4e1ba837915b14a461b1835f115d4a3e06b806e933326644cb806ea51b26ec4de806e8f8b1f143c8528ba29a1fa2944c5110f2b01443ca8836a50b4a143c95287906a4a1643d88228f8f21ec3e3528393e627dc0374155827a01ba0a9c1550032054a940c2d905ae01ba93fc23b06c60d1293ec2c724eb1a5c15644cb868a49d42924217842e0752261c4c30dca132a93dc74b0d3e107c3b786ed0a5549e693285310cb212c4257824d0492009293bc2eb05d2482a93ac7ff10062112939c74506ea48ba931c72b24c520ae441882aa4e3200c3ff526f858a0aa2936c2c50559216e438885aa3c71d141ba91e2912f1d14170837306811d6644b87f50e821d6436a8340a4d745d4445522da4061962903c74d07161a8432c8529084a108c9038358a3d316c48f44b3fa45a2cfa934c7210d0a1d5a59fc741167d499e06580a8a40f0ba490352658c9e1bd42985263820e0c8a930c3c90bbd497e37382e909820ee4012525d82c205cc7a5525b878610f292cc48308d5495e20a8434a41b101c03751318e9a44bc1ab913105d20bac90652558f2a0142897c74d0cae095412b912ea4a708bc312525190721fce42387f2a49f125c26b52418a264902926c5ef0c45492e33f875690c7218c31d52498cda487e20f921e911b1d3429686f906b11e1e3c3888c8f1b1e344458750a48f1d34128838506a949161288658a4870f0c21a521da43a20aa920c4a109f548fe37386f9098948f63a6825107161a841a886ef0edd48ee28184c4a40b1df4902475d8e821d7291cc74d04ae05341ab523780ce01ac0df4b3fa45e2cfa91ac68b0eb9459e3a69166a4671a548d55231813e3c7a917c7250eb5473602891cd066948b61c08b3ea45703a4089522983ee434a913c70d0989489625284a700493f26083837d03ee3f22911c74d070e1dba27fc09708d913e627f86ed09f1488634687410e4a0dfc3ac521f8d2a196290ec88311391076210841d0049486e3a087210d0a1d622f1c5b10bc548662da869b07b21cc42fe5217882a47e290ac2290446174a42fc5b50b720812421c78d10be18ea3c4c7891085484e28d806ea423223c41e520d884a4832907c0850296483621180248ea719cc3a6870b0ea5482e20d8417004948260108150a40f0bac01252058a722e1242cc8591139480e2db85b900494806391855f0ead47fe446888f10d547f689b8868a3f719848f586af0fb2226443451f98cf246aa8fbc67f23eb1d043ac51f38ce219628f8c1cd041547be12882aca3db16cc33991aa8fbb476444b478b8f161f7242cc88310b147ae11c82b5051d47a61e485e2a3cf11cc35851e58ebe475414751e385c20d028f0c1070365477e11f82e106911d5e3a08756a3bb12a428051db815e02b403e80c90196419c7e981852051476644c888aa3af1d043af91d505251f6e43887daa3ab1f6c438889e821b02bc056801900c604328e9c2030d3a081a8e8c04504061a748c151cf805e471c0804333866601448e6c7f10f2b219c3ca51cb874e0f72189c033044607140f4430986121b9c18951c9895214b28e3c0e701ca1bea8e2c2e306a1470e37786f909ed470626e84e30df5424e849909507d2426a8dfd1bf20c6088483751bf843a087c83e51bda37a428c1fb909aa37b0fe41fa909ea1270fac1fa9092a33317bc2009198a37716d42f88658a3731c4c18651b7838a079a8dac30d06121c4c1178622a3671c5418651b1808e0ea420a83daa35f46ac32c874b02b146b6112822304f10f8e6d683e91b610f861f1845d07c20f7c22a83a7086911761fd83fd08690f8e22e83e2a3571d341258658a3531a6c20a8658a33301148cc51a781c604028d2c14f02a20d348d1c5290cb1468607181350201467e3a58095233b091c33c919b883219628ccc20700460f7a8cbc4f109da1bea8cac3fd08aa124a8c9c047080201ba8c8c02f2315463e07884a302a146362da87490e5a1bea8c5c0e3060604028c4c095230f19e413c4095805e02523e2c8890f89460e111918287330e441cc90dea30701140e2820685370a6c8c15185808a089c103800d00dd460e02282250411203e443880e891312240375181869206cc3fbc7f7111e1eea8bfc377013e06ba8bec7410e4a0e043af517b881601ba8bcc87711061fe28bbc4a322b31d2c2b49158a2eb22643fa51738e820b843928349229e1d628b8c41922df1d2c251852a8c3f187c29951518e9645428b6c74d04960d528b5c74106f21a3411f875d229e0d128b4c2e3062117462d985d0a2cf0d4c1aa86e70c8a1d4a8b2c4a322c71d2c20c8530a2c305241a4515f820e06b28aec3bb0049456e0f0806ea2931d2c8a45159883e14aa8abc74b095215cc20f8532a2ab16cc1e185d8a2a71c1c33383690ea145462518530a2971d048a8513f8e82452c3c6888b227e1fdc3c3889b22a31d6c3ae86c90c521d4289fc3430d9e44fa8a7c89b229b223c3fb514b8e821fd444b83430daa1d6a8a4c4a9083e15cc295514785be0d028a2c7470ea5450e66e91418e8e1c3433a8752a27f0d143168750a27b101c31248618c76226c4478860a2770ba410351398e8605241a251379132225a89ac70d0ea544ce3c488a0a26314c437c8356a25f14c430fc4af096200921f1c3a907c5187630e806d0c3d) (ReplayFast.packedGroup 6 0x428a98ed1c702010b063c887d105814c6e25193198786130298bc3c30942144c38884c0a62b1204989c415248719c4921531180fa499a987c07d01514c36074814ea617120420a8466a613198c2df53078ce21c44982c3c30ba14c0e20f852aa5fb033405652fb81ae06fa975c4e10a394b7e11581eca58708cc310528585a60b3c037527f81d2042a93cc7910fa20b0a930c4f909ee12b4085525f8a0a1ce2917c23f0691481e1198624a3f7032c05651eb8472213a234c64b08d147961d383dea3bf1e0c3c251d785d6497a8e7c74b24f1462e128920689971d1426551818e8247928b9c7452301356e02092fa9a27344c6ad5161856a47ea8a3c133239d44ce34691d68c3f1d2c30f489986fa4baa447c72724c10f8602383e091131d148b0488786ea45ca441c74125f922062d8913290f71d0496f47f582e21fd243cc745228d21c62d8928490df19b496148678e8a49fa10bc02b042d219634191ea821b010c086486386e2477a42ec741245d215609a918a909b01dc8c743458e8a0d122dfc5af0b7d177e2d885de83af00ac0eb41d5805607521d8c02d07610ece01683b28117009c04541098076042207bc02901ed028601c80a083f700f40fd41fd807a07f20fcc03d03f10ed601683b483ff00f40ff43cd807e0f321e7c03f079d0f2e01f83ca87a300fc1e8475b8e821d6a2f0c5b10bc11ede44787b69093223c4264825913221523dcc8990f71202643388088f93219c3e4481590ce2092409c86710291f3e43d87ce8f6321ec3d847a590f61e92401c87b10251fbe40187ee8faf200c3eb47c190061f023dfc8490f7d213e4388862908f21c4437483b910622023f2c8830fc92036441884e900320044064827900220ea40cc801104d201e40088188fc3211c42e47d1908e1f823e6c8470fa11f2e42387ca8f3322244034783910e1e0a3cbc8870f991b7643c86dc8c77219431d40518f3201423c8c79700a11e3e3c880508f0b1e3c02840078f0a001a3ffc7ff1006228c3af53018aba0dec0a483430db61d041a286390daa18cc3af92ff913620f6447883d0a4948d63a0923486831d141a043498e8a0d221a1c74506850d1e3a283468ebf1d043af45258e8614922e0c5af0b81170e2d785c28b8b16bc2e252f1808e4bc2227c047089d4bbe02092eea537010c94d52678082499a956c5b525594b6624192d8a57719ac95d527d848e49f293dc57724f547c602291f0a3a3088c8e851d3808a474a89ac747226948562d99214a397011c8e5522b808648aa900c68b240147263a591c8a38b1d348e251b7844646da8d0c031234146661149198a34f00c48d35191826a4642101c045040508160228204840f0114103420b808a082a1efc04707bd0f7602383dc87b7011c1ed476f8e921dba104c0450411079e01981e6a277011489d452f8e9614ba296c74b0a590d663a683588a671d2c299452b8e9614aa298c74b0a61073e2dc81ce875b16dc1d6410180620402055c041015502be02080ae8bfb16d42fe410f8086043a089c043022504460218110815b010405640a78082029a054c0410151042e021810a8ba716cc2e945d78b66175a2fdc5b50bf517e62da85f88bef16d42fb45f58b6a17d20f2c03303c907b601981ec83d300cc0f441eb806607aa1a8c74d06a10d4e3a6835286ab1d341aa43578e9a0d5a8a9c73f22a517562d985d48bb316cc2ec44538082114a970c73f25c14b3e01992cea56b19b495a52658e96499242fc04510bd4bf61c1856325bd1e0e3c18006a5f7029c03f92f98102196297bc65104ae095437d92f5895612b401252f3a17a435c18c8fd0a2671a142f0481f8e821a2c225875f2266207a229c0cd08a64bba227c44f25e30ea41ee52ef810202a2976c041008a0aaa975c68d0aca027c8be92e9a3aa0a52973c66503a60992972c55125c7157464952e18e861d0465552df8d121c843af52dd8d1a1a1459352db8942131a96cc69525af105423652d589461bea969c17302ee38fa968cf651d4211147b152cf80ae00540f452cd9cce05f47b051179e3e446c2229116a1134224773844521154b2e008801302a11e3639f878ca59344dc42552c786f20dc44a152c58b621a2439492c4a5830de496052c583ee1782961c2d505014b0634687598e7e1d6295fc7050cc61d4639f8750a57b4adc7a447eb820e220c3f5831e8fab21c43ea52bb805e00d4246843ea3b3058c6bb5147847e451a3acc75123b21d6240ec87110394ae62aa8756a56f1fd4732816320211fd60ad816f1cb11e363c687f489bf137c37d48518e8a08fc1b883408fcf0bdc42888710fcd4ad60178033058e091c13d52b38fb61fea43bc883092a21da8bcd1790db91f6644c87d8a563074c6df52af841e3742956c6910bed4aae4388850a55300e41c180a0a50b1a142ef479390f61e4c028447d88fa4a1402847c580a21f140ea52a7909e220c4484d13a54e34d468b84f3030a344a953c18d030e355c2798d969ab736dc6bc8d1b09e606646ad47ad910e1eb243ac88f10ea1b72952c44509a625623d1c8890f454a8e1af8a6aa54329541af8a70a53f4a7c29f85410a8630f294fd29f18a2154c63a529f8aaa1564618455f987e157c62f529d8a921534617529b8262042a94cc2df05c22d0294bc8830fd54a56441887790ee1b723f1c89b05ee)) (q (ReplayFast.packedGroup 6 0x14ec32f8539147a1d4437e86ff0e0e52bc59082e3078619c49d28b0d083248e421e843501a6025251ec53906da0dac0b68179295e0b8ca588b13147a2c249bb917722e20dbc579853d0ace2b5491a8afd1142041c3df81aca96319c438983c329624e9451d54b18e260f0c33893a5295628e2a57cac3158a2b04a56c71129574d748b854a98b9a131aa53c1e30ce609e2a52c84910d5507ea0f889ca94718342e0949d0e755286250851ca93f18342df549d909221fa9f4d2ab27d1526e0f1867322a921ce3eb8872a9330a0413e81db049a0092a4bc6010b7d525642386aea9271c1c1af8750a92347f43ab548f883e45baa46c3c309914ed633993b4a7fb47f435651b187be0f6c8d893fca917043ca44c0ed01d61beaa43c075018e0254a1680a7290b105435193d2a9071a741545481803e2e8221fc1f90f09037e06f80f6886f10fc3218436a8ff0ba412a8356a8fb17740fd41f98f2e07e414180a6a8f7009c05f8784a8f3179c23283dca8ef17ac27383dea8eb191432b843aa8e7201c3da446f87460ec2234c46908dd51c601f803b1ff551be34c876ea8db1894a35c0690a3951a6031851ca8cf034c24952d78d3e4b5aa32c6df0dda1312a31c63d0c9610ea9e9c67927a5518609d851ca8bf01b40328492a8bb03a494d545b87da1e4aa2cc6430cae09e2a2bc3370741515633b94538e1e4512218c42908621962a28c219005600ec08d9254a89f048c06f84d3021112ce25984b90df5513622b80aaa8970b9c19d54498b4a1472a23c0ef0df551160e481e8a8870c040804307845e007c8e383072883172c0f4543f8446080aa1ec5cd0c4d50ee274810ea87317ac3115437a26a1e02a1ac0ed022550ce0418150a8631afc313542f80e60282a16c075018e02a2a15c6d10db250a68fa9427a29e0d02a12c22b03d1508e20e93fca41b00d49065421895213eaa0fc83b0e75507638087190e76221443e92ab226e16fc31491f4a8374a9c2df54198daa0d02a0bc0b7016a41a2a0ac0c301723b82a09c3f51c2550466638603196921c6390921b10b221c2a07c6ef0df213ea8f2c3fb23c950361248658a81720ec44e41d583860752a04c27103cd501e01a802f087150160fb8898a807019c0df5401825a04429ffc0c901594ff634d8658a7f701dc0a853f980fa05429fbc1991dcd4fd61288358a7e71c643ad53f181d2043a9f7c2dd063d4fb611c93a0a7d71c5437d51818d1a46029f4c1d10b814f9e34d873107b217d29f2c40d0c4d4f8e0e987090b814f861c0885ca7bf18e41a453dd87061d6a9ecc38327b14f6e1af8878a7b31a343ae53d786ee08fc44453d5848e0ab29e9c2470cb14f460e982f69543198c3338aa0a79f1a841c5876ea79b1044347844ca79716ec1d953b785c20dcc9db5231a64248c29e4c1f724c51e2e20e86588c771e2c31d52f7a5ee0d5a9e3c7310df54f16240841526c71a6c9b153c38e261742914c37d24514f0603a802497271a845c953a3870a4e8a9dfc68b22f94e561709394a77b0df49d053bb8256042a9dcc2e306ad4ede422878924e22284444863322f94ed60f185d2a767216496253b18e6217da9d7c2e306a54eb61b98c26a3d71a3c8f553ab84ae0d529d4c5ff0bed4e9e04b82aca74b078c2ec53a384a247129d0c09f0d1e0a429cfc18503123fca9cec113245603ac1a9539b85c2498a9ccc3a7098d4e5e18c873ca72b0b745a653938cae09f2927c1070e56493a9c8c411013e1a3c225538f826204429c6c37d06e62b9a9c5c0cf08714e269c48b8106ba30929c4c36b06ca2d329c3c4150af94e161138208a707019403481be949f293c1b58367155d293e5c0836d149d4de60fb90caa6e704e40df8065067548b60a6814b069a48b249cd37912724dcc8b7864322694df625084c4a6f324e48b88bdd0a722ee29b8c3b909814d7e0a18342a6730b8c186532ba6561dba5d7c3950edd2e86096810a97270e243b74b3d870e4db249cd3710efa4dcc9b88bdb0ace2ebc2b58bdf0ad22e84900889b0f0e166c5ee86ff26be128c26284c126f21d4449c893706d60d941b68b3d1726298499c9165077203f407f814d049619e4942936700494dc69be93710e1a1e029bed37d17ba4e0633a9144a6ff1a8c32c5371a6e24df629d8bc4a6f7128c8b2814d23ad4de6331931b179d4dde1258350a6eb0b8c37d537397724dcc29c877d17b94dce5dc853717894dc63b98bdca6df01fc057536d849647129b5c25504ae48929b4c07901294d9e0ed8278a6cb1064295536387b2119a9b0c3852649487690e84d69007200c411535f8dfa14ec5e28567175e480444d87870e221c545e78b3d0cc60dac3a8535d883219c41e1931b0b3210d29adc5030e714d6625184c0a6af1f743a853558d3a17d29a9c3a707b54c16251931b260a0f0c206851d026e13229a8c75124d60d0a9a7c6990e5a0ffc20685f4a69b1a6439685fd0bea4d2e1148626a693128426053478216006405753458452080a9a1c3b1100201429a0c7010b7d4cfe6ad846aa67b1ce499dc82510f94ce625183bf09814cde192830aa66b01f4053533381d24cc6097810aa65f00841ee532d846a1892995c64d06a94ca615682af049e081a993c7d10f214c9612883508fff0dec3ff9300a64740542699018a64301f405753058ce24c1298fd05d0bba) (ReplayFast.packedGroup 6 0x541eacc8efa902304bc070959721d656942f790e30bb60bb47bc804f009a037400c83992b5a03240548111088213341e89507102156b60749027033e3beaad4c0cf0129565e074902701da374c6ea821b044242a486b959705f95696106801f2b4a43ac10a95a2ab4b0bb40708f79009e013410680dd1ba63754ad494890e26569431155ab81523beaad4c0e101d2409c07586df061a565eacb95a7873a4192acbc12f0316565c27a90e8ab4b100420390e321c203dc3d3880908dd07ce10687ad101e037400f84d302120f442ed81f32b47081c85e55a1831a061c7e880e9204d567639b959cab3f1cbc2bc9576ab3b0e7486b559b87d20f2aaccc2a321bd565e0c281111fa155feabf859b21d156566e98dd5031a564ea438efaaaff144c2d4957f20c95646071807722e20542abfc18b032255faac7c0e1021d55fe7e8957f204d563603b9188a8b700fca2d558b8016004c03743058012004403742fd860a0bf437d5589a91255c2ac3c40908aa13841ed5585807e0e8c9a1558385fa07a2ac0c69b0bed53f603c807b0cb14946272957e866b14449288334879b088ca7e408b874617741e6407380e6022aabfc13127e155f60638094aaf712842805579805e033c03755778d3e1dbaaadc469082a119ca3186a32ab5117e22f84650cb155d61f2880508dd55ce20085ef25e150f6203943c8b97172c18955718262139408747f38fe60cc2277c4ef01da043aab7c46307b5075e10781c303ad55b6231930e9027204c92a8003079555ae249866b087945ee03f82990155036606c917aaad30a74102801b015538ae20593cb0c411fd63fa8e2b02be38d2ab3c4d31ae9215e2e0884910ad4b3e32895590b66558c96780912405559603e9202aac71944ab14d45aaa636f46f082f51a8934b605a8d2caac709fcaab827caa9f1aac6d84b6d8b6616d45b68b710c0e2dba957d54f255e3712ab0c2f503a9557e360861caabb031caadc075014d5566019802f04fd555632886f70b6616e4371827d04f2544caaa55578b6616e4a125555861a07a25bfcb7f16f1554eaa98d4705de3502aa9c2f105e636faaa8cdcb05e2350aaa7c21b042a36ea3e2c1c30f895536aa6817102be34eaaa6cd4702b63602683c0bb0186341aaa5c6772a931b8c8a2554786065462aa2c0750155550ea4a86aeaa8355046ef82111ba1550610f82151b8d54a61ff952895831974560553f8c8e193c23984670dea14ac6b88d690886133c61785231aa9200e267880296ff18045bf553da34e0154a89550982565422a8cc5b30b72546265bd53d195a183465b553d8c06181c657553b88ae0f72a9cc5bd1b5554de40487b2aa6b006408055338b6a16e410355318b2a164c706552f8b6616e4a96c22f03d154ae22d942c8f231f843c855298b6a16dc27083deaa2700c4a895527881251a4249552580a220041da5523913645341a15521aa4233dc0b0817319ea53a4678552182ee05ac0be8d7729d234faa8fd327057d547618982a8aa3715946185519845a07a22afc755253e157aa8bcda11b360bcc69f55159c1238542698d70aa27038c03b9202aa230364249550f8cfe1c648fa53b58e264ed2926c40124991e563ca850a90070fd42c784430796200c23d550d8c7a1914156550b8ce61742a1dc131287554260708100aa0f1e8c07b524d84524932a82c809106d540e20f846caa03089c10354ff81c204ac08754fd838a0792a7dc0d1012953e614590bca9ef07a4189822f0bed53d6174825506a153ce0998100a9e317f49a285f4a9df176411785d0801f003c8b2501fa03e39d40b18f6ca9db19e413f54eb829a4eaa007c00f05c61be4373937b07721324a74c137234d527e380949ea1733a5485c825f21d14e2e06b938aa9cf19ac24894e5819e10eaa71c6c5074153860649334a9bf106429754dd892e1492a6dc72523e94d8e20a848326c54c663889318a9b3198ca6bc603147953562da873127d548ee07a923aa7d712849f554d3a6ae1d5a447c5b1111d53460d28ee4a99f1be4293912f06b153362ef8739078a140c27b54cb87b24f9ca6085010bfa4a6c11494c9803e080aa63c5750edd53160978110a987018c08552238d3e488aa60c3d90e6213da95cc723257152fe2939130a97b183439c54bb85de1702a5cc70b228946a62da91a8a96f0ebc2df54b5913a20ec39c54b3a4e2228c8fa51558e224552a58c56726c95276a4e8738a95f47d43198340a9371ceca4ac83b10d94ff611d8340a74b17fc99bc2b30d5d2bf62ff9306958319fc38c860d27fa47d255fc48124ad28de29d8a37257e0db41b583650a7205b40bc8abf15c62b848bb917115ba14f42b38adf240222843df915f15992afe55f8ac7161a2c6451f824b238a0dbc33f91710a7a159c3ae88a10f7e2c048af8ad6957f1c1432f867f0c1a2b0457e8abf15852b0638c8ac114720b8c38a9377147a0dbc8fa4abf8e3245dc57e8abd22e215942b38757157e22843df8ab922bf0e048af4afd89461c641718715147a47d43ab836f0a7a471432b852a947b227c44e92ab1076170439d81d1266d28de51e8afd06da0dac1b28abb15ca28dc9aec71529352c86377830a95fb28f429d865f0ea214e437e86ff161a128c8b2841915fa05042958ae50a7a0dec89f4afd89461064295935d16312bcea4a889e947b))) (q (q (ReplayFast.packedGroup 6 0x101487083a30796203c3d5c78528f607ce05c81f28f43004c005806f0192069c77d479b8b923f4409d801300160ffc03780c91df61e6c0d390e88f370ffc09d84e10b3a14722e4c5c91ef107fe20481fe864f3de409090d7023e569a039c12d02724bca027cf79009e05cc832404f9ef2013c1938fd100e61e6c140c17d1cfd09de13b864505011e6e08b90a9009a037400c8013003e55e406780950272462412d90d7048e0bcc07b87a70f920754ad84327802603a4813815b02c6419473f812d2af1013e1f284010816103420390e321ca439c8708123009e0c9c7e8404f881a439c20390e10802438c1d1840b21ca019c00c84d3009e203cacd879788821114ad54327805201346e98dd501d2409c0b18e7f290e0c9c77d40739ef201cc7e885c981d238aa193c0b92b0907ceac98e7e81db3beca8590e880e700846e98dd501da438c20081f321c201cc1f883ef21ce4394ac390e903fe0644832430784de10c20ffc13b01ae562a039c0ed21c610047bc8117007600a40268013003e00840ff9477064e018c05887930f36172418390652af2032473f8efb00e6096c0f281e705ce46e22e4c0190026002c00f8dd31baa566497a82fd06750c9e005919302764194183c4010042064487484e12ade57020ffcdd51ba603b487181f321c23de400f90e703fe16ec18381e5064e435c3cb85c90b76100408b803b0052013406e80190042374c6ea83b5100a1e6440087ad10661e3c3d580df0f4209bc8d884cd02120cac28647a19cfe09f405f80b3048e4394a268efa8f2f045c01d8029009a02c4a924327803e07942dd8117007600a402695250802002c0108dd31baa02c48c9813920ca02ec06180b51cfe439477d826f28f210c2183c1ff0b763de46ea8dd301da438c0f990e1022e0bb406f87a710120ed20ffc0ed21c610047bc81170076040c014804d01ba007c0f482ed05ce037c3d087a70f5a1e5c92a80b1060e46d418685db0bde1b9485e92f301e604240ff84d1013256bc8744307801602c48c9801f03d210040108dd31baa04e48328623018602d42f590e51df60bf422b84ad07b507ce20080190026002c00f85cd244a07a4173871528721bea076cf790032004c005801f064e03b4873809b21c2173491295bd03d1026e2698117007600a40268019003e0e8c0f980df05da07a42dd83b3100a1e64407809b0f1d07ce269803b009a00643d087a7101e495404dc3cb0162110404d95aa81db0c9c0768f79003e10340f990e128964f2c18381e8a897040c009800b003e02c4037813d0276435c9799065062e080c05a9506a79716ec1d18117007600a4026805110020eca193c3eb07ce439c0f990e081db3de408b803b0052013407690e7081a07cc87083a3064e1354874944f00a220049e5801f289607a2a27c0190026002c058806f0276419406180b521ca3bec22d80a89c57059c81343278746103401d804d01ba004c0058109064e1ebc3d985db0f324954058806f0276419406190e50d7e38aaa25cf7901da0c1c8734327821251cc1e7430785ce10346ea8715061a5664a6a862283e7007c2e681e905ce512c8d940ed822e037400f944f0f5e1e8c07690e10b9a07a417680f681db513c3d787a3022e52a406f85bb05da07a2027c4072aea4382026c01f041a013c0768fd1009a435c10c8221215243ac0f98401081a101c87190e721c20c1c7bc95ad05da0c9c0f485bb29510c1e02690d7044243ac10c90a9042642f4106801f1ba6375418341f3809a435c11090eb043242a410990bd041a007c6e98dd503e60c1eadc8306a9530e8ca279537076517ce09d957883e701340f9846f85ce46ca0f9c0130016007c00c92251ef2013486b822121d608648548213217a08340f494410b9a131c103957f009a435c10c90a9044243ac2e690e10b76004c005801f0032489410990bd009e374c6ea85db0bde17b487186fb074603bc1d99027100a203c1e7815b099a5184832404da95243ac10d90a9003e0834026930703d10136106801f295243ac10a90bd040e086c854801300160064912804f009a03746e98dd505da0b9c38a80fd05fa53548c68f790be603dc87187a10f4e1eac404882703e6439c09e957f0a3a101423790e083e703b47e8804f009a134c0f9850b0882161c2a7858321d152a6009800b003e0064912820d0042374c6ea95b71ef2565487184012b6642f410790a92b761c5417e85eb28ee52a431155bbab6a07a4a2094a8ab6f03f4adb5595ab760bb410680ed1fa20cec09c959520c956ee07a80ed1fa2013c026820d01ba006407b87a12b764384a2590e703e61104adf833b00c604e405490652b83568477d55bf8026002c00f8019244a56f638a84c4a897101c6ea813d2b3212e4ada944b062253542e68622ab7703b4ad68fd0ab7317b410355ad809a037c3d388092b5956de09a833aaa0b541428555b5827a0ceaad9c5ef040d56c610190bcab5f55b477d559582de565473f55ad809e11baad2c40107bd566609e840d2b2f55fc28e550b88c602a22e5c1e52a1607a2076c20d0b96435c09780ed06752046009800b08064a3a2e5c20d003e374c6ea82130432088485e90a921d6081c2f694890e2a172a076c12f2b4a03b46e98dd5102242f410790a905fa1cc4088481181d2409c106801f0406204483295a10312) (ReplayFast.packedGroup 6 0x16d437a86eb09ee43861fe83dca17b42f461e855b18d542f62b08557189138ae26184c10e2a469a157c06728d10a9e157864d054d37563418290906719bca5c4813848e0b14a86827c902314bc29884a90b05203e350838904a20e7c1564809872e55da403c383013e3aaa400d15f0f82228c8be4223844610d23d6c5630f591eae3d581ae8f6b1974a4b47b381924c3a277c4ef27e214c23d7c4a90aea14aa3d6d3e122be1eae3df88a08f430b3493a47998dbe1bbc1864797803a0084257814f0a6117261ae83428a1f0e7c36343ef819e0f4603b8094879f197ca4943b58dfe534a1ccc24d010d0c9e11f888685033cac89484452249088e33c8095086d07fea6a8100809f495441b850e809b19a42e9400380063f4407085c88007000c034806d009e1334026811d03fd0136027800300da1334034804d03ff565c873409b8f221852039c0f1288d013602784cd0076000c036804d0042134c26890e321d20f6c193956f0882115477d90e507ea01cc81380e31ef200a43c98823000656841e8906480e7013c26890e909a6438c010800300da1334ab781fe809f01cc027809b20c907ce2d581be81cf19c48aa409b8b564e0c0014073809e41948728073022e046c7bc90d701c6409c0cd839880e7026c7bc80e3204e01cc001806500320664ad540738f6a008404d8f7901ca039c1da807281bf09bc32c40738882038c813804f20ca00ec081800300ca013406e8019033201cc0cd8efb21c6437c053881305461ecc1e781088137037c04d80bf017239fca168efa813700a401d8003009a03740f9809b044e088c11490d7215243ac17983f724aa1e9c07b41f38f5e1ecc3d18029009a07cc92a409ba17a013c832810301ba026c08441f3800603741fb828081bf00a401d8003009a03740f987b501be49543d783f70f460a06875822f046a42a486b82f301ed07ce6e98dd50f6607cc06fc0dd0212110401480df204e03c407783ee81bf00ec0018065009a00640cc80731df6438c05383e90502037a1f7c4410052013c832803b0006013401083b50f26208c1e8d3830b0e11ea1e7c39925e5037e08183d10bb6037c85e92f30bba08d487540df80d2019403691850546037a027c03b0206000c032804d01ba00640108119030a409c07880ef01c63de401487a121ca030c1da92550f0a1ecc40781090322063cad090e921be3bec99a82a3015255b485e92f30882438c11a83d10bba43aa001c04f01c603848138fd10006061483243cb87fe01ba1dac3e507ee0fa487590e31ba637541f783f521c20f2c8734003809e04cc00183b52b150f2e25c94770df50ed6071902701c23f4406481ff83323bea001c00321ce019c027813301db16a40df400380ce013c0708fd101c6409c00c800321c601ce0ce819901d9000e02780e11fa20f9403381ff21ca038c8138019003e134c1e590e1080e43ac1da8003079e203c0cc8efb00e602a422083d0879f03847e8811d07ca1e621dac04f03fe43941e590e1080e43ac0708fd109a604741f283cf106216441da43cb81c23f4426983e500ce00641d187ab101e1e5c1e547ab805a03847e8811d0f3300ec0268dd31baa1eaa0ffc04f026603847e88013001607fc06b881121ce01bc87083e508160ff487590e309a60e8c1e7880507610f3e00f880f079d110e064958a809f172402743cf80e60f3a214c5a1037d0c9e40083fd21ca02fc05c8e7f1df6118ca164281900e014206fd0df062e435a04dd2f306360e62039c5db0bba568a027cfd10076013c875844321ce0fe41938f790052013400f80df21c6134c0b990650136438403980b1019e032406b945b0f0a39fc77d90e50f3e203c222942f07a20a0c2ee95b08137110c87384d3009e43ac1fc83271ef20e8c04d90a90b7a0ecc3cc88332b3a1432039cf7900e64394217828080e7013c875844321ce0c9c7bc842900d601ca214c3f9009a1eb21dad59d0a1d037e7e8842907fa0fec87290e10f6a110c8738f790076013c87583f9064e00a4026801f24aa1e3c3d3879901be0ed417685bb0b7a07a485447ad807600a43d6880920c91eb606187ac901300ec01487b50f2a161c0df47b59ba637540f9c0bf03e510a67bc8173085241923d6c5970f2910a63da84cd1fa201ce01d804f21d6110c87383f9064e3de4014804d01ba0064009801f1ba637540be8e7f290e55e40678efb0272025486b87370a1a20c441b87ad24aa042405c807321ca474c101842927a51ed67e8803b009e43ac22190e707f20c9c7bc8029009a00841ed84410f6a20243c988231c5643a422a90e50b2211ea715c44321ce0c9c06e8013001613440c8819d034e06a40849065204e3bec86f80c9266a0a8c039806e90131ed422190e7064e0374009800b004202c40db880100de419487484d1033a069c0d48109204e3bec86f807305464cd23dac0210076013c875844321ce0fe41938f7900520134009800b0f661ed492a8827016201bc40090e909a205cc832813921ae1cdc286480187b61154ab790e501723bea3d0c019032256848748efb08b60334054444388861e6e83281731ef1110e009800b027617247e8844321d216743cd806f01923bec0d2839721bd1e6e09d940288871e6c87185c91fa200ec02790eb03fe43941fb813b064e3de4014804d1ba6375426a84430f42)) (q (ReplayFast.packedGroup 6 0x157461f566f992a156c62852458d2e4912ad0c6972b4159b63a486a1248959ae3a486a1233959a630c86c6849f12bc258824f0cb1501e0308035005e016cab59406accf19ac241961caccb180c65d56638906598620a8438a1eb165487a565f82f6394a1ebc3d729e10e2e1c59324acbb1a642fa565b806a00cc2ec56598e5e13dab2bc0c91ab5595624696538cd6594620c843aac9f1bc437a9374ac9b55d4235564b8c9e1beab24c6710875591e3388438876716f41d9484f8d1e213ab22c045008e17f2b21c06d040959060fb8864ac7f0714102563d8cfa181c38d85e0ac770dbca3756398d021aba127c253049e0092b1bc073029d58d6a1c86c6ac6712a437d563180460eecae6562f8d46107c32c47d78c1a1f5a429c06b00d2189a3ebc6610b82214c40687d710da099431986aeab93197430686aca94b527ca5286acaa8717dcae485fca9db1974306954329d94ea63ed8847051e1abc0f793a8ac5b1a6439685f6ac571a7cb02483f8e8a20fc422929524e218dc1a45629a14a3bc40d38fc084ff190c32b827eac0b1054b025627806600bc13b562583de17dab11c01d0042053ab10c1951df9587e240961d882a10ea0acc02102b1466e335919aac371cc49564e819ef640a40b18e80ac3341b4806819d1f61585e7728fb5034e4212b0ad5251fda584e0ca8ebaaa4b06440c68f16a0f7549483d8fb3034e3b8aa92d5251fc6065475c5611ac1a05ecb07cf331ed2069c750560d9cde387c0d38e44ac17092c9dc5609832a3adab03c1f726755816240846cac0709441aa452f8a5a14bc37c865706ad4576874818b204d1c4e389915cac03339c66eccd30c063372affc60d19c157f621584330cb1528e32e94a2abf752c40a855f98cba1834a4f95f7a94a1abaafac63d2bdf192c21a4f459e8a05ccaf755f38d061aba8aec6710ba245742e95209803a4822af8c051103211eaaf7cf4502ce4032966d2cd02e605dc71b4f459e8a05847ad409b87ee026a1ebc04707ae0092af6c227040957ae06983d0abd3209443455e785520a9c351930ea67f19343288657267d5796098810eabc74aaca4f55e18c0e333aaefc08500ee10ea446c88d0cae14baaeec2a924ce0ac2aedd1c325361402aecc01d0151575e174959b06b1575631285d2aba753bc31285d0aba35734036840703ca174a99dc71b0cfa181c2f0933b0e75573e21b843b006a482a8aec1df22b957362ec94ef03c9572e42d85e2a7d31834380865d15e6543c159889f27d209e2ae4c4010c4d571e11f82e103ee0c7414795c58fb61fb2590c6df16414d9e1249366ab874aac42385c104ba1abaae0d321015e01fc1ab55bfa98a0444095830cab7b198c38285c0ab77109401255b9895e108c29555b78cf210f29d0c41923f112262478488912f1d4493588968c77104431d93a0ab6719b4ad8c24b04f156beacd947eab5b1834ad5d41f2a1d569e11a862695e719fc32e950f0c1a2bcaad1c60325895686123866d0cb1132e2ae81490eba1d6c31986310da6132aacec40107b51f763a887dd27c153b6384860d2aa948ce336841f24651eae3468565013e1eac3af54b1895252c2a12c67929da509413e559b8036007c0a8549ba9361abaaccc60d2b2d215e32e860110ae561aacbc37f2aaa502ca8752e786d208e415a915325ce1f5c44a5595a6ae47d2ac9d49324d64f6aac3c6012589561616f835d26bd4ff616f835b27f95556195871f0e750cd60948334a84716d4a1152f78e9a4bda916c74d2459475e37c91d68b631d042d8550b8cbe542a8c9c3f123251fce10c87f287cf0f9cac254b38c7e55528edc04123b551b639294b28b1f0fd42c743b58e320ed2400c56310014b3e33c92cea77703849dd542b881a51b2317c62f28554c1638893048fff15743ff51618d064582a9bc2e12a6d218634c8860a9b719fca6d5431881a50c28dcc0432371022e1f9808a8f2f108c3cb5561841e5582ab4c0cb2ad151f610a947ca76f15749db558388b64bf2a27c22f289d51061179440aaff08b4ac1543d845e50f2abec2352b69558e11495b283ab083c0ea549f8cba527a447c63f2ac51a1e343888ea81308aca0454178172505aa0ac0c528292a8632f8aa0a77f15949df531b8e224c6a440c7211101218e3a2886290ab00c442a5497818e525aabac0752af955160639544a8df1cb4a37535387f64d4a227c3fd089d47460e291d0a3970fec8e551b7806646daa59c3752966478aa9bc23b06ea0d02430c72d29e116c62d88861243554960c681911e19500e1739402aa174d5ca6d51d5a3aa4e829c8c55b2721541e314862d2851541604f868f070615943af889f0fb6207414a8639089905561188154a97308ac0f254a98466189a3c2c3f5018a1e122ebc7110bad12de25b84bf0df5525e03a942d28f71a8c05353c3807604743c952f983ca4f0c0f3517b819602ac8bd92f8a8f3094c15292f8a8ef0334a39c45b261d51a6321846ca8b71a8c235544f8b9a07a22c7c58f088e11eaa26c66d0d8d512e06883d0a88f032c99a543fa69a1872a1cc63d0c9a09e206cc23301b150be04280830cb1500e1728024a7970714a1f53758d2a105497ac66b0cb14a3e30f928b829600928dcc12d251d46d6170832325160d028c9d505076146163a69374a2bf0b94173841ca2ab032c6ad51258b6e) (q (ReplayFast.packedGroup 6 0x90c3f189ad13522c3cb638c990e022bccad68ac1293e52f494a80c5065e0cb41d283f10f2a1e1424d87828fc70b841ba950f113645341a183270e2a227441d889f2556450438f84a32e3a5a3cb63871f2a1e227c955889d10761c54251971d29621f8c63e568fa6ba2c8aa55c3b12b0a1c541ba950f1136453444e883b113e4aac8a0871f2d8a2a44251971d29562a92ac2d68f06ea543c44d914d2b095a3e8a0969106ea543c44d914d05c22d840a18349046e5a3ca568b72ad230dd4a87889b229a5b14ac28a528b93051c2e4568f8cf24fa2b32d42902da0c9a1d8c3b1295f0d94b8353df84f209f40ed80252d1e01dc29853b78cd6122c1df86c7081a130a971d3df0a49274e33185c4858f1d2c16394af0b6a460a1d8d141076233048a089d319460dd4170833d028e0c9c5969691099615749db889f11364e241b092ab229a1c545578349058a091c316863902f25af429287ad19a612543668679190609e428981d109820ebc2e249d3a2821c7c8bb8c570d160b840a195232962320c3f1c1790f590ec6b32877f0a3e45041708147064e2c6c16683b1196619a4b828a9d2d7a091c9718b6904f249cc195870306ba1f8a1d8d141028e0c9c58d82cd13a6273c28f83750e3e0b843a285af0e025c1454e866d048e09e40e892e324e6227c44e889b25564a548a6849f093a0d24316824504860ec2b82c37506c2132ab48c55d24e5599638f837522825c143bf8c93153a19b4b48889d0fca227c42d82d505c2599465997271636091cb5e827916d2074419587032e530d7417b572785c250a41ae8b69276a17fc30c92c51975599638f837522825c143bf8c93153a19b4b48889f25560b542518701083245940a096bb064e08dc3168b1b04f259c40e885b52cca1702b48c74b23ea486c932868b19762c6cb488c4eae0b450438f877f19260d84b8256918b6a5a4243bc83b10ed5c96325843c90ef16bc38088772e395c8e3819554ae43226c8a683752b095c7e33b9134a81b5034b41447986ea543c44f92ab113a1c7c17087450b5e1c0457995ad1582527c94a80c5065e0cb423c83a526855c76a4f94bd075e140c260571b830205e473354bd8e0252f2b8cd5a107195b7638096dcae2f1014264571585c20d24431823b14815c4e0838a84900b03fc03743b18f0617042e288050c220ec2b88c3af09911f8e0e887e2ae1f1a8c9ea570d82824592b82c23b28da1a2cb828c4e89974c048a784ca8f13158c63442c7848e1a5c16382a88c6349c445187fd0f12125c2aa875f0c621492b85c4fb0e62472ab84d1cb098d5c1e38f86ff2a0d5c16251841f2d75530628994c0a47748ec39e56fd87b21402b76c68b0ab21d7ab75c68d2df9541e17083752a0e1d44b7596ecae070d745645701ac460f72b7fc06500c60ceab7ec68b15e95bee34885f8adf35b1454856f786ba294a193c68d064d5bd67b081791f094f162b693c4a7db0ad49f643bb8ce2482c1dd8024a30f092c8c356f382065bc639884faaddf027c2b28f1e87770eec21a53cd813e4f329f7c32b27dd5bb6a839594add7222c319917523c5458630381f722c15ba6294922cadcf050c9a8426784720ad413353c78b6a4f1ab72c7550f015b8e1708348adc319c48d456818e625a02b6fc0eb0225529630694a4aa1719fca8556258d321cb4b1256dd8c1a570aa03c66b280d5b6e53591531691501e01a802f2cc6501a5e2c77517895b663ba8cc0adaf18f4b6b526d8d4249b2b6bd463087a100c24953bd84720ad49de56d580c60b6ab69c2510d2e0b34976866b26c249dcb6456d187a60eb2b67c2eb02960d4a09cc139037d5b3604f8f10ad9700d4017843cad931d349b086f7248949961bf9264ad8f0b14b5e53c789524f1ab62c3612a6d1c3e3879380ad770dd4170852b0a6214f40a096bb0eb55b0e11d946cad8307dc3fc9297063958f600f814eab9712a42b9963d22ad20b6ae5882cad7f0da4aca540584725012b5ec247294d5276306949d293d5aee8a78348ac7b1cc41ec94c128ba14028bcc1f72c79222631c863522f22222b5cc37305c2052441f45df8c0e177ab5bc71924954ae633f92b882af50bc0ab56b5856a377ab59c38323e950a61bc868d047e50a2b58d42f029d548e0a1837b2a4647d2b57c2b50d5d5ab615a8af2ad5745d442547afa98e192c3d756a9832a3c42427c411109d5a9e326827cad4b158c57d55bbab7256ec29556a38d1615943ab56a18cda09f2b4fc2c504fa50b49ea45e38d0a178a960c3630476199c96052e9a5d247d2656c60d19595a7620c87aead3709dc33981e8abab0ddc04f8f1caba30794ae895d4aad30894ab4569986ee564ab4bc0c901515a5611282daad271b8c2d991b706155a46123962ead1f195c21184252ab20092b1bc72f0df547263a5872f0aea1ebc8e4864f084a58dab46c23b112d5a2e25485750a655a26019803106215a1e35094c6ad0b15dcabb54c78e5e531ab41c3d90e621a6ca78568187b253c2b3fd0671fa6063477e567d8d1a565297bc73125ed59ee30c93e6acf3158c62f56778d2a120c363462f8e8218ba932c68d23e9093e932824f0a615046a088cbcaceb120cb269666aa37158ca8d56738cfe197caca56718e9652be34b919c8dbb1fe4a57462f8c5e1b7494a9271295f2274a57462f8c6e18bab37d66f0aca) (ReplayFast.packedGroup 6 0x49163359244a95f032405354ab8c0e21c2a0fc719283e5adaa53c6070c02335aa4ad13727b951ce34f8466984301f49864c1f8cfe158c3918756983b119c604c3ff07bd2d2e5a58c09228214ec60f4c1b883e15dc2954c1380fa053a5fec4590cb12fa616a96a096971df460f877f1836197c60e877718422fa4b5b889d1076227c955867f076a1c641b58b4b0e2a14e45fe84a32e3a52b46094be98eee30842ae856517fa45dc5f4540d8aca48d2a03c711078610dca778488a7c71c8c92553c78e321d5a14bc22503960a5c10147c589524562226c81d0899083e10787c4a74b101401a8041019605529bfc133234d4d8e1758358a6bf1064939535b882a120c21a5319a2e216cc96991c126354c1600c806302011f9e1b387e6a5db034421b52e584a24dfa265c37b09954b8e37b9692a48b1d3492243b387e60eca8cec74b23394b763389630a3370954aeb458f8e96466a00bc0b90b1d003e00b800ea5a752b498242c78cd20b1a939d2bb280d49963a593c68bc71c842f1523b8cd6598a909c66527c507260e4957e887f00f421f51df8e0a536251ec701147945fe03286268fcf19949f181d30fcd326630c930698fb180c66a4b7ba5a63da40be8e6e95830b84b60849a90c71cb4b2e47f78372050c2a788630fee45fa554c48308cd26b62b5936493530d6c55b49178396082a43bc5b50d221b1ca7e82d529f521461b98348900b027c2a78eee8cdf19bcb2d47e38c321752082c10523bd18de30694bd292a18da3c2c2e106e64d7a31bc68108ee1ab22e4c7490e5e1bec28091c302625224085449b85c2214224ac23f068111e634084772b910fc639896fc849f09241014245a29a48449714147a282051c2c394af048a18dc8a0889b229a093ca578147048a14dcb7c43278d2a11aa122d4af028e45041ba871f048a0c9ca8791f524e64994b7592dd0a7a1524596936316050c9e1ba94af2282093c122889b229a5c34b8a42f988ee1ac2122c805049e52bc8a083f10476233c316823705f21c04170871f06ea227494b8245113645343a5814722ca11e40a0832706861a5cb7b919b0e2a16d437b94d715510fc620c874505c2227417c85af0e3e1c0494a84952d750be644d914d0e96093ca5791410b921a5c17c837505c20d240b691e2864f5b1455742f9846e08ec8cd85b31549093e170871f2282051ca57824f05f2599436e42f9849e52bc0a3914106ea1c7c3a582f92a1e47d493992650cf65bac96e8549165a107c2da8b030cda503217cc74505c2227417c87010e3e16bc94a8495083219e444d914d113e4aac12794af22820dd48b281412d760c9c1a182370c5a23d447c835d27d21f8c59682d504fa09e404981d103c2170424d86030d222c9a17cc24f05f252bc8a0871f05c25994591424fa95e051c2c39141049e18dc170871f06ea45040a394af05f2093c43b87010b5e0b141238745113a5c8441d8785252a125433c93e90626091c34b92ed0cf209e40f0827d0126589c38a83a50a061ce42ff944d085e0fc243bc53719310c4e29b8ca2849f20141629627028e161c8a087550626093c3c045198e9616d434e919c86270b8438f8375113a4a5c122889f255621dc25182c5048e0be4a57814722822dcc48b8679083245c48b2870108f209f413c96bb1702024c189862d0d2e0aaca39851890ef5c84402d2730f1714f48b846dd8a6e2c3a17cc2f90f161b74a5791410e3e4d743f1c2e12cca2b223c5d4af028e45041ba871f2a1e47d49399265165a5bac96e85490c324f9c58146dd8e06227441d8afd2aa90be6a57814722825b1c17c86dd0f0b14dc5b046dd85f219cc12382c504f20744a5781470b0e4504170832b0dba227431b46dd8e061f94b9442f9ad8e091c33985b3295e051c8a083750e3e1d2cb1782f916aa1a2c8fa889f108e59c48ce8b810d3a11dc5bd86070d5a18b40a1888685f319cc1ba871f05c21b7438882f88dbb0d7436e42f989461c0c1958247058a09e40e8871f05c20be231bd2e524e50be63f2883b24760be2163c6912cd1093e16a84190cf21d2c34b824725da093c13c81e1058d17260a3858722825b92163c67905aa09e434b92ed2ce20b1c1c994b28a331b1c21a85ff296d126e38a85c10b8a17fc1d7944d07e31324245880487631c4498383c30bfe4d6c260432f8d2a1e2a196d50f113a20ec56085912979051e8a0875507621a9c0a38780848b00f401d832284874ed49d294a6828f051c37f83b106ea09120a3c32d04860ec41ba950f1136453444f92ab113a450438f82e10e8a051c2e48327069208dc31c832f0e2a21dc33c935d2ab22c8c4f782c504f209f40f081db0122024c91283a50a32484a1d2c715098213141df8804865f543c44d92110aba149424a849716b219e428993e926322dca196c37507620cb412183b106ea543c44d914d2422227c42392ab113a450438f82e10e8a051cb6285c90692294c31686390e2a234c468867f10ee2a9433883c3260e039c55f85ff03be29e4356855908e6149421a8495241603f4264424386ea0ec4121832d8dfe09161b2950a848752ac1d895850e2a0dd4a87889d113e4aac8a0871f05c21d14121814122ca091458796c710ee3262122c16d2851090ea5583b12b0a0dd4a87889b229a227441d889f2556450438f82e10e8a0c9c1a48637048a))))) (q (q (q (ReplayFast.packedGroup 6 0x37424c800686530b1c171835704ae193432289c9139a1c54a3f92470c32174c2e893cb255a17e437683a7004a03f4079409b858e491c58c868d07a6226c3c381051536026c3bd91531989026e1638bc705ba491c58c868d07a6227494b889f108e1f6c2dd85db0e4a041454d823928fe1cfc4e589c7197e198415a886527da0a440f88c4d01321a6cb408c71020e0c7c19486b101361aba6b0d47f06a60d5437386ef05d6191432682572b9a53c41d3802495530b1c5e38725248e2c643468105153608e439f81ef25d11db6174825506b10f4e1638bc7277e45f462685630aba31c48ab8c90858f1db40e883d3069a090c64889c9139a052c0a692030e7e041454d874d070e0e146638bc716321c9411c8aa9058e35849ba8cbf0cc20ad413291710fa614f4a4a4d619632050462681770f550b1e55483d3070a2c645e38387198e1db41a5824319221cfc0828a9b1ac24d5c6269321277e501404f889f1972388c3ed926528960f449f6871500ca034c65f82c703d94d5e6b08243229232426b0c105048632440a6814b07a60e141c38cc715522c645e3834d139227349018a9b0e9a31c49158563020e3fb4725858328964dd47e882b5197d2aa60828aa915351db61e9834b048632444e489cd02960534901873f020a2a6c3a6935716ce1c549c09319094645c46628cb10df614f4333836d0e0a1db46b08cc6a6af0f4c1a68243192227244e6814b029a480c0828a9b0e9a0e1c1c28cc7178e2c649ab8cbf0b1e4dd4348937918994d5e1e9810515360d9c0738cb103a60e1458c82b5072a42a2962cf39031a3aa2554c36d06ce33143878b6687a74d5c8a08105153633141b692c50f0227344e482431922052c0a694f5004a106439f96d3279e15cc1e9869515514f3e58c8c4d26425b329bcd40519714d5e5e392c5198e050439f8c712456041c9ab8cbf0cfe20040bc8fe6a6af1cfc0828a9b1fce1dec1b68cc4a58b4b1412187af19214b165e3810515361dcc662836d0e7e31c491581071fcd49be788907f031a3f9a8f8cfd1031a3bea8f4cf07031a3f6a8c5ccb904164de26b0d35710b92bf665894f50e7e041454d8b6703d60da40e990b49103074c6e0485d90ba2f1a39fc73f16ce4e8c440473f8e7e331c1c08bc68e7f2f1c1b78afd189a567c6389141198a1c1c0828a9b06d21cfc16e837d0e56041c58c923d273a35842bb91531922224424b929495fb1dd457e844106de2f1c1be8b190d42462c15895dd00fa0d528c5d141198a32fc5e3837d163207bc8f886ef279e462c2ba83c6a317041454d86ef22a62244415889310b64aac9e7853d0dee1a0422089cd139231c42be872b020e47a48c58cb924de0f1443185ff242619c4658526f939a272426c850326f547c61b7835115fb0944440cb1906fa2f1a3a9c53d29a5090e8a08242820b220465881050ea63312082c3c7020a2d9c1b58bc70e0e220465885b315fa32fc8f8950b198e0e1ca7593a12cd61a7c58c80af2d9a31328f8c881196216cc1c0837d198e59ac58c4afd95fa1dd46634afd910232c42d99233189a2f1c9df889f10b64e84b388691163232e457e92c4a2671a8493750cf8cf246a244cc677228922060828b670e12092c8a08cc50cc60dac4408cc7178e1c9444c835126c20dbcb3e8b18913304148a08cc50b76092c4e689c905d20baca128091004a003c1e34881820a2d9c8a08cc506d62f1c33c85bb139a27241c393770dee49dc3ba91f92cda32fc34c8b1923e232e430e860103ee433a082c7152702041464882438a723312082d36d020a331465f865f0cf20dbcb05814104961d344e689c9029a052c20c920323f24e8c1c3867b16322f1c663872529b6227c44d885b108e1e1c1218cb12b0e4afc65c817923521eac626476b80ee0092082d141198a04141e3c539192104169b6960b05c61c54125874d139a2724251814d0296480c37d92330e2e59c42c7917116321dac3488583198e32e41c189cd1392272c4e39149226231340a085650f56027c9ee81b5036e2f1c44f88a103ee216c3df88992266541444081b3048208f410f83ed078e0412b83c725178d58ce3a596328c531b6c36686330c521e341a057058e2a00cc018830e90833bb40d28fbc841f00f410747458e8a2102b7ec49702921492422c8450a494f5e1b18867109f49ac95f48418ab60524208884f0ff621049eb86db0a49211642287c103655be61b296e6a4bf1c7492f56f78d2253c28f5c5af23d55bae0e38258ad8b050c1a354cd8e365332b60c66b091a106421a56bb8cae10d2b59c77f19d55a861cd8308ad27153c6245691825a13ea5cdcb9b028e2f9ab47d1372441598eb319220acd31a34b5956659806051c5de566390b2568ab2ecc25028e2f728f5c66523d54f1657a8b03278a2c9ab2dc77f161558c61e98466ac5f038c0a755d786c22992a5ec6790869502e38c96b7281652f21a2c3770689541e1b19506a8332b5c1ba8ae88ebb1d743ad86332831213e11f884e907f20fc29247f18a8a406a3e4c7c90fe120b641684da8dab0d940a195950daa4d42ae4c375178d56b633f875cab0b0ad46ea489784760d8c44b557f8c021a1a8b9c10722e555561ea94f0aa1f15dca8755438e4a541aa87c41f0a655366200822f0c4d532e34d94caa9af4f2c0f09542a96f0e1c8e2864d0edd) (ReplayFast.packedGroup 6 0x16d4662860d0c02338a662c5b30b6a578466c4cbf8dd61bd42d185a909ed08ae11581e6997336e4aa78d9e996303a4ab245e18e361c04301933d0bc1328620484929933102c1e94c91a2ca10643358435087a12441e84859970e2dd43018b7c8bc749a442c85e2990318f4a344c7186ce246262ac4a1244d31360a9814f0946006cadd4c23890211a2606c4a926c90fce20f83f297d71a7c20a847097b71a540238041082a49625e3c68b278d2d9e34c872d2c892cae1ff840908cd2c661b5832895fb0ffca1d84e900420f6a556c0cd0192405a554d3cb04ed283e02180470a01272655489c92962283c2a885652292312a554c9c9141e2aa42b1855118dd2aa64e48a0f22ee2a6e2b18565186d283e54d8a0f19092a6ea588cc30a9e452462c4a118dde576a507c54b0ac2330c8bb8c58939b19e455f49c993921ddc605854b0a9e2fd48a48bea93930e1c4e449cba4061d2c38a92d493931ebc4e4854f0ac21ddc63749c9939249ec2a58c3693931ddc93d8c4a8827104c29247ab87061eaa1e5c0470795271e32b86452d95228e20a842f074e11aa44bc0c910cb5bfc1d0485d882a0ee4b68479187020e0c56b47418e8214ec8a08ce68f1b498cae282948ebf5a2c32594c68c670b848b9429381de0542146c2930c660a3204ec68901391d063a082428eb31a3424c46318e4618c23a0c7590e8214e465047418e821d663be8ce68e831ddc67491710a7a1d04611875386f6050c343474189461ddc67491710ad2159c3a99163029a05041258c550d1632045088a0f0eb22f6c3a0817910011d4e3a98705295a33423a9caad06da199c3bb8ce922e215a462a868b0ace320439187528eb345940a5814d06a253d400780248e833154640838517b648ac59580af020e1cfe04f8eba8d0f0d9489f468586e64e6a317c777048518660539335275516ee0c38f1e87e71a7c23842c78aaa125c31882450692226c319875e84870b1c2dd4007800e3034ae482c7198a4e041218c9108320fcc6638007181a1b9438a91630a562d9c0a0853d05be0d741a19271114621721f9c2c707e5185e1fe83de878f1c8c2b1875e858f001c606824319220f1c1638a9b0cce185c58c814306ee5a649eb8b6719621c548e492d28c2f001c60682c7153608ec333862f10b6186430b462f86ca1fec44996c50c531b3c3a84619878e090c648876922e1185e1218c9122e2090c64883c72d0e31c40038c0d058e2a6c11d83650ec615dc62686190c5232e434385ff260e32c430086168c53090c64883c72d0e1a8400385f70bfa10043cb83da8c33001c60681ef178e0dcc395810723690b1e1e386190d420b1c58c46198cf20f1c1218c91058e2c64b35824707121bacb42969e858f18640038c0d06ca050cb4c834516ce49c444a82c68c330f1c32f86178eea32fa299c74b2c9614ca2fcc667112d17463948ac08b77450466243f38ee633121a3c78d068d0d1611f834487a716d42d98622878f0fcc3318cb10cce2a6c9ae8b670b660f4c65f85bb163259c41e345bb800e30341af82df07e6198c65883d3197e331ca148721193232e21f9c007181a0d946638007181a57241e98cbf198e001c60683f30c661a14314868b197231345e382e10e4a478c31792710e0a22544518cb1229659ec2b18c7087e7331c0038c0d09320fcc44591372e0e47d21f9c007181a08ec54d949307e62d9a24cc75909321b3ca134499a3ea1b243ac43d3998e2f1c33f8007181a0dd439291f5113645343c383cf16ce0f4c54d83f3800e30341b282c687a70d8ca9b43298cbe1d42163d2bf26ba32c20f8c6cf068d04162fe85f70752567204ec371093607dc959828e8137091c8994007939a27240828a9b0e7e0b1c923947f16322f1c0038cc7070e1dcc1a98cc505c62bf45b38d6106d2462a003c10515360b1c9238b1904722f1c39f868d000e32e40fb809b05c60d5c326865707a6227ca0287db10b6313414a88650bc6025c65f83c524b1026e1638bc716ce0b749238b19000e32e40fb947f04161c943468105153608e439f809d252e0c8c1e9889f0fb60a544328199197e026c810409d858e491c58c868d113a0f4a04dc77b06d23312003c2c7248e51fc003809b013a2d9c17183570c9a07c41f983290bf10fce38a93cb0406089c1854329858e0b8c38a810528fe07d41c9830a83eb08bc0f341f1858e2f1c04e8b6705c627244e6871525ee31c40838563248e2c6434683d3113a20ac39283c503ea136a04ec2c7248e2c6434683d3113e1f6c955889d020a2a6c0038cb10b5e2f1c3928741139a272416e870924264a542ff809d03e21cc463881f5892e44c464841f1858e491c58c873f020a2a6c95685f7197e1a6c9f68c4c813b001c6588709020a2a6c33282c7248e2c6434683d3113e4aac0e985c524260fcc5e382dd113a4a5c3ed85db0e4a51fc39f89cb138e07bc1018aa910ca0c8c18e820d0132185c08d87908137001c65882c728fe1cfc0828a9b06a60d5437782e30c9a53dc5b381d306ce42d2003c5bb0bb60b1c5e38725248e2c643468105153608e4a3f873f139a27244e589c707a6227c44e87db108e20ac04d8b670e2a0b8c97b835718e256fc32682570ac6041c1948cbf0cc20ad443293ed0d621abc14881ef03ea07c462683f70bfe185404e85f907aa1f841e2802509b6)) (q (ReplayFast.packedGroup 6 0xf9406080b7017a368c6928cff025a5004a16810b01d236048ab8aaa87cb0cfc6f088810536358c1ca8dd3043a2e242d98b750cc61c145a883e50fbe5a3415f43e5867e37841ca8dd3043a4eec6a38121123e246c2d987a50c0a1e4c6f983e507a603dc03480dd0215181648d8b750c0a1e4a14dc881067e378437b85b30b6a16e4371803b0632046c6e5820704160a8c14d9183041a08a46928dd3061637cc05b891b16ea334430282c091030cfc2da85b905da22046e5820704160a8c8c180691a4a35144fa8d630332469c6c049f581c2042a440c33f1bc20cac17685b30b720c646b18881021601a409581e92aa52206176833f1bc216cc2da85b90b6e038407495531b0254bc0f48df300da17746f583dd07be455c65481491855184630884870dee22044fa9361144b28945c4836516a12aae0a48b62944b0dac1ae8c2c93eb2cd41b58aca93534a8461689a91711220619f85b30b6a16e4aa5877b03d6187463e8dfb072a3712308c487067e1bdc371830b110207d62da86e3067e1bdc18591830c8e19442d985b90c224acc0fa8a2506ca0d845218ab705521df41cb8a9f231627d2512ca2514860db4514d14116692896371833f0dee0c2c2d985b903ea4acc2da91830c8e19449b082a914e24cf43bd877d072e304463e89f5837236e2308c5b50dc60cfc37b830b2306074418697050c8e194431f85b90b6e552c0f0861104fa52cc1ab88fd055601d407e802491fb2cd41b28aec8c23552c2d985b505660b1416a8b25166a2cbca13866319ce1842440c5b52306191c32885b30b72015c02088fd03ce0b141554611abee56f22f0c5b50bc233942438b29067e1bdc37186111bc222044fa830d25c627c69dd89f093eb16d455585b3199e16e40f592b116f922062da833f1bc21bdc9b08b4b1412283432386510b6618fc2dc85b70dc60b1413c827d2306372c1558319285a01d46b18025277603a41868d8103d205240348c9f22ae0442308c5b50dee4d84304c3651695178624385b516521bdc2d9954b15564d843bd8b4b0c3a31f41b08df2892b074c6de4487890e16d42dc8283041616cc24a86090d1207dc6e68395072e36744408c19185a184438281d110ae309c3bf8c2b1822164c2f048819b96371c32886f706ae27d4440817519f522066e5833f1b921bdc2d985b90dc62204505830d03d6295412e8dba9417544c02983d093eb1bdc32883571b9618fc13e81711a864eeca898d5d0082063468f488185da54f4aa84609892a121c2da86470c9e194437b863f141a28245a58ce50c1222024f8cd630632372a440c5b50b66333c32886f70b7247149bb8b7d155607ac44048598ca21bdc1ca83508c130d5c9168539193d12562da85b90506082c2d9954b0ef631f430e8dd11bf607dc1ca8aab2d6a337a243c33f0dee16cc2da86e3090e182424a954b0ef62aac42c8cdf0c3a0c2c15a92b31bbd182619e85b50b720a0c10581f70c11125617085b50b66333c6728365109e125242cc5b30b6a333c55592f716f918466dd833f0ca21bdc2d9863f0dc6372c13c830b19d118261c68dcc890f16d42dc828304160cfc2d98c7d198a1dfc3bd92e9090e37246e68221072a0e5c6e38d9d1b96030409286110c12289466c8a2919da181442c46098c0618244f889f510b2336a308ccc50b6616d45038a0b199e338c672861110b30d8c93c44878b6a07dc29d8ce4867f16cc2da93c707260cfca348c991bae0dc46f38dcd090e0ce409a951910b2352417a8dc09baf0cfc323839b0ca24f1c1c982a90b6616d45948b250c062cca64cc33f0dee19441c983510b6616d460c8b4b0c0630aa243d4690dee19441c983510c8e0e6c9e382a90b6a504ca1d8de7067e31f41c985b50c8e0e6c32893c705521bdc1a8941328d250ec6eb82871a4e07dc9cd93ab193218fc363877b19ca0d8c1af8aab16fa4b5413e9227090e5512a34c33f0b6616d45ea8bd90c062f8aa1dc3712735504e19f8647073619449e38393055216cc2da8b29164a180ca09539b969607dc576433f8dee19441c983510c8e0e6c9e382a9073a32642da8dd11be6377c6dc8dfb27560a145768adb11f60cfc18d8d991aea03a490180772735509e2d985b516522cbc3008b24a827338c5f181f7166549062b6950924814f5e9eb8e04a79f4f3c6d64c7d998a16cc2da874118fa337aa08d41107f20fdc7065411a82638629ebce130bba373a9e7cd9d0bba36e29e3c5b50b7254029d5c945141a07dc47e539b82ea34329bcd1731b714d965f28b4306be2e6264cc23519324ab48ad5357a67a2adc1b28a70a67b0d841b68c2ca5ef484cb5593fc860b0c1404a5259a4b205bc0ae8d3aa31716cc2da918b154d4ba62d985b528214ace2d985b9045533a69508ce917114a8695992a0a5ab194431f82d504f14ace1b4836316a14ab62d985b5046a101c311529599ee367c12f8d9aa4cb2e2429c8b62a4b3476469f4dc58c7e194413c8ddf0dc61bdc1858de51b8a37cc177825d14a9023601986f70dc60c34070808ca44f00cc328863f04fa0784069806ea3eb16d42db84e907bd456e327863f08690236901863f0b6e5264046915aa3c70da4958518b956a180c5555173aa72366a899c463239533a666d81d3156d33462d985b519a1339e341867d165133465ba860116f9331e063806e998b) (q (ReplayFast.packedGroup 6 0x14e42908803002e30ec00288212a961dc43bc879d14e607ac61b80a10cca08e433f92a90b6132662918aab034234ec0bf8d809557365455581671aa12aae6ca842f1c1e1bac37a84bb09ee38540cc94ff2a7d111e21784471b1a05b46f644478b6a11048e584451b1605b46f5412b812e148c323864f0b6a04ac5558c9919c610bc23691cb088e1bac6718cc50dea16d429186470c9e025c217846d239614041f7954b19ce33a466f81eb072e1dba674cd5102fe37ba66fc7550b6a148c8e58cdf0dea193c29585a90abd339e323864f012e11b437a852b185e14e461d4ce399c633c40c08d4699c705f40bf8cfe8abf07ac37586f50b6a472c280929f253a157a223c4471c1e11147044cdfaa2a337c26784d11ad1337e70384d51add334609693f0998b010c074876a941710bc5054aab8256148c37a86e3198a13142178aab0b33166406b8ccf827606fa662c12b19321bd437184c50c9e18fc2ce813b0876327e06781be867f16cc2da833e993304ac63ecd3f02fe368a60cc6f50dc61312555cd3f141705f467b412b8a4600d431f84bb01c604ac5558a0b1832577c9014c199b6236d404b86470c9e010c023899f1ab211ac9528dac9417038c327863f0266469c21d95df1416053c1cb936c9653038c31f95df02a12aae2178aab1a1206046f74aab8b3e27d460c4449826606fa095c53d0c9e1bd42958aab0a7a148c25d85b30c7e16d45ef84730256587c24691cb224a16ac6da8dad0892133c6198c35186e197433e94a5187104ae201853d0c9e1bd429584bb0b6a04ac8e59125165211246d68e0701ae1624249855f0eea07aa095c53d0976025c37586470c9e1bd42da8471090a479427d812b037e306667b81811b452ca629e864f0dea14ac07191251832162459494f31b6930666188557187d2ca629e864f0dea14ac31f853b0a6e2ca25efc64f0c7e10ea223c447089238125ecc5a522b5148e31f864f086a27c42d28522933f1bac37a8043008e13f2440c99f138614d4502460580824f02291cbd91b5622046a586050dea193c29884871a52038c29186e3031a359cab884c097b322046a5864f0c7e04cc9c581be96eb04dc204851c93eb04cc97d49f18dea1b8c26046058b6616d44f886050c3a380c4fa85b30b6a32da592c0e124051816302864f0c7e1afc21a460593e21814701877b0b6616d429b85391976180c65949f58a6e18124f8c605135f14dc121461185da5422302c611132a22046a5864f0dea18fc37184c1026e10d421e80d32a2618146c446118c9e18fc4f888811a961b8c37a8611098204dc327863f1a0614ec4d79513086a3624069860582c22dd2291c64f0c7e10f470089f51b12148c32786f50a5622046a580310dd618fc2da85b90b6e2c9402080752aea0094aa5843501c2359c3028b7d0a020ff4a9d4b7d98be14ec6344b75837e36aa5a8d1f509812ca6a298c46964b27d46c48e01034234a24fac64f0dea14ac4408d4b13ea340c555d2cb2a2529c6327863f087927d6327863f13e3022421e44878082121a48fc5b50b6e185a48dc0c9037d1dae2dc85b7005e1daa42fc225053a217a47ec29f2669220607a88578dea1b8c2644605899a16d42db84d109aa37fc6048dfc867f08cc3608620853702d40608d2083eb180c300874083d70a6c302885703ea0dbc328863f06e60df4576833f03d60b1413c41eb853607d442b860506e62d440f5832b1855215e14d836f0ca21bdc1a8433f8c8e19442da91832aae0aa20fac8810b6a16e4105829b0c0a0cfc18a83171aba010c42b81f51b95215e302837d05351e963828856867f16d444085b904160cfc6e4865105360dbc8e2860528761e9447e8de091030a6c1b7833f0c8e194437b85b50dc6220415491830615220614d836f067e0b1444044958d5e47fc19441eb94e216cc60c833f0b7207ac24a8b509103191c32886f70dc64b8c18592b305511e96aa5860505360cfc2d985b50f4a1dec30e8c7d25c6379418a8dd08f4b16e4aa585b303d6181414d833f0b6a1dec30e8c7d1bca0c546e885e11b89181619f86f70dc61814440954b14ce4acc42c830b0f4a2e641ad8b4291032f943028859173222045ef82d514ce4acc1b187a49103181442c85b517b2220456d86890b662f545f2866305660cfc37b86e30c021abc436886b101a1e1cade92bf03a20c2c9b248818c0a0cfc37b86e3058a299c959885906164d943d2c5b317aa0cfc37b86e306162202302c5b517b216cc5ea891b17ca2f8c30186050f4a377c14d836f0c8e19441548dd1050a2b6a302d1830c09246e3d2829b06de0cfc32386510b6a552c3bd8a6717be31f46ef82b515b60aa48c18dc48f4b16cc2da87a517ca1dec30e47a5923616cc2da877f0c390a6e2d9829b0c222f942da8be30f4a18743bf891b8a762f2a302c5b317aa0cfc32886f70c7e1b8c3024881a5622d0a3d2c5b505362f642d98bd50c0637ec1cb8df302f236e2308c63f2a91181613c830b14ce478c5a145e18b6a16e41128206890f00c42dc85b700fa038c01243e58cbe198c66a430da5ee2ada14dc4870c7e1b8c2f086111bce451419f8de10dee0a6c186832b26c22cca186c33f061a1bdc9b08aca861b1bdc6f085b50dc60c2c186918313e10a6e19f86f70dc60a6c6b183e527760c321f2c8810536358c5a883951ba6) (ReplayFast.packedGroup 6 0x1bdc2da8d7d1af6362c04581c300a2177440b876f06b236145a587cd03d60de4a3e41f583e602c40fa8d948537102c2d841f58312029c14f8df683e703040fa829b0186376c0f98191285a116c6ee41f39abe3314a958d7f0316377207bcd991a6e51dc70d4051853e029a002c52300a212ec00280f702f2351a07bc173000902362d985b92a8250249574051800a05dc028800502f233fa028c0050a4610bc02880c302f237b2028c6f50dc6131419f8523085e0014323864f07c6121c6629513008e267c23580511a6e0234401895880a3011c66281f3282254c407b843f00a22064413847f1c1a38146b584d30a15014601b85b30abe180c30588a700a1157e01b85b30b6a2784454861300a110fe2d985b50c1a181c4f040f7808e33140f994112a6203dc40c88270a2238346988e07088a11ea07bc64f0c8e011c2358045006e33140f994110c7e16d421f86c72a82014445288ab115203dc9eb443f998a07cc2d985b928124abc0288179005636fa1e9c16107a510a60218b2487c700141f183d382f2360219fc5231832001421795310b6a0cfc09383d3008e472c8f29513088213341fd81611b190fee1fa847b250e142a1e9c0050a46101c60c83fb07a6015ca8981611b150fee19f8523080e3064002842f2a620f8c1e983eb007e049c02b820d045e544c6bd802b0f2a133426994ff1aa90f8e0b08004867f148c2038c19000a08d4a8981611b2108d602b83d283eb030405d8cfc83e7049c08c8d6e83ab061467a40fb89a61e5207bc6ab1a4211146ec40dd818634b2046ce192ace382a002c52301ba0014064808d0b521dc2046c0170192010437586470c9e1bd437b863f0b6a1b8c0df85ab0b460e7c1ce80f708ce0fec8f284fb098a10ec9209575011a0c2a07bc64f0c7e50b421d40e18b6a2db453981f50c1a2dda002c0dd000a148c0708d0f02fe3492070c64f0dea2aac07b80e10a56168c3b840f7955604cc07b81f30ef103de65f81be81c316d48f283971a4e03dc0708d1481ef04cc37586470c9e2ca4214879d0b5634cc3b784710abd03860cd94ff1a21037600285230dea1b8c68c81d5080e038419f92ad01ba282c26240dd8a46001468c80e103aa101c1e98da11b3e08746d880c51a7e048401485b7080e010401a864f0c7e16e4114822f1b3a366ca8b803d01f636d421d8075004a037407b87a70f5249543f983e3063247d46ac40fb8a063062070c5b703aa010401a864f0c7e16e425d8db50c2236c421d83f5018e01d401280e101f603f46ac920d2a5e04741068235045208cc6cd8da11b3a367c01583190386031421f41d596fe0752308c42f16fa33da0eacdb91862366c10d802b008200d42da85b91b620fdc3c784bb1b6a2cdc6cf8cb9186a03145eb87c727863564070920300ea4a54a808d9d0c2207525ebc0c5104612ec6da859108fd2cde3c784bb1b6a36c46dc8041006a16d42dc85b710be367459b80bf19ee01d4012859101c235641cd8da10e6e0c641218bd70b5a44cc9e74b379862366c42f8d9d0386032c3c784bb1b6a36e46d883f7043600ac02080350b7216dc59b8cf700ea00940708d59023a10fc18d83191b4e0e4c6d04b3781122f7a3c7cdb91b620fdc69f878f19ee02fc59b8c330242048c6d093a51b6930ce6188d9b10be36740e18db9043600ac01a91d910be3674065804100fa32c46ac843f063623f46d34b379b621e3c67b80bf1a7e36e41fb8c311b36086c0158041006a191c328863f1b3e32e4363929504f6232459b8cb11ab2045c93c4b37a4b233da3c7cd3f008200d43c78117166e35623c7c041006a34fc6d88db91862366c10d878f018a367caae829f0f462cde65881671aed1e8e6d38d9b10be36740e18075018e34fc32886f70dc6356418d81f91b460c441a887c305ea55841b08b368f1f36e46188d9b043600ac6d883f7187e1e4c411878f0f4601042db85b9006a01d401280dd1a7e191c2d9863f0b6a306407b95172aea4e94aa58c3319721b1c66e853b08fd30fe37a86e3007e00ec6d68d5907f647d42624c31986231f261acda11b721cdc6194c31986236846dc8b7f0c9e16cc31f85b9097636d439b8c33281210ea619c6470c7e32e4363874098632dfc11695471832010401a864f0c7e101409e8cc708752dfe505842f19ee1bd437184c516fb121c0b58d76941712ec5058d3e9557193c31f80d729c929ce2da8b7f16d9208632e94a49007384c2228e0a8f3b16844fa47798c8e193c2da91cb08da47942b6863f29ca1dc2214ccd101ae1bac37a84bb085213da3b8c017037d16c62d985b50b611b0e2d38cce8b631b0c961459d8ade06fa095c77f037d001609580050a6735dc0b68da2800b04ac002853319ea06046c0453382da05ac67f44cf8632249a00bc0350dea01a402a80630276005a223c53716f9001604b85230c8e193c2da80cf085e00148e591e508da15b4a948533037d001609580050a46193c2178647012e11ac22386f50c7e1b8c29884cf0b3a4514290c521187e14e46274533806a1bd40348055002f0e9400b45218a7614dc62344cf819e1bd437184c50266168c0df40178dea1b8c1df84c50266562c08040058a4610bc2238aab193212ec0d086f50dd613dc37b86e30a66193c323809708d616cc2da8d911b16363426780b90b1630cc61a8c2f1862)))) (q (q (ReplayFast.packedGroup 6 0xe3e38c8031006a27444f688d112e61c042a68bc7113e2274955883b24261ce492f89190a06262c38a92da867f14f48b8833e83d70e3c0f586128c2300c401780350c21184e3058031005e00d43c086118986169421b460b80ba00c4017803500c21c3426184c9086e1284a24460580ba016c019803500be01842ff860d0bae4a0a0f5c38f0d2e17c43868a2f03d6178495d89b30a6a27622f8c05d006200d403084c309924aeca5045e3806600d438886690bb117864e3858e898f098485643e380ba00c401a80610dbe131a1c7c389071e161c02e8031006a01842f0805b2b3e0e3c2c3802f006a01843ba83e28bc31474261438f871e00c401a936107471b9c2af438f871e1ddc02e805b037e002c004894b029e050c1b28031005e4af21c7c38f0eee1dcc4e8438f80ba016c018802f001601842c381bf07121dcc50f81b9071e1474087898b0a0a152c7b38e6d211a3ef48508163034a40641d18eec871f06e41c4805d00b6161c0df800b001201841c796870eea25cc4d581511426124c23b8145202d131e376872f0a3a131a2eec1a103323efa2dbceef033a3aca2d8d04f05ea41c22afc6f90991156636f86ed0991155637c84c68a47404c9fb8fb689ab38d47af815d1e91121e0928f8088cb098c457445f929e0a5c4aa443f92620a5c49f44298cc6199c45e43e3892610da1d9c93f12320cac50f43a380b6002c00493f90aee02a21c7c3892b3d0a9615289930a9a256a19fc91d1216150c48442a58a8615644b042a3931e00bc01a923b0546255c4bd854d2d8225fa151c2a30aaa154c4bb42a3931e15644ab429b806200d428984c2852f1c2c337427b8aba15944ae4081807a00e4a388fcf1d8a020413d829b1ca20a8c3358671236e0a7c7e29007054a3f6412f88c9117e0a5c2de8fff085a3fe2152c0cb2d290a8e33c80808537020433c829a853f08a420085ef0c410a6e01c95751d8909ee01c8ec5007a3f3c14e80810c8a09ec8c1829b04ee031c03a9188853700f47e7827b23063f1401c8ec5053a3f6414d825f2aea394214dc29b04f600e4762803d1f9e0a8c040863d28e22314464829f11ae1dbc39788cd2332181c803429f807a00fc2f1429b8cd6020213dc0810cd651c401e8fcf0bde401c01c8ec5054651bc7fa829d1fb20204322863d1ae635c414d86ab1ffe03341fe8457092610c42d58e5102ee3efa040c0391d8a00f47e794711ae635c40408067019603347ff827b05420a8c15280a31fea1964ab992f1200e1b1ca378297053724e41c08a1884f700e47628081019a3ffc0638e5101963f64032803d1f9e51c410182092796072c2f885ef1f8a09ec80386c704be232414bc2970d563f62040d471007a3f3c6b980391d8a0a6c0408d7108ca356a040c0ab003a006c03f80812376590c1ee429b80723b1401e8fcf28e235cc6b882a128f2117c0544297807a3f3c01c8ec51ae235cca38829f052e0a6a14fc6a7007a3f3c01c8ec5053a089406582db04e639447f68175073e3efa14dc29d08be55a42f8917a83fb0a1c15f41f98d560fdc16041f580ca01a4a9a809483e7474c9ea820283af12d425e86fa83ab0bcc7c641558aee45c206ec60d0cfe198c38c924b113e0ed4a0f92ab29750126024804b0b5601240588ccf011700141d789f0809718fc3278005075e10d2024c04b0a6601440258005075e16cc2da85b9009236c406e876b011601140238d19016e367ca04829b26f24f3c4f040dd800a038c06e40f7800a03761d78856809301440258049016216cc2dc80b9018a34646cf8487281223f43d1408b805e16e42db860480a300141d78a70809702ec05a804b1a0e33bc0288cf303aa51dc0c88d0880a302ec02581f31a0e0a6c68680b519de217c67d80f71a0a1774045804119620142045c0050b6616d401989df0b7a33e2028c0bb009607cc05a8cef1a0e33d40c48d01053e560c0c58d08809707cc06180b100960374020807510be37b46e7808b02aa363402881891be905562dc85b32812370ca898d4f2ac2096ca25408b8186012c2dc81f30b6650246e180dd10be373c0e18075009202c43e181551ad607e404583191bea0e3c6f14155805e3314214954c81170124058831b03f1012e0f985e1016a022c02581f51a5600140f9829b1a6e16e42d994091a3a16f468f85dd073634c469b85b30b6a348c39b8cca809702d404581f51a5600140f9829b1a6e16e42d994091a3a16f401780b10b6a10240258d110bc2347c2ee89e102aa348c18c8bcc8097102400280b5011607d469583a303e60a6c69b85b90b66502468e85bd005e02c4021813102aa01bc69182251a3e1774025880b0765012e0e1804b00921f343e587e103fa075c195861483eb00140f9829b016a022c69b85b90b66502468e85bd0162247c1fe81f508aa34cc0238005075e1bd4371858d16a200bc37586470dea16cc68884fb02aa348c2f08d1f063258145e0408b811603de22b81f4811707cc04580050082544c37a9477198a050442f829b0b7216cca0480b50dd616d428080f702e634e46a88d411a8635342de85dd09aa31da07bcd75032203da163c72505c20b1a0fac5b50b6e4382045c0750116499c0f9408b80ea07cc14d845b03ea022c0c58d98811716e40f985b3281201d4220845b08ae07d4058818b10be001437586470ca2) (ReplayFast.packedGroup 6 0x245415189130cbe00cc38e85050c6e039c48642a3800e0a8c3ba8a26854700bc019886f000e0a8c3ba88d50c16001c517836903d623ec02e805b001a00cc02f80610406250c19d832b2162430c0e981f725061dc450442a3800e1dd448e409d847e027214bc70927a107560ea90fb05ea3e0a003c38f054a001c19f89150cee5564125895306ba0a8c1c782a5000e19dcaac824b12a60de414b89e7076a1d0432e864d046e589c159833f122a1a342eb88790e2e1c843fd93a913fd0a9600388cb05460ed41528007056a1d0221fc913056a22ba152c33f000e245400388cb076a0e3c00382a500b607ac02f82db0066074c1b390a8854b0a5c4f34007867e0e3c14b83b5054607ac02e805b005e00cc02f82a50676001c16d843f13c622f448682b50656435c85382631cf910fe1da82a30e0210fc22f82b52b3222ba22fc05f00ba0cec01780331226231c0e9832b21620984739443f80b60ed40f5805f05b60a8c910889d1076017419d837f0e322bcc48988c706561262003c2a5028e0a8c1bf833f071e001c33b96272ab20acc12585f115e6117a152c38f0baa10fc33b82a4887f0e3c00382a30d1a0cfc38c805f076a018414b86270c22016c0f582db0c2a10fc01780330e02197430690af29363a1c87582ef08c918561da89368c230ed449b82b32c4e0a8c15a88b08bab017c1da8061071e0a5c3138719067e0a8c0038031006617c42ea82b3056a589c31088b3115e1c0430683790bae56ac17782f11edd17c638c83b5054625442f889128bab0e3c14b8719067e0a8c00385d508be24342f8c35d0bad175602f83b500c20e3c14b86270e320a8c34680310e0219743068af30d5e526c1bc886d120220340ea85c0867f0ed4151868d000e00c4019833f0f1e0c2419285d50e3217c449b843f11621c0432e860d056a526a2f8c3b50546001c1bf814712a222ccb56845e8bab1e3c19f82a30d1a232c49e895306c25b0a1c7c007071e1e3c49f8955028e287a1c7c007123218541c783b503d6016c019805f0baa234416d8c71215117560038a1f0e060ed450982a3006600d42f889ed0ce618442ea4615800e0ed450982a3056610a2308c5ff2b2e24fa1c7c007076a284c15181eb00b600c4019803500be0e3c16d839b0612246450f87190e0617c44f686730baa55642ff824b12aa0de42eb82ef2b5517c638180072b3224fa2f1c67908710e3e00383b514260a8c1c78429856a178a1c7c0070546287c1c7842910d10e3e2f88007076a284c151868d0d5e17841c745f1800e0ed450986610bc7589c46845e18d5e17fc2f845bd85ea0bcc7444429ad1e24fa1dac77b000e10a42de8919076a17840e985e313d91786003877b085216f402e803300be0cec1d990b08853001c3bd83b5006200cc50f85e112321c548b484288bc3001c1768c708baf0b7ca1445bd85460ed411c868d000e1e3c49f946d12a9126638080330bc2429c2de873a876b001c01780330ef621bc468433f806200ccb509626854707ac003860b11e9075617781d484ff0de419f4007800e1a9c308874f2dc9001e00382a304fe4aec9af83b484ff00bc019827f24e50a8e15180070066244c46380e70cf2278c331849903d623bc1bf8936893307ac477959312a20a9612595588547001c15282a2876b22d429a88b8867f08fc3ac42a5805e00cc437870b11610a8e003870b126d001e0f58033000e0a8c47780e713c61c14960878f12a10a8e2f181eb0f1e0a8c47588e111ba1c1430a42a38cce096c3aa868d04724aec15182a5258e0d8c24c42a5929614d44a342a3806a3242003c66703d60a8c392800711de244c1bf868d0e0e5afa003c1eb006600d43d18007067e454c16e832b06d2224444587e5107644dc17b97232442074c2ff85d711d5001e017803524764aec00342a3926e0cfc95d9153111644dc3aa802f006a48ec003892324022f1c151853d181a0a9219fc6670eaa07ac46c89150d1a4aec19f836d07691e8e37f870712291dc633487708f1f00c401987798e2a45a23b8c033006a1f8a3b5c1eb001a25b44c2968313f51c2e38a8031005e00cc385814722d222cc43789508e1700bc019874110de232a337d175226e15441bd875c8c43234414b88bc8c2b1c94a8346138cfe1aba2f8c033006a175a2f0c02f006600d48598e8b04be4362225c2ad23a60a9a214c955028e24fa1c7c9ed0c1a284a0f5c61103d61d5402d802f006600d403080e70c161e041668697256a48ec3358007071e17fc3638429137627b429a8997083255aa214c5ff0cd600bc01a923b256a00cc07381eb0c06112c21485e112d62704461854d0d1614d41da899d06c61064b648b4a8bc34ad401980e70bfe180c22584290d2e00bc01a923b03d616d42f085f1028e24b429a89288be307ac152853912b622d44a3868b27460ed41b48908889719ac16686970d8e11cc0178035247607ac4e88973140615343458bc70b6a227c2f0893f103a26ac0a3841112aa112c1288385274d001e3058a1f000e016c017803500c214d44d284192ad610da1c7c02f006a48ec305803301ce0e3c214861312c222e434585f1138e1b8c38a858f12160a941b483b48c2700cc073860b005e00d491d838f0dfe1c6401886130e72140c2614613805e00d491d887d226e14d42f889c70dc6163c1528bc712b5)) (q (ReplayFast.packedGroup 6 0x10d434d8a0d0d2a286c4ed805500a6015c02c85910b2a28ac89e851d0c0e06fc85145d78932192c020804704f60d3c21a86950d3626445068a1b13b6015402b8059145644f428e86070a0a44aa24cc041008e09ec22fc41508d50d3e31e864308d509ee13d834f228228ca1a7c27b0a76276a13dc45f0bae153413d80470be210648a088110c2a188424c85830a4e164431b8445212a36b41a746378932149c0208d191dda0d3e27184190e96015402980130022015c111814f097212cc8c2834b069e0cec3c0858f0d6e0e82310c45f0b2a17c230ac05500a606fa308c0470082010c759860b888a3ee2302c193034a3eea2f8c27b083220448a085d70be2027c22f805300260044111814f075e001430292450f01181629d88f88be3117c020805500a606fc0dc8eea8bc7084499381fc8bc31b7c37284fc8baf117c29d914112e9157e20c924288bf09ec8b8845f0b0513d638c94b52d45117e25489630d16159402a8053008e0114008804300ae016420c9243251a117c27e873128ca24bc12189c3028e45f43808603113e4aac42d95a309ea2534474863d0c8a0e14aee44f58832015402980130022594421a83af02020254a2a930913a9117e02a805700a6016420c9243251a1594281845f0486502c4e2445f883245948b8874b00260044020866b2ca210d41d784bb097200148e0845f2ce2053c474834b013e0e0c403817f1e21117e0298011012909ee2c0845f04f613d44ca89630822157c24c85d7246a227444d883b242217840238043031a3fec2228ffe8bc3265402380450082010c77c8ec5030a149436686d3092e260427c850304864e5c49745d78082010c2eac193031e3b122afc047008a01041cf8397222e0a9c1c188e889eb157c13d8047008a010427a895d0a6a25d22afc27b0ef6157c2ea883312e21c644b7832d12cd17561c089248abf011c022804109eb13d424c839f072e0a9c88b83810706237a27ac04100861654793818d1ffd12660238041213a3bbc222909688cb164484e445f93b6114e29b89b6887f101c1e18622885312049858469292e518a1d9c00704aa4a2a0f8c23b06c607c43a8438f81d2530c99a430f8e2a0c3a18ec4e5271d0c2e097810b022213d4a44407f88a602b4054849300fe1a5c97a42f7a46e147217ac65d0cbe2f4a152c42f09850a8e3a682e329a90a6e03380650c490a5e32e871d0a0a18da132c83b252e1c7c1959723063a17fcb1241eb858a4f5415391d12871043e3308239056a0992043c2dd06560a5a030c7150615017e03b95fa80bb094c052808680b70944154403584ee09f40e381e880670e4c9bb4031a0ee3b8c2229074800f001c38a8031006a157cb44402f9d4a3dc41458f7a80133c14879828b2181001e02d806100120a8c0038777005d001e00482a300b60184003802f892600bc01a8436801b195c21c4007800e0a8c50b82a5001a224441d860b000e28bc3838007006200d414d84c3144e263c28186050e3a1ce2006c0070546285c3058a2f054a002e3838b188013001c0f5800911f60a8c50b800d11aa0ad400582a4801b001c004860b145e003429d89d8801b00bc01a8481082a178a005c60b000e28bc32f81eb11f61a0c8a992e7112627cc42385e0801307ac005800911e1002e004838f05ea0acc15a9627119500261c782f500120acc30581eb085223d2004c033054a0bd415981eb00ba002c00483872c4e567c456810f11c60da48a988910fca0a9438181eb00ba00bc02f833b11ba0b74195810705ee097c7244009871e00240f5805b014e00cc17a82b3056a0e1cb1382a503d60174006805f04060cec458832b06fa0eca1f1c65f2d3100ce1c782f50566182c0f5802f00660f8c47a82b504ee23421f1c38f0cbe0a9438182f503d610fc16e83e311c20d7c1b996e687c7197c21f82b3005e00cc15a83e304ee22ca21fc1eb11ba5a6449043e386e2564a1c7c38f05461d043058a1303d623bc17a8441054a017402d8009001a017c0538203126e0cec16e832b0e3e0ecc1c3895106be4f6c56087f90fd61daa1d9cf09050e43121c7c2a303d623bc1be893685eb110415282a303d60bd41c7836f076623bc1c3893712a24e541af93db013a1fe43b59297020e1cac18f83b586561d021d9c2f50cbe0e3c1b782a50e0e07ac1d983b5070e237447082dd06be5b9a1dac65f06de1c1cac9868303d6003402f838704062484195871f2c0e526c5a585ff2c590ece1b781eb11e2564c1c38952871f1ddcacf805d00c21474018803509850cfe0c981a51f610bd630583b30c160a8c509860b03d623d402e800b05ea15e44c5810f0ed224fc1be81071fa60e6c7ee42f58c1600240f5805b014e23d4341869f00ba002c17a836f070e24fc0858955067e280c3968809072641ea19fc7292b8d0bd63b7877707c50a96151891303d623643058919000e247402d800900c21ddc48580a7067e0bd4249890308ee027c2a78535054a3c9c484857512090cfe0f588d90c162464003891d05460174005800d00be0e541c383932c4e080c47f810b120210fc94892f285eb001c48e87771216182c48c891500ba002c030959f120a1474087850505ea1cb4b42853512110bd600481eb00b6029c48a82a31226017c03089110c4a181c88f8f2d034a4012152c007123a1ddc485860b1232) (q (ReplayFast.packedGroup 6 0xe5c7ac48fd872601822a4c5490a8631a247dd7170989093e123824e91eb0184172820291e31c4426248ef819255b224cc35f093107e610f81f891db1bbc403c74b100d23ae12883850559230696c955d2ccd17b62f6918291530ad4af948738202007c0f2481f914a0eb23e9c6710e9a19648fc825725ba0092133c66104cd19be03b814e8c1349ac19445c385d6107217dc65d05f50f3e2b18107243a158c8be434586ca0d1217dc02b005a18042e141f183e2450450041f18c1207c4460836d04d6277429d881e84d7198c95f92a70fa507c60f8826b05f62d2c9d18385248e07ac40b930e85f714ec4df802b005219bc487870706be0b7c17d87e511220f3c3bf89f88cdf09acb6389dd0cc61c143e9880d11220d943a8426b84d614ec3bf89be84d727f413587770a7626fa135c9f90cbe23b40f88969140e1a9438c826b113e4aac3e989dd0cde14e423b899b103f52b44df466f8cbe07c44b4826b113e4aac3e989dd108e0e0c2b2809f0d1e207c356840f0bfe47b49da8b4b2d32243a135c565070656b20f8c1f113f21a5401680050a72266c2c784830cd6105413588a9086a0f0c1dc9177094645944ee89bf18360ecc33187d3140e2d2c337884a8fa700ac01687050b8909ae13586098a72266a135c1f113f200b4002836d118248cc30441f190e62d2c1b2802d000a1a9c4398b4b11d6266c3a5865f082a07c4460948511da09fc0aa8a0683e3009c0158363047609ac3e987d522ea224c0f8814122a121ce01680050e9a23c44498873065223bc476948511820da49d1890e91df23c444f8415005a001447788c123f21a7c5039221126923be478889310e60db41944873882a197c01680050e0a1c1c4ee890f0ce24d7440188c111da23bc439826691e310540168005108e23c438289dd0ce223bc40188ec91e31f5495584150cbe00b4002802b0b8a2774338880311da099c46091ab26ba1a7c4878a0706d624d41bf950a84cf009c015826691df1a0c32f8707121e4c1c9ae85ff2d5e2302475c36511d649c444a88f091d727e432f8027005623ac47688ef118208ec13587d5112623c695f89dd0a6a4c544df48ef805a0014a4287492602281a475c49b1269001e0038d6091d3001c4e543cb800e0f2a472c0071899238e0039406874b001c1d248e1800e4f7a197c007065d0f5e00383d68777001c1dd48df800e5ba246ec0072b751c4e00387128913001c24448d9800e46e246bc00722bd2356003940291a3001c94740d9800e0362466c007299d232e00394989193001c9b548c7800e52fa462c0072845230e003937a917f001c94248bd800e49da45dc007225d22e600391ce916b001c94048b3800e475a458c00722611076003841c915f001c90748ad800e482a452c0072449225e00392028c3f001c30f4025800e0092037c00700dd220e3a6874b02a503ee08e80fa9103260c083893290fb439487184451df521ee534836514f121e613e824d0496053a42fd41906fe0de45ca485d8dea5c4400248578e9258da413c6a10d32081240cc11d09a611141fd463386e618ca40bc0cb112d199633296dc83e3199c0f842f782760bda0fec0b703f9202e37c8a10841f00ac10748078e224c623f3c7090fcd1e8e34a87a28f1f19543c743b381060eca401c74d25c91fce09681be820b192c08247eb8aae493a2e8c3710ba11f8e171806080bb108402e4413893a104a255c4ab10b90fce2bb83f281370e2404d462d871218b23f0c71526711f5e38a918486231c541884081807602023e6c71528811f2e16a95b28c771d0c31d47c78e2a477a3e1c71514791ed6123969e8f5350bc8d247a78c965b5a3d1c4152ce91e3e322933e8ee31c043eb476b8e2a56fa3acc73129951c2e1c196ee8cef1c04a4e46378e02528a1f3c02d07cd18b6123926c8be309c4a2544998f0e453416f94930c5a0d02229c3650f090cb600383c3094e48949058091087909ee020804704f611a41a7832d0afe107c235869508a6271429d913514290d160a1834488a709ec229832d008e0104234857f083e11ac34d867b28b60154029805700b217c424c898111d2270c441889f11364aac42387870c6e275432f875124864a3430085c10c26570c0e882b3287222ea31bc9811106227c42d8637106626f231bd587125d12662f8827b08a60cb4023804108d215fc20f834f0a7a18dc934889f255614ec21a83af0f6a126492189ee8c6f09ec1968047008211a42bf841f08d61a6c24c86218a7628122f8c27b065a011c02084690afe107c235869b0dfa17c4310938114091886382855f13c117c6367827b08a60cb4023804108d215fc20f945b0be2260447488830706227494b93c9125d17c62f88047008209ec23486fd065a15fc9c0898d0e0a157c4c145f1808e010413d846908a61bf4196857f083e4e048a8814103721eb429d89408baf5adc964949e865b09ec0238041082a11ac34d834f086a0ebca2d8bdb08a611a429e832d138a23a44e1838310f6227c955805500a6015c02c9243251a527c121432d84f6011c020841508d61a6ca2d8bdb2292114c24c88810e42490c02a805300ae01642eb8535134223944cc832d134d175e47c89ef142a288c196c3830659126613d8041008e0d3c89a445384f6276c24c914908a512662eb84990c960104023827b069e) (ReplayFast.packedGroup 6 0xffc9754b37834a4242594cf331ec206947504a13942643f47f8831921a1284e5098fdf062a3f32509c3170636431a507c31706364152291ca130a4528265078a09031a06547ff4a0f941e3baa54ac40901a62a542494b258c8a5aea44bc0f3112d2c6649789610a392bce4e58edc95832b040c2818b1ffd297e01d8a5e95b706547584acd839a0092302cec10c0a3fc2560d04903223e9a534c03b14d127fe06089fe931f197c30689f293172a8c4c745238a46262c76481a51f3129fe53f8f6495570c547d74aa793c627fa552cf9d03163f62551c185031e0644821498f9316263c0c98eb0940f047c50349e3818a278a54ad59f0a392a2e10c8221215d29fe7ad86ab1ed529d683186ab20f929ce1d391b094d300fc01e8fca94bf00f401c8eb48b6316c417882f320a128f67f2818d1e1d28be3769576944f40ac7eb819b21dd285e50b9029034a3e7250bc19f03323f4a4f3ca1713cd121e4b68486943f3ea40c79040943326fc12141178242047c08b8fb293f727ec3b48a00929701044a54a17942e061c0c28e9c942f3ccc0cc8ea09427262c4c78193031e3ac205ac37315b502ce05a80bb016528365068eea817702fc05c8e1e816739ac0598eea816b02ec06180b51c4d284686d831721d9283e7dd81a721392836302908a941706340c88f0294133b040c88f26940f049408c8f3694070104063806e940317744ab49ffa82e505477f49bf8c0e32b23a3c7470f01246e2c990f48c1726fc48d8e9c8143028484481a50c1618124fecee11f62069c83649fb9316255a4fcc40d0a39125632f86ff092927ce95f8705283527c67b28f3d031a3ab24f6cf371eba063475349c5823e27124f3ce9f1e86063479849e3816e3baa4efc3e9224d277672782611fd1276e0c68fa693b316542c9912a93ab00e475f49d1a6a60f6c1d584c881f700ec07d49cb832a063480349c7832a06347a049c58246045c7de49c18232049c79f49bf831a064c79d49bb831e3b1a4d5c18d03263fda48dc18f1d55153614282891d45150e27981128a1f19ac9ad44018802143c6d9858b1b6d143e2c685951c21100620089ab0a9a150a016c02d26851006200858728c21d2432486410e8e103428787808a9b162c4d545438b22385a200c9bf11061d243a385870f021bcc4e085870de21ba450789bb073e10041ce91b312361d2432a86490c821d343a386c70a9a55e41178279135227143a5874d0a85153637991b30e961d2432a86410e9a1d1c13e89a9138a150e2a1854d173631124e2cd9702ca354a4e0d3bb138110063a486490c821d1c20086c70f01100637886e9081a100427b49c18dd21bc427d891b0b0e270425d86530c8210d24e0c6f10dd213ec1cf850107fe26ec50787490ca6192432086e10e8e1e0436384c92396186ca73806e937f26ac2c58df09237246c4ddc6f10dd204b409d84fa9237194c324891b08d926ce2a29692935738443a587490de21ba449489ab09f635b409d891b034e34ba48dc587123526ae2c3812d021603a46c7891b1c22068469749a58e921d2c2bf499f8e2a0c0437d499d933a267c10f82112191267e4ce90bb042a43724cec21304420874860499b844a080a1e7c723079d1fae28287ea90170bac40547f589aa05d43fa49998e6213f24cbd5ad2d6e1e42401c35306aa200c377864d2c89200e923916d000d170e1c29361100653d42e149959dca40440cc8fb4932705940b48e2c89ab4adc26a498f9f46404c0c68ed29317262c0cf818903363aca4c5c523030e061475e45dd8b6e17740c2818b1d8916de4c585dd0b6d262e7648f99034e406a4c2c3b9004911360fb8561079211324c0c61d0802472cae9497fa2821e024bdc2ff234118a61b1823b0cce18a41a04977915a47e2163c149058d25ce12387ed8b6619cc32c478da766488231cc0e327f5113604f868f24c61e343f68639089925c60e381e492df1b9c37c84c092db048c09381291eb925ae327864708d525a603e80830559258e064956f08c657621dac3b5127117760c385dc92c301a4b6a495b8fb64fb24abcecd201a06347ce49559e96404c0b78e5a92a7073410349519dd6416c1439068929f1c9439087231759027615a809c929b058c0ae8f608a230fd4288494b819601ba4a3c143028a2fea499c929126631d42ab8c949287250c71f81671cbd250e0b5817d1ea524fe20a869b08d524f68a795ac926f08ecb71493585d60542499c55d2cf1131e85c84c704ba098c74244c7898e39e2498ce951f1605bc842492586f62492497c06700da0b6a496c25f1d2524964928bca925315442a5854518d524961b98c1092470e041c18ab8924324846088bcb06e22c72490c92115c60dfc5c7492186f20dd4569491f86ee0e0c5cc491d95da0e0456649198a9e152c61e49158aa2546a489cfab031a3b6a488c3831575243e383835f2a85242e85a90f905e63e123e2c7c522822a923e2ca5f12162a9c29d8a950efe2a8c55086ff0a722a2c3e287dd02da05e43d694b114fd243617281e68f8b242c3e28aa69217242c3bb8a9492171dcc29d8aa4921302bc056801b00ca080a482c72f1725240e37d84c1075e00123e2c55d0aa2158c2b28a8b152a29fc3e28a7492031c04406883b0b821cec0e8832500c11cf6195871f0e791f9e30687e68c6f1c7c31b48ff9eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d8421683a2939733343bb81d708121474098841b08b610163b4852283af1ddc4a582af0836101409b83cb2ab61ddc20281370a3a016420d82af12960f2c25e869f01561d243b181d72aea33ba202c41b0d3e10144e58c0902a648241c3841528de3072604c777055e1a7ca81841f266a119c5c9872d181248f4b1149cb880a106c66680ab13961352202cccd0eee0abc055840519eb0f445034ca1831e064c75d44058156333420287690262106c20a8ca108c6148a671c17302f205847a44ca18d3e11ac46bd57509a910163bb851d080a0abc4a583cb08361a7c05584152c9a10da0ebcce308d6235c0eb4b7dab364b2c0a8841d16f932669b4843094d3419c0cd900c93f727ec0bc81811cc527ee83281771cfd272eaba92d69317272c5348ec6801b191400645a59e321114885441b8eee106a082c0e7020a490a20dc6a7194202ac15785a51932025420d801907a2252caba924327ca3334af2898b13f532662cd8ca101560abc1e88c988b4b1694a9344b982f212e2679c16d0302394a678c17902ee3a42626cc4d02ee05cc7184ca1994233be25d843716eb16945ba4ce9929656d2665c15309a904161e6810496330e1c91e8b190741328650386a70eee0abc6508ccb28c13376874906503223f42665c405086d2fae2ee95251f41243648691b29657332c8434985915a261440f490d921a0c2244bc6f70dea225a552c167202d2a5646a91b293ab00ec4ea4a6983223cba4c9c99d14d21e4a3facaa50322061481644d58fea13544c9965f1e85252e036946a91af235c63e44b982ee058472c40ab8eee02aa1ffc233129502ae055869f09720ffc09b8cdd0a390ffe1ff84b901562a543968559085e479420a9472952b1a9c3a480ab0d3e0ffc07b84b9199a55dc5c98387271e521c20a867922e24b5c595865902a60c1c28e824901ce01a431382032c5a331c50c81b90b6d0ffe25c80ab0d3e1d2454a8137055e2dd428e83ff165611a4321864f198a0b146ad4a95897202ac34f87490d4e03dc15784150cf25214595843d0cb214741e183b9049a092403480550c4e0094a64962d23ca356c5f5485d82fa39aa25cc0ab0d4e12e454a86e30c7e193c002885d075e2dd421a4a958ed2333434f8749290e105433c865904da0e8409e8b51152a11aa25cc0ab0aee1d8c3b48ccd0d3e1d2420a867918e210f45ba845b097203dcac4921719cf054c2914ce3aa5225aa305c1730c15337e0bb8e3a99bb10545954ccd8b520bda626cc4d1eb530f6048809304452ebe09291cc973708944a949d1803607a2139c7110b6612ec5d785d8815702ac139859b25a615f2139c6a70156166c1398137055e32843b4857d22ca15f48d380e30a524db43378c7084e702ac2cd82f704e602ac2cd8769074204f428e806d0afa128c47d8715067509ce055859b0d4e5c7c1cf8b9b0ece1da4139916d13a24d3c9a683db0f2e15f24e8ccb1198d09ce07b86a7055e32843a4857d0a5231c4127c26d04e61962055c0ab026e563c4e88777055e2dd44fc851d00b201b49a782f7187a27ec8d380e3049e0e1c4724c778c7e194413e4baf826e471ca2181d693a302ac09b958f073e1ddc157851d00b20e5416280ad0a46469c0718395049d1d86008814e87530ea40bb81791d2d0ea67388181210d093e9b688e481571ddc1d487110ce602ac3b0934f0e5a1a6428e89d1172601a42fe824f279609e21d4c6a70eee0abc6508761269e4d349a983db003a0ea4111476181561a9c3bb82af194250ac3b0813d027604c45d7942d18ed2ebe4fd9171175e0e8263bccc518e11d863bb86a7055e328428e840518ee1ddc28e84050d4e02ac1578ca10ec20bdc35382af0a3a10142ac8ccd28564e3c4fdc9fb0b6d333603b822322e2192c3b78baf870e054a3b0c6a7194210da055c761073e1a9c3bb82af19422ebc28e8131131650b433c843b08360b14055498b8b6e0e544c54baf8eee1a9c1578ca1080a2ebc63bd42d086d2ebe3bb82af0d4e10143b0839f194210dc139839518ee148a3b0c39f0d4e1ddc1578ca101ee2ebc25c8a070e9201dc13691712bfa1d840398150975f156421b80770446192c5d74cc7998e05e40b98f8c999741943559080998f421c0bf8f6a998b190c9c94cbf8c7a5a9a65cd5b92411281e65c8a0702fe06047164cb982f205cc0bb8e34940f39940be8f5e822f281c08b4cb1986214ec50c4cad8e9201ccb584c99a2ca15f263ec137263931de098851d152a10142ac95ef0edd31c633c843a98d305cc0bb8e40989b05f47314c4582fa39c261acc3510c50aae35082aa987f10742354c3d815a02a404d801b040d30d6270946e942328447ea42759fb643e418d90c281bf09d406f4abd957a11dc561481f903e00922d8c5b11eae3d741778f5e9867065c0ca8f1a9863529caff8ccc958b2b1415a87c50c1a2942562cac50c1a2b1a01fc03f007a00e477b4bd7881a494a5e6c18f031a3c6a4eac03f13a9045e08b8f3302363d725d6cbad031206147e94bada052063c7ce4b9b881a189ca1f806916a10836106820913392e661ef947296ff00a401580271c5d2bce833906d03523ec20acc01d02b12b0656081850316401a560cfad032241324fdc5dd13f62bcc3558ac096fb01f42364b778dfe4d42132c2650ff12db6116833a966f3bc459b8fc096a3) (ReplayFast.packedGroup 6 0x1c8c6434b7396b2497c5c243498692128c16a878f8b061d2c29584650c96366ca2c434985aa19b4251877b0e96107c2c586951b3a588cad082372d62050407480e3098613141d787112cce120c6a693b7290e024c3c785ff2b4a186c037813f064a0e4c1a48d8c86ff5c0c57543498e2a0dfc29d834886ff1c5429d837f16e60d7460b437f9b0a30a45758b9706fe50726c2c37b283a361464387ad17c11c265988603164d0d2659a8b8919da322c6168cdb06ee0b7c384850506921fe441d873d17c9368e0bb907e9b230634792458999224dd41dc83b288cb16242324d8b9b22362a248c491091601ba6c6cd8d0b2616548864da19fd6063478a4d9f849200926cec4a31a3214b26cdc3071989163607196b088cb366c23290a08b171d2c92445898b1216342c5909a9b37164c2ca91289b33104497f96ec9b2b1ad42184d918b1216348414d8da10616448404d8ba10a164c8894d898a7232526accd59181d36162ca8f1b031a3fc26c0ceef034a3efa6b6c6b51ad9357629b853b1ab935fe8218f9302c63a626bec091130935ee65a8c07028e2f02189c53b062535666ac8cc89aef1cc4b7b4d739ae6347e68f82850512388268fcd1f1c4935ce2a681631ae60a141448eca9ae73b4c14390228a9b15347bb82871d551e365e48cbb0f1a2c6a6b8cbc906562da2592c66b0cae095c592843d092202526b7c43b0d6a196203fc0cd00fd35b635d86589ad73e7c767818d201d35863338d608c531d6c44d914d0f0e35ac6b684990c5229326b6cb6927fa2a726b5d6db181d35a660789f3180d359e66489f31969358e20684090d8d358611d83469abf3ffc0c7911a843f087c10e91009abb329cb328caa9ab3051c5e44d558082011c2344d538a8a153c6214d5197fe2c2c24d8bb89a9f518c3634d4d8cd659da6a5c6630f89352600d963c9a8f254c1584b9b8d4209445cd82b084ff197c13f4d2d83423b9a50bca171a59190632086530871350e0a38ad29a833acc1438fae95b716dc77489139f72066480a45b78b6e3b540c68fa48b6f061c0c28ebe86eb0dd42db891303222b6a69fcd3b1b6e35e40d08d1a9a7734d46cb81951a2d34d60c3818b1a6934ae6958db71af2068c6d44d3981d24fea67dc4a922c51776b0a9616890f4e1467d411f823e121a1bac1410bb90b1e1ba82c693e7198c4f949198aa2246269bc55b279922a633088a883fb08440fe4a8b8ae258aa4f1c21d1515030606089e29a6704cc64f49c1823e270205dc0c3017534c634193a89a5f078ca6b45e3807a178a36ac37b0da918ee347863a8f8f1c6c3e341f9818a07e206ec70301b90f5e39883d69a5b3bf475b819b1d9934ae695818b032e361a695cdf90312365a19fd67f067e3adc0c78ee086870dec1a14d2987060dec48e49b3acde15444d949bb966e26ac4dd493d9a5243c21a1c93d068534a6b1090669a4f12ec21b4d2581ae124a691ce4502fa3cca690ce1f02fa3a8268fc2871cf53476a6f91770f65152629d85370a9232aa68cc57f0b06345620f91508993011c01288a5074e1322688c7112919343e842817f1ed1217e42f8d0f18560dc45f14d0f90be2cca66fc17319bd184e8fb91fd0c2534364e695749a13429483686ab2139341e806901d0d56405a682cd050186030487b4d05a0da031484e4a7594ea41da36ec53b0db9338e671816d02f2406a671d08502c240ea553cd05154e338c0b68f429a0b2a9c6718f5e9a0743a488a86ab221d3406680901b02ce3da2680c16102e63d4a67fc41b13f61aac1d44cfd82f205846c14cfba796082c172806099e310541a78434883733c420d4cf9a896281a66fc1771c71217666f885d1ec9337e0b98cde959b011cac083d5159933dea4886b093ff059c4ff41cb8036072c8c44cefa2da4da41aa48e5819a4cd23b0c76111c931a645f94fa988b07742ec4c1d981e0d745b44c0998d231147b5498b931658a22e3c5c70c39282e7ea90f7034e3bfa4feca0b13f924c649896112c2d24c6498817502e2271c70e4931aa4a584c4984a0b941658247ec47f58fea58625f5c7d702a52e76789818d1fd12dd60c6900093a319cc4e84b1985d20092226c37d08992b065ce809f15a52a9e0bf8ce302ce4042552c1cb0405280620c9386912f0104a438075112d27fe0be817f1cb1279e7aa817b1cc1276e33c827c939718f4b92495793fe2a9a4a5c0d7019e518a14cc29911af235c0c389da91af3b5c0c28ec0815702ac7d38ed7034a40fa055c8d701563b0246bc19f03323fc242ccef1203a06647e0441b9cd6060484041d783ae2a947b242f192ae0a7614e8187030a3ada14ecee103323ec214ccfbb1dd6066480b41d782e605847a740ab83363c6a052c6a701561ddc66681d70812147409e885922e2029458c8152814b075c5ba8ccd0156235c35380ab0eee33340eb82af16ea252c20d8749014a50c4a15867123524da426a40a5814a0e241ca80ab0eee333442c81d70812147409e813116ea252c983890d0b6e279c83d8a0117d62b041788ac4814b1a9c0558777199a21640eb84090a3a04f4157813100aa2dd44a5841b0d3e51bc3b783a128561bbc37682db260e46cc07992df0a46115c14c829d014a073c4c248598eee075c204851d027a106c35382af082a2dd4666894b015615dc3b489cb02a60e8416d88592cda)) (q (ReplayFast.packedGroup 6 0xcb26e4c53919492d161b583651689371e1b28b469a6345e4af488a8892b0db415a8494919319c46e345d1a38a23243eb449b8ff61a646984265981e2da458d8bc91ae2174494c837104ca126a21cc67901be10e2561cac3169117466078b1b197617445e444a5894a4dc2006c3b90019371e1e187112b992d960b085248dc71bac3714ac396722b0c2e88b649b8b4afc3a886670f89370e29c8b0680b71a8402d4d63826e358c28e4b51826e2d42625c0b92be12556377948a84030804a4145538aa6312a4a6c955129a399c0ad8e369b8343fc7fa831921a50a2e144828b217d36ae6d591089b7f1924329846c9b7b14e46474dbba06a3e140b18e8c9b6b14e45fd4dab9b5640f26d8c19f1e0d36ae0cd8fee9b133a247be8163205d353e6b98e809a0b323c29c8cc092a340440ce8fb4929f25444a7908e99c7282480981a91f31330e4e089c51ecd31de4668530920740dc881819b1fd11bd663b899f04ed009e01480271c691b8e37186f70dea240a657c22d03c931d60358063092516f671a85bd1ce93146b018618877f0efc80c908d03363ef20acc7e102b22a52622c5b30e2201ca589cb13188a3fcc0cc8f1c988b066c0cf8ec295432a8454e819b1d8925ce4b982472a393076886904702ca3e5a5fec1c704552c4e76c9041034a3ea2550c19f153925464a78950953b3c7c82181991fe9247e3358d4e90830df448f478f8f1e2102526c2850422547a2ddca4d031216ea526d04303263b6a4a7c94f15463eac0cb8fa2943f191432686c6941306740d18fb6929f06240c28ff48f4f061c0c28eba877f4e7c50f430d938e3aba087c08b010345040408933021e0204186948f122902060878ce3149a043c040871522e256bc1df80e3085601dc03e922b0bba06040bc8e6e885722949b88024877f1c5426187e10ef213141df83c3066e0ce446488a503ce22fc03b89da81032934087830d129e56bc0408a0701c654244568151286601f4215867924b65092040c94f0c7201dc526894f2b5e22cc186874d021e130c15283b9004a03a4a438081085718a42ee40818e9a521c26183b9077e10ac219824b26ee46ac04991b12ab6020223ec24b17d10a0616987a6843f3c7c7fa818d211d045e3a68385058a4d841d08277198a32fc4b981c88103090c04087810d4e0e4c1ca86b3022e41ec68289fd1412262c10f873707ee0a044af847c949b0c34526810f29be1e92526c94f02a527ce84281771d29253e0879170922b245463a856118a11f0e44e883b113e4aac30687c30df25c72492c60d0f85043e8a0810e92431c04306867f2d6e507c44f8325108e4cdc1d046298c520dac1b68a4c923b24741b6836514d5247654e8361181d230e60e836506d62d22087c10f0afd1e963d2824284ff0d9413f47a59ab2362429c8bfb028e2ed23c6ce6502d64042087c10f22c9186e3398c44821f043c2c196670f01162e35e83a086d324946088381171d0d6e2168bfc821f15fc29e852706b60da42c585830fae1c5c9d182e302961c543a5807702820c349ac9371263610cc1d9802526ea57f48d4867b090e186c0e781d10f4a1e34550894f29a6227c38287d5195e2c4c08787c48f4b05e41b68a7d153e1eb452e461b8c3633222c5c7150a4e01dc26280fd029d0d6e293836906b6162c2c14629953a0d9c5b4458b82960f4403180650e9601dc98d88c31c5607b49b083b908660ecc01291a912390d6e1b4830d07a2018ca258527263638ac1d782430a7a160c3c0835b1a9a17fc6b48d6706f618a21b4c3690b06092c2c587808f1b330c65a8b1d17961e9465e461b998232ec3c6860119650da63a594870a4e14a418685830cde03a407182a5098613141218711077e024ca428781075e1a5416a846b1a9a47942ff861b2b1604fc1c98d591af624844f9817f2de90d6e6d5835b06d24a8a6d5cb6916920d8c526435b953a0d6c60746298e3218a21a3c70705be0d1a6c5c17f1ecd24a608e89289933037c496c0d319310c368a0830c925304a47d94549824a04647f0426384c642dc49690e6861b36ac2a4830d1252338a4a8d01b03363efa2cac91b12a216542c88eed050e41722c9c6c52a2115266d5830d1b6218e46c585490302164a6d8cdab08ca130c2178a069b5b1a9c3c04dab861a15fa2c9ce6f0b263a6a6d4c6a30559369e98f90949b371bb4260430da2820c3248dc91b1b3641a260bc07d2c5e281a5b9cb73182d36761ae8bee92a3254448d859321aa0a1c7924a7f82fe05e453f4d9b8b2241aa186c30d0f01352e033917e929f253c3ab4c17a75a24e25b9c3811271291eb898a6486930d242c8859321150fb61f6912093b3276484f85912145247610481ce84c72474741826321552476130825d1ced1e3e0c781931d8502d605a891c8b13046c7de430d861a366c23288c70f1e160c458874b0b1126a60bc81810b2239b23d0c251070a1e823c7c2d524661e3a3d1c6671a951bf632c94fd2dd50d2688c859521190c363a584a3069219ac8b191712636366cb2895df1b1a025403294fb290e14f40a0877b0b0619bc9ba87a31a9a007c07780e3249a17fc12c81e7098a0c4415386fd06de0e4c18689a90d0e0dac2d8c36d148d0c362d88c2d19b60c345c445b1982e06e444e85b110762dca6cdd1710906160a6c2d29307062baa60bc75b27e6) (q (ReplayFast.packedGroup 6 0x55d403a80c72aba11844b9824723110736090857f0ed20e84a6281210afe1da467340f3914a009426286e701e504860a986eb270648dc1cf8397073a048426e84e309c21394667813b00a6033c06b80c903aa1dcc3ba85790ece07e42da8c35269a17f43888857039a23243168277198a5324a1e8dd083f307e40a99329041236247408e0704ea35cc3c641f9820212f425d864083ab1bac0908ccf0192035c06784e10b020d3cb33943682431bac1ce8397073e48dc22f87490e5e1dcc3ba85790ece3a0c10887f309e6032409085b5269a04b40858711291104860a9812d246e34949c186252a1230644f3810b2652082400f803f29121c440f4827716fe16c47038dbb1c5a048480f8d73169a07e40ea8abc84233a0c91b85791a4a1d249c1815304224ffc064969725de16741298133055254cca3c8acf0bde19c43134acf92e60f322f7ce8713cd084674192370af234943978749159e17bc1088de28bdf48dc9c181531b623a243138e8b0bde3962745c5fd09da23c2744c9e727624f2c743c2771b5616c47038dbb1c5a1aac5a64db18b6a04cc98e81010e22007c313820327612b3e3979383246e189469284cd02a64ca4106820914be362474082751b623a1c0df80b11d12009c7038e371c5a04845674e898942040499784fc9d0f297c91b8d2502a6045409980271c0e38dc71680c5159f35cc1fa8acf0f293a0e2bc80cf0fe63a0c2bc942d1d0a033c9c18e87038a080a743cd330e5e48dc9c185fd2c5a13b447886269d071cbc7414e858c5a0ab412995a89d0734cc25084fd2396130a740c8c3168a11dc0554d89a71209d449c49e793ce362222fd14108bd36ae1108daa9cff44247f781a51e31117e2c086eb073e48dc9c1878108be39fc3f984f311b2032420a83269cff4e0c2508e7f1a9a10fc91d4e7f87b2266222fc5810f021bac1cf8483019e1fcc6998581246e4e0c22f84a11a9a13f41ec86230e224df273ec1531c351bae8a086ea9cf71dd491d85808dd71bac0a984b8969b0ed449c83731699386ea8485228dd7054c3d285790ed2386ca168ce688bf1a5437486eb09e2521c22f4e0f9c5e383a1e5c4a12af60f2c27d4e798cea587a73bd0311efe059487c41679f0a059c81a4e7384964da213ace7304ea3f9c18c90ca9ceb1284679939909f1382663a8100951f11dc5a247cf8dce1284b8491c28423195c32294751c1210f20feca8f056a2c320fdc211050e07f40fd87cf0fbd395e0b38ec89c67059c80a49e793ce05a40bd8f4693cf38cc0b28e568443279c0b281691c81086e110821b216139ce13a8317062a3f1a738ca0723420e82737ce8d02fa3e12736cf7d02fa3a22731c39d140d38760bb81731c393576abe95b5045a398a0f9c22703e52aee55d8b348f4b35743d24e65a4fa4da493a4e638cda58d2730c39709710c6e79b8f7306363dfa72cc4a109f938be1428e2e9cab072c50f944d231246b4348963e9c9f1d344e295b09b3b432c86f82871e21048609481211f1102de05b80c51e252d560908b5483974d149e581ca938b54bc06f49c1938227125aac11b1e712d165a28d9d16a931a663483a09c9312b417580f29a1b10dcafa8d0d2c0933ce36f86e509f51e3656c853915a112e625c8cf30f1938e680981671ec1139e07b91c089bf139c26f4e1382e605847a64cc3819a384a4e2c9c5198604747994e279c4e0e84b7f8cee8bd317a414d404fa0c63b84835896d0072013a19ad06b12da0cd26f3d09b0e6e427a4b6d06b0e6e41ba08fc11f12da38e2529c02900563db22d8ca531bce16c2494c127125105be0b78fb49c27115c7094e399c7241e271dcee10d563bc271cc121024a3d9a01dc03b00723aea71bd0391d26058c7c44e2787425bfc71383d09673090c5b58b39028e2d22555caab1f65389e713937697bf31d4a2f833a82df3ce40b78e4a8c832f7c32091c6949b547c5268e2f85123bd2716d0371f0e058c7484acf88ee2b3a12fc5bd04be407a0e2c1c50395389e0e495b09c4308bc0f24d05a0e205cc7be43138626341270dd509154d386625097092cb1385e1fa87949c2b144c91f4b55968a2d52709c3fd0925178e05b85e285e73e2417990b69b6340bc6d890f89c23128c2624e0fa9f23bea706d03b1f16058c74a4e0988063492703cf791cfe058c81340358cf200d2702d5fd0985380e7cb817321353806736817d1ecd1cf6282873c9ba30e6440f409d98522acc3a08b3117c202746704dcf8e061cf26e6cdcd17e12ee65dc8bfe94a32e141b68a50969f37445a745b186ca16c255dcdcf15d5111e2c3844686ff0dfc1b583651575294e6f38a53169d379e1b3835d06d629ba52acde706da0dac52a4dff87fe11b26fed01302d6399a6fdc01b119137de6fb817702c239526fbd00d02d6398a6facdf502e605847a34df5a01e059c7ae4df38dce4dda698c6071a6137beaba92d89bdb321c1958bb29bb71c8c6ed448d891a19ac21d4de797120d9c55b483d892e20f495c4de596aa0d9c53c4a4b86da0dac5254de38d3a0ab26f0c06b1c55377e29c898c9bbb0b4c43242698cc20ad411c8268907b226c0b6883c9773051c5dc4ddb8e321c945d84dd982d640d26ebcc312c01294e1ae836114a5374e37f87389ba32d040a38b849b9f2b640a38b309b9b051c5d34dcb91361e1c51b432d8cf2) (ReplayFast.packedGroup 6 0x52a21a3c009140e0ab43c08767064a53d48d3805501c625da19dd4f5234e018c02a806900d6038ca3b8c75232a11648a08985242e1e0412b8dfb12c24d346a38350864b0ab4157c76912fd0ab650391a700aa46840718009055a53d4a71858b2b9d0ab6503877501c61d341a6826d26ea594c2c042a5935218a2138c6b30d721ea2136c6b50d761ea2132c6ab0769091e51e907c84434dd42c042059ada594a070c0a7015e15cc15740b79c3a3482028d0730632416201ac3e71bd500261239141001200d43a5805101c653a437180e1016e469c035962303f207b43c085b10aea15dc1ed8c751b1a090c98d8853269a32dc1d440e18d6e1af4b5840b780a2038c0a78083006a1d2ca7486e3234e018c034806b0a523524b1181f900120e6c1ca81ed2a120b1416a971f01c21e0420d85750aee1d9c05b83db0fda36349a6943f040a0ea450c8d88841347a483840e189260d6cadb40c79e4226ac848405180120e7c02840b784124e22028caa7001200d4503874b0a52512c138826d05aa0e6c02885750ece031c3f685b51a8a557c0708cc680a30b5425e4009806a00240288075016e46848b240b7816e2a9a106c06b00da0cea104ca8f118507ce7d0818d1da102de0288009064a00d43a581410a52352403b866f072602dc2ba85770ee61dd43b18767285a5bfc6748bdf07a2088c31681f3075e4d4c2fe80052bfa08dc10488c30b2a0dfa104c003041236345618e2f0486099458b8ae30cbe0d1a05bc97f00a20024b7f83d1072619bc0098077006a14a43a5877b041a088c1d78005290e56846ae810f0ae602dc1048d8d06d10836b7f83d10cde3524a3b848303e6399405b800304120da4717853b157502de461837f016e2d12104cf8502e641fa0bec3af000a152415740bd82f2362a05bc1b9013e05fc750405180120e7473191a10971009e51280bd06fd005e0579305015900260048035004e15d45009150801300d401385770aea1d2cb1185291a920a949c1923726fe518466887b307b627541108d25072e1dcc3b1876702fa033c03b83ef0cde327c742822304b6045400b820310c2037c6c48625041a31146588051016e0dfc0bf854d001102de5298003222202dc1ef8a4c82fb48dc69287b326fe4e0c1bc8863091616c4a3a843b055a19c41048d8919623e340be8e96891748dc6928c7086f348dc9c196490c4d0a960138769074108863ba8026827f1aac1104051a21205fc7ca402792fe04fc01a802700a2033c0df805505490bce7888fe7033240d2152c419102214c434a866b2c9e22e49b440518ef6009c02882a50b620b064ff8e3502d63d22152c027006a33143368cbf054a09ec45c42a5827e32fc3368cc5004e00d497d8055117102f61bc8d8506d62442013c77b027e352401a8527270601440138d1103d1009e01a85290e9604fc01383ef0cde004c9c18051296656840678ccf0fe601dc0a0853d072e02f41528a25118605fc29d8d851f1e16447c842a58cda033c72a84dd04ea14ec56c8b9722d62f9205ec13f004e033c66780510549009e01a813f2706122c6a481e52ca604fc97d92372706236424580350ef616c4a3b803b00a239b45aa85990a521a9c3a586bb0d7e0e5c35a89e30986005c6b696b1285e007c00182590506137429d8027169e2e22013c0270b7a0bcc05e817d05820fe47c644dd86d2242c59c448b827e00d49c1866d10f209dc00f80ef100e07a209fc051027e281a22fccdf1ec605f4734413f806a117c09f85730cde004c24583d1055e043a245c03500a204fc22f848b097b5c7c3c0448b8d2a19bc00980770ae60e8408782af01ee467c1c6445f806a345409fc051140e04fc3c0803508be160c028874b0cde03bc38684e718a904fe0288a0700a2117c33780e9002601dc01a858301ee04fc25e86b52bd6122c8ce838d18d112f6028803508be03dc33780e901de1dec29481410b0612a43a5853d07420dbc25e85b1192219ac2af84dd0a93138c25944dd875e51946c684fd0486472c43b85ff1ace35a43438d58897b03dcb8c44618d66271222fc03508ab33ec2c143df87ee0fd44ef413f8a2e04fa129c9290a92162483c42118d7e1154b7d4051842200d43a582530ef619d4b28805122ca469c0718c7508b25ac2129c211006a1d2c3c0866b048e53a407186e32ca21ad4b584247a2ca00d2108c03522ca07e6071866e83db035422441d580d621ca090c8a511e103ce33c84852c39039607b8e0480eb033c09c403582a604842bf857d134a1dcc3b187670ed201d49c182f7073e03cc07280350192116c23081d50b6238dc71689ff0b22251c7a441d5911e09dc4b980a713a2356a01ac15300ea03cc090857d134a15fc3b987630ed20e7c07280350b6236ec4ff8ea9033e3d220e6c97123e607b201ac2f72706130c1e1803481cb48dc09981bf25f60404064802101ca16d41ef896a81cb04cc08080e525f612dc21b40f380ea048417b857f0ece269469980f31832033c9b48d331c0903ce03a8d3302420bdc60c807502420e7c2bf87671a66054c4d280cf0fe6225c17b857d1402024406f9189049203cc45184c281e7024406781bf00aa34cc0a980f280eb054c25c807502a62a9c0e69575058a55720e6c1210afe1da473e40c7934a2804127407582a612e4090857f0ed21d9c4d2857d039a)))) (q (q (ReplayFast.packedGroup 6 0x46f43ca81f111ce24ac4af89d7280a22da0bec17923d22e7439b85a507f504d609a8eed1f7a41e482e8319158104d60bc8da0807f038407182ad0e9a521c00382e30e2a160c34a8bdb007e0b6c08740e1800e1de42f887e1045a0b8c1c98033238a53d4af581e7164a173450f40db801201dc00387151106054c0a7962303f2149c00982e7152a131447d813d04e902060cc9010809b054ca1991c480131dd425c804d0736001c3bd804d05aa0b3404080db140e038c2c586b70d820384030930704562ff4a7a800881c350bc17282e304b2002206dc74d04bd02061ca804d8972001c0708205238a020c38a8a0707420bfc0be93a30eea04d442a945701c650cc8c793590fae013413d8a1f0102036c906404d800e515c8e293a3154a21bc3ba87150ef61afc1d4804d04220a8c2b98491067614ec51988d312ea23e4502940512810cee12189bd0c06270a136d71b1b463a32108c58304221cca102ca0701c6220c1568153024a0812070ca0701c6220c1368271123d020600382e32b8201f49fc80e10ae6020216dd1c116a20c9c2c1423580b208d20abc5eb0c390026004815684eb470428e425f8e961e92110c37d06ee2e3a0f4d38d1271060e38a895482fb19548e0864d0c8a358a092c64d0caa19142c6411b824a046a018c8a5098900263a591a2800f002400380310b6a18fc2d986f70ca2191c1ab835102fa512c1e895eb00ce019431186c7055d05f601886510dee00241a883570c8e193c31f80072a961da41ca87812b62393c9678d4d02961602018d1410061023e067839719dd00c60188007001205f41c38cef00ce014c031808f019e5bfc634417d8062001c004874d290e1e04027937517b61a54241850f082a39cc45d846b00ca0b642bf83d9087e353205ec3870a45013e22a8580807f1d34af5824b086100c6003800900620fbc01f8899072e37ca01fc009000e00c41f78679019e39cc64f805500ee00fc1c3937701de22f43b391ae807f1e04004800700620fbc0678e73193e01549c180770e9a1f2c3ba93750b02052c1cb8d9529ea0eec0f44031a282001c00480310f020e1c3b3803f289621941e8403fa6ee03bc15691f88063001c004874d0eea00c4a2583d12bd619ac03196ff234e49fc1d0834b069a08849ba83790a4e14a42c7817d086900c6004874d000e092c6ca866d05aa1dd403b827b006253d4713937701de0eea018c0090e9a001c1258d95290e1e843e593cb05aa096c35383930062494407495090a8609c44ce8cc7017a36340bc891b007e047c4ab909324f214ec0278a1c817b090c027c04f017a05e40bf87371eb9013e6828737210605cc7c44031872600241a5874d000e092c6ca87750cda0de426694870f421f2c9e582d504b61a9c29e93750442149c294858f08c230f433d8691075e472c13a86df0e2e138c4ce8a5f12ae05040448807098a03d48d38115009e06e448d89d9237a0b0c93c87df03e220d46d3850d0e6e180c0188964809f267452f89570486060c0bc91bd009e07c4473892b13ae598c4dc404fa4f2013a0c1c25f0eae226c3c387b703062e748f483df08fe35c441192bf1372264a13ac4b309f905f6348817d2396519427e426b941a1aac59b425f997a32d43018d66800f001c37b826b001219441ab4007800e09ac00483a302660404175839706a5001e13a826b00121d341a39237270651fc923937304060ed43b9838722da0d4c1aa81e505b61d9c37382eb0c8a2e84b2b8a170676097c52780072c5a174c6d58c3106d62b12003c6270c4a2d9c00343b5868e09ac0048275072e459c3c042db81aa0b6a1d3ccbf04ee33148f681e8868f09ac26a42758eea0d1a12fc2751572097c51a43a384d612e208dc11b02523ef21bcc57f243e160a1adcbad14d23ec21a3d6670b061604254826b22c50cee6b98a16864b35ac1928ee303323eca192c187030a3ae2156c0850a520542135c2ad04d61bdc328835100110ab6004826b0e9a0e5ca9086e2854b37941b5836d149108863a68387069a0882135c26b054a0e7c8a08009072e1e0415694e10f6601f4992857705250ab69c18009072e1e043b38325073a203c1569383001253d49bf8781246e48fc1a88083231e13143888627040658b419d8a4f02fe06046588e408677020c3c08e6f28ea4e0c101923725f6035c46c8d25232a01544c282750aee000c717878c864b4ddc13b8cc523da5112156c00926fe1e04407839d072e53d49c1923724a21664a3084e10aea567c10182ad064a18a40bf81810dba153471843259cde09d43c685211c5e21f2156c24b26ee09dc13e83a30b9e5112152c26b073e0a94135938300121dd4156827b064a1a5c3d08251264a23bc3d982a90dde170c89d86b926a90c969bf8325001248fca3a8350864b0024a7a9383246e51842708d772ca6247c21f8e7a855b09ac152877526fe4bec2cc8055001248fc26183512cce0ee41d98580854b0e5c135d1410012281c15683251ce20ceca7a91a700d201ac0718781068e07941ad826b262215dc9fc426b8752281ca7491a712c24c944b7806929ea079420d811500aa46840718b9b10c60e9c01294eb010a09ac92182a51b1a293c23b8520854b090c189860d191a14e4659426b8166106c503950908824c4c15283f70076363410d95f1139e09ac4dc435b81ce) (ReplayFast.packedGroup 6 0x1dfc047961f086e39e41d780c10eee0aec29e853916122c2c58885d716190aee8bb8c81057616b425d84d510ba4cd4a238d4b189a3024355843285770e5c0de94e118a21232102c53915c10306240808f086e0ebc73c877f262a11045918b2d099623dc47985870eee2cc459a87010e32183433b949f0cfe4aac41095f9110a0fd415d82bd0e7604a4af8408f8efe4c548bb84810b0e11043bb877d011e557422e853d0b46081459188f3161e23dc5968b3516062cc41dc865d0cfe4ae4380860d283e141c284889f2556211c2e086ad0d5e086406095f0886714e458542058efa1ddc8bb877f0a7218c4585408f859a1df48bb8481082a15b42898d55040a16b4219955d08da19342468397011e56bc1a895df0c721b9c018445d89021054214846d19021174324864d0b8657d2360c6e10de21312318c5390f1a2c442b8cdcb06f11236570853915d50ee65918b2d1662502c59a42cda62a45dc2408415088212341dc823b0efe1df45918b0f165a18c41b0857115162cc4a39955d078a10dc1d7949f109620948ba82cd227258ec5934631867a2c3c5968b35029219fc6c2836126021ffc318872127890ee624684cb0efe0ee2265c481082a31c473c8a40877312341dc914114810ee6aae8a8b091a4c548bb89cd01220ee4265971f1669132e265971f161d132e265837b0aba0d748a08ac9164623e459688d50cba56b459887191249123629c9177090210542468a8b0d8e55741b18c71147112368bb8b11262a2c2438286630d922c2c34a8415091a5574b02853d0d811b2633f86d48d8f4c548bb8b09090210545458b0d2aba10dc24683af131e2c2a360c5390ea62c42359c24d1b3d1a463488f691d4206847a146918d223abc0c38f528d2306540c58e9e885b10b421384608d0f04ec9a382108cb3050c0a28c04876b308ca3d930a844f089caf3422b876a15742b18c64816b210405a413b929e08ac09d4327a17a0c9c2ae90bc883b1074b1880248ca3076c03044ff846e193432b84ff1ba9193ea7f91b28c8f1c7c9f746419cb6063c721412f825e49fc1a9463f84e240ea310c4a12cb10ceeb11833a846b158c11a4435886a34d46db43278aca0c9a30fc381174d05be966816f16f50736066930e800b00140e6461d800a595a092c005024900260028008830700140c1403f800a00fa26fc00509bd174600285d08873001421c4603800a267a127c005049d17c6002892c8bdf00146b645eb800a326209ac0050269177e00296b08b9b00146b745c9800a2faa2e1c00514e5037e00280de8b7b001465645bb800a31f22dcc0050b8516d60028976860f001418345b3800a1f4a185c0050615169e00295fc8b3b0014922407f800a01fa2ccc00510ad165600296328b1f00142e4432f800a0cba2c6c005242d162e002942e8b130014b35457f800a45522afc00529091526002858e8a870014ad04533800a4e8225bc005096d147600287d680e7001403942fd800a0bf2286c00527d5139e002948889c70014a4344e1800a4f4a218c005086113760028d5a897b00148e344b3800a451a243c005235d11ae00287a888c3001432c443f800a1bea21acd3b1af10bfe17f874087cf0df4b204291856a0a421e9c36506da29b21dec3bd03cd0cee00e80230846187a0b7c1a902dd096612c92cc85a30b4419d43b5994a155c64243a386ca1b5436486cf2a450de61c094da868f05140a18c0281ef1b6c07b433b9916155c65543278ac630ba186cc2906c22aca17fcbb919490b3638d82cc85b70c34b0742d18aba1e22166c67d0bbd096612c8b7a84d7262c4fe826b0d5630cc6af42758eaa34a2138c951031606447d0413b929e04ec6718aa31f45097ea37875f2b3e5c0212cc1970356348211ac565187108ae0cb8ce28423084411581a3032e06ac764422b842216ec80d819f1ddd0846108822b1a5a404a115c18b032a3b4a108c5bb211d08162408d0c839f050455041bb98ee22320bed6df0ed503ce04980f28277062c504411985c22142050c09701410416989810481f70b8c47440f78e4e20b2046c0b91031022e1f580fa809719c4471404999f22a9a01ac6ef159900160258005075e16cc2da85b9039e022c02b8045008e08d401a93cf1b72270c4f0917303ce552c31040358116011411a8005075e073c07b85b50b660cec538808d008601240238179037600d207bc08b0086012411a8047008a00141d78d751c160464538808d07cd022e00283af14e203dca89817c8097022c09d804b0b4e4bea0e7c08b000a0ebc5ec417d87a614ca09ac0df0df900fe00480070e2a00fc3a693bb06161f8201fc009277600fc55380db81d219ba01fd3bb140d00263ba803f0012001c38a80db0e9a0b8cb058357290e193432b9165125a15fc2c09197064d038667e8d7902da369206dc77b007e346425091630f4900fe003871501b61d341718009007e470407086390a4e4d24217827b026a512c06882d1074904d600480db01c2038c03b80070e2a00fc3a682e323824d24217827b0546465c31c93a3090e04d48c883b9130a0ecc0e74135800e002406d80e10c721c5401f82a32746121c3bd80e30e9a0b8c8e09349085e09ec2b99197099a149c156948707420d34138866b0772490c470813513b214ec2ca8709164504d64ce89570486275409a892902fa)) (q (ReplayFast.packedGroup 6 0x14600488b2808f00244584045801222ba021c0091159010600488a4804b00240124037801201ba00ac0730099004e0098a0f00a1004e5558fb6802339cca3a400980120154029804700260044020804300b200540df8037008a015c24983f302a202f202bc037008a01540298015037e03b400980110082010c02b80950236148c9658527140e04043b1851c823701143b480ec80af01140768769006e092c022874d00aa014c00a81bf01da004c00880410086148c9b682ad0202281c11187670b4d011601b874d002a03b4004805300b2015c739811b008a124a08dc01504f5015e02a8053002a06fc0048013140e04043878780808b11642184037802600440a7805500a600540df80410086148c0768009055d00563be80ed0b3603b4267803722ca004c008814f0b3e002402a8053002a015c02c94ad0c4e011408082e3023602540f3947500c20e4c8e2411b8026004407684cf006e45940a780550012015c02c94ad0c4e011408082e30b3e014c1568223075e0ed4391853d0a6600cc3f1867b03a21d5c44f92ab023628544f281f113a5046e26783b50e4603b429e8037002600448b2814f0a6619ec3ab889f25560154004805700b252b4313804502020b8c01987e303a24ddc1b7824b0cf2167c02982ad04460ebc2b4811b14464fa44f7411b823607c638286ff13d1046e32f83b50e46133423496730b8a05e44b388810c2101160768569080a11a4004805500a6011c022805700b2519491f8a070bf60c1429993610d4900de1da872301da167c266840508d2161c29e800900a6011c01b80130022010402181510b0a0fc4291829908820fa41b78393072a1d6c19282f112ae1054111893f113e046c10e83c3255657c445581f105f6229a267c4051466133c29c89b6899f101451580ed0b3e133c37f80091436014c00881790652106411194ad11260ebcaf189f6899f1014076856912f2167c1da84690c2a18421dac01300220ed4267814e876b1df42b59165076915ae23480410086148c076877d0ad6002402a8053008e004c02b80590ace2a9c080851309422664312859f072a398414c82f1060a1aacb058859100e05e481e456b8012261c50a85670a722682267c4cf0e2a1014076853d00124b2c293851f0ace14744c889870e2e19fc3ab889f113a52b4955883b13065c743d044cf8efa11a402a80130202281c553840501da14f4004801300be26444c38907131a0dac383865f0fba249a202c0ed0ad611a4008801302a20104021840501d911a62d180ec876b377c4be40ed88d203b4023805300220ed2076c047008603b427c9171099e1b242ab856112b91b264ac855b12f9133e02180410022004c8b8815106ea011c07684f9008a1b24403904b1f5641148128edb09a6069454e8391099e40ca403c14502862522364c011002645c40a8805300aa004c00886c9275e45b40808095128503b68b8805500a6004c00880410086054407683748faf06947d540098efe002230ac1071289002630a87d7259600248b847ff8e661472004c77f008600223f9c1911dcd1f5e3bf804300820dd43ba8bdb009d1f4e7cd818d1d951a4e34984608f9719fc67b47b79dbe066480547a992b6227a3d3c5910f1d184602186111f751e864d3856713111e5633896508f13197449046c98082010c238c39706e911a602a80530082010c0df837522e24b2a1f8c0470082010c56d42f98d020be2114c0ef1632053a098c5650ab632aa051d3e7081a486411487310d36591425083f1026201bc238846901461d62238c4a107e204c49f387310d36591420692190452121403742a18de21b949f392190d36214c20a867108e2118415086c88ed710543b547798e2a235421f42498cf20924230476b8cf2118239dc715049a1acc25e8a94878f1a341e345198a322d7c29b851916be4814121451989461dac5c3873b111614645c2877d0e9d1dae25189ad0e9f001c8b8473b8e761daa28cc74f094614ec12194ad135a2dc45c392bf14a21df45c2877f0e8252c45ab8723183e227c44d885b0f0e45dca56916516a62dc40a092bf2afe2de40bc85190f562b1a3b5d137167d1cee2a88565048645645a9473589f233cc250970b26911c9e0d1819d1fcd18165068bcd0c091c8635188ea8e371fec3fc885b107653321e5c06700d601b41e543fd87fa519a05fc0b9017e3b24a168e528687050c1a1427584ea02d2386c0c908911c268338efd030e40a237ecfed030a4212348c37527761a42275d01b207605c40ba8f531cbe4eec271837489cf2e84a00872f09cd0b3616684eb271d1bee2ba80a48c6b18d4a6e446f825a4eec237810a8def1b7c6cd46eb84ee32fc66289728dc703a45d046e181c601f468e81508dab36447fe46c98d364864230921515491b1e0f781f724323382357c6a30d3a472a1e5c10b079519de38a851701fe3862333c18d034e417a328c72d0bf918c6122882889af0c7c39a84d68b87041c32345c19f421e9c7da42cd89ce4a6a112c2250599142678c818d1fdd0a4e9239361058a0e144b482928a0f0e1c93d405b83de0acc02d44cb8dfe1c64b39448d870247549df445d82f24afa139d31b04e634421e9c2e50ca10c361e9830c886705b472d42cda79623d215ec6670ea10aee3408842818306040bc960c811f0b3498a91770902) (q (ReplayFast.packedGroup 6 0x12162058485006d18fe03180ff1bf60252287c6710e220f0ca77930724ae143c2058624877b16ac692423380460ef2037c23300dd16e67c98f3b034e3aaa2cad1071fce069c7884449adea05cc0bf907e87970f2c2248191032a39342718ebc8893087c2718e988797423c7db8e67034e138c773439981125c6c6d141eda77634cc291415f8732001c0f693af02fa0f2c0a18bf3171e041c7f3816902ca057c7268f3b1a663eda1e5c3cb206a11242718e5b02ea05ec809870d1e9511261cc800703da05f429182f7089234cc03a84fba47e46ca224d0350302396a1ccc399089216541089383246e04b40df8d7f0b7213ec7a545b983423aac0b1c1631c490f2e3a6874b079516561cc8595129a110e9c19237025a110c5d0459589c645c43a683ca88930c042ca84491bf2138c6bf45959e96361c27184fb9cb605ec81a4449833a3cec6b2816309c639321ccd3bb027611240648301953a0b9617281a1033a3af2172ced3034e3e8a0f6c243044214f4003914105ca03f40f6803f0f0107b69dd8221275e35640f68d3308920324179891d06ca204c662839904ee078c65f8c11180e0c040ed83d727e61f1c5a542e5800e1c54250822105ca13ec0648ccf09890b9611082e509f700fc4bf44ab89560e041be8b1c89572b4c1c18bca85cb090c003914105ca1bbc238c39d23650b969d7822106d21c5425082e50b2a10fc1e5c9471b0d0b9611093af1ab20da49c182e5079636ec48e836503d60814101839f1a9d0f2e38a84a1246e4e0c1f484c484431d24397871b05061dcc250969d079611c425580070a3a08844a39035123a13ec2c7c17f1e9513ee81a93bb09f6404c29181752aba396a27dc1ed1a661bd2255d69d079611c4250872f0ede12ac9dd84fb0276252c66744ab87961c6c141969d08e2567c25580ad27fe018c34344ab8e5e0f2c3b7864d0ee61c6cb4e8471094208441cf9383246e0d544a384ab037e0fa4b4844ab8c9a0d5465f891d1b763b44144902688e3567c250872f02a6482428e800728de12ac9dd84708957128427d85010a2a0f72238c72f0942054c28e800728de567c3a484710dce0b343e744718e5e12840a9851d000e1dbc326835087970e1c3b4871b05060e54b4e8153128e12843b9872f0e920f2c34f875910120e4c27584ab08e224743e1447185061dac2dc891711864084813863f050e1e121e5c72f0e360a0cb4e815309421dcc3a487dd1186247438a850d0b1e0b9c1e588070cee0f74085801d015e11c2403c775072a1a64697839707260c2413b80f52aba1a423eec28302a6251c81d83970f87404431f81950f0b4eec768955d09a91c6e3e185750f0a1c6c3ba8dbc8f87241438d8775162d1e1638d87732db11c6e397871b0f0a1dcc58d8c0f17261ebe9d180068f0b1e1438d872f0942370c5c980070a3a36d23c2c71b0e5e15d45c98205070e1eba38dc72f0e361dcc58d8b9307121a843b98143067a1cbc3a4857502a6001c5e4850d06e60b9c17290350452247238dc71b0aea090c1b286ff0a720ca45da888b22ea1e1238dc3650cbe050c3978b930e3651bc1b78ad304860b845bb471b8e5e2e4c58a82430cfa1cbc5c986ff0c0e128438d845315a51e861c385a68ef33f9c1ca8fd08e8b19fc3408c5c889b20ec40687152e3a1be448040f7889a041c2b083c901ed1b6628291188daf1d2438a84e68da312c401246cb86ee10442ad81490e8a1b5c36586d10db220fa15dc2bb10d103ee91c80fa85771d0c20882ba8eaf155cb7e44798ada5302213c5cd084e247a14ec4a705d610fa148c2b50522025c14e4201870a094410042058f42081456f8ae908f22b8c282877915d61dec573875715da502c4198ae48eaf1de43ab47a188f22b8c102854b15bd1de623c87788a6b14d457084790a6e2b8a29ac74f08f311e43bf8ae688f308143be8aeb15be1f0c150cdcb183d0816102914115d5028e398857907b2028c3ac82a124c108161028ae30a6a12841028ae315d21e8457386ff22e25a748a4853d15da2b7438c96b7113e2274423883b08f20ec45724205a96208123e1c77715d91e8629d877f15c514d629a8ae08ef314ec57147578ee62baa0f8c14d03e10d0e16f83428e77059484240ed812203b2389c2db02fe1772375d25d1c711b26039866e8d671acc2da80588d671a6caaa4421849a108423044f78ada13da33dc36d0579185694b87bc8c2315b4051c3d9014513761fa83f9224503363268645019a13722fdc38527460b140f585f389c61baa007d165029a003c00445d18e2a1f0a1a0c2e1068108a602184e08013002411445c580121de22dcc0090e7516d600486b2883b002420e433b80120cea2d9c009187d048600481208063002401845a7801217420ddc00903750566004815888570024215456b801235f2087c009021d12460048490899f0024ae7448980122a52234c009103d11660048984886300242dc4405801216d21f8c0090b650cb6004832c876700241d943e9801217ca07dc00901f5012e004804a874b00241d2432f80120cba1ddc00907750ed600488de860b002446e42fb80121c4a157c009091109ee00488d483e3002446841bf801255e206cc00901b1046e00488cc81db002446540bd8012231a037c0092419016600488c480af002445f4055801222ea029c0091169) (ReplayFast.packedGroup 6 0x296235dd1410cfe297453294b10a72296a33fd1410a762992223d141088d09f6388827c88b7008c00d845a8beb246448a41c78eda071c1ac4035806a17d21a4c6050f4e0d2213ec0e725ba09f21dac145076911463a184508c9f101ca1f44298ac6157421441318262311c2ae8c5c8c6b166c0f043c787061ea41e34617870a07aa308c39f096518267ce817903023ec41f78e468bdf0b7438187430e3e041c24b86470fd2484431a887489f3044408980690042007c10186c089bf16b426285e10b0912eeb2e8cea895f14e4a588bbe8923379c83b447d9286168c26a44698e2a4722228c2e106e6125c4448757092e5ae2227c3650c120d12219ce0f1b3908b611684ae839f073c18087d71db506260c981891d99109e49e84270356065c77044279e06064c836440980c649fa02fd22b277603a402f8a0688071a9c9a543d9aa06185c1f943b583721fc219cca9f048629740a38a6a866f08146a18b1c85f716d424292428307060c32742f585ea10cc74642f583023762119c23317a60a2e29d828a846708cc3bd8bce85172f04119877f179d08ce1198bd50ee62f4c145853b17810a2e119877717a908ce17d867f0e1e2f4c17a83a317220a2c11942fb85f62f0429d914117a50bee59d82fb11361e1c3be800b17a50bee17d877d17a50bee60f8bab0a7252c45db42338466222c89b93a315aa2f4438c96688467002c1948b3b0a7214ec1b28bb717822e44a588bab0e461df45e98c1f11361e1c29c8bb722ee2e7c119828b8dfe2f42119c32902f205b43d593a315a905c61ec86112d0613e4a4085ac827b05c416c40f98efe03e41ce89f50fc103e63bf877501f204f408741d983b20092095c339066e00da07cc77505c604ac1ab91c501f204f43a693a324fe1ad435f86bb0efe0e4c2f780612796586c22784f908a20ed42c0412b8d8a092c17180f90c8a095409582fb09220194145823285f701b4205840325f223f2145c0f9006e0cdc07e87e084671c5412a8257027a10aa095c0f9092203e4032812b28ad08b61458ef9050a3c0a0ecc23325f103e619c80f8838f095c01240f980d20b8c3f0806101f21aec35a874d060e1afc362847d038e079c97c82fb04ae109a0e3c1c70a9256ba09ec2e303b246cc09e8311045a12420ecc13709220b8c09b87150e9a076432b825704aa102407e84bb08d1102620484df28910766171835701c61d3419b80610bde0764042804502a119a609b810e8bbf32dc121433b8a3a0cec2e240efa3661f8448680ef0cd2177a361cb35013e3172172c2e5035206ac0d18eb08d5b0a9ca4b82a8844f019411346938406474c47544c987ea178a259c24b09660e5c1aa44b3886a0e5c9bb86e70e9a0b8c37784b305d20bac03b84c88ceb01941d3466596c62efc1958ca88cb7272411545478e6e268c94444358496276a16dd335264223940338b98818303042ee42d9ac1e271c74e819105b50b5e06b86c283e31d24349405385aa0e7c1ca877f0d6e1dd43628049007e014c087917103e2542409d873501c62df20f8c39f05b21dfc3ba8053021e128416b83a480a71dfc1cf803f05aa01241ca813700a653fc09d80e3234e32e43b0804d29ea07c2029c5170a2a014a0adc43509d61a440ad873a8a8300fc8b8453f8a82310c29f8c368a83151c2a08c648c7f038c0fc88788c3f392c74784d31d251806851909901163f0208dc11b0a39167603e8008885331ac193853d0852319c20a88c10b3a3732214cc6b0c3e24cc29e8327085231ac115867f09021054300869b0c7e581457c955d086e31c41d785d1262a0ad463095f918cd18061e28c6323ca21c455f86010ce2318231fc3270d4631ac115867f0c7e10c42c6865b0cea19c45d385d105a231841bc87250e0a227caca866518cd18fe635822b12662fc43be8c6705a20d9426545d18ba215742b18a7a8ba32a4c2ab8a8680634fe403e959b01c600c22dad307078619c4921843d0816519a1d8d3070bfe039c1e1867f0e325adc37f889f113a211c41d86ad0e720ec42398503094e490c21b84c3008618fc0ef810084e7128c3a588ed0ce209ca1e6c7190ba25ada13ec3cd0d81078638a84a50cf21c549b381e1049a16d407e803083c319e49b3827904fa0784048809300820e92360c5fd2b3a17da2f8c36902bd165e6a08fb0895f434c87882871e3d0eb625783ac8187165c06145df9106177a273d3af100507c602281f089bb1d2427342c987d61372066c655019908061648200853b1d3414e41838de6060a072c6c101c90fc602183f0860f0c1c2f844c9899211623eec38315b20dac491453586f60e0c29a47c98f920d94aeb47c994ae0db45cb476b8dc61daa18dc31b0f923ddc18c8f3a8f930c5c18a8f348f874ddc8b694eb00111e161c1837d17c5155637385548f030fbc677476b86a60bac5d047598b2a16e40bd87479d3238940d38e4c8e4f05140a18c008e372f841b28b948deb16847f6903b0336441a2d0c727206a06a47d04599835206ac75d450d8786490c33894ef055d12b60858111095a03ac2cc445b84f61432198c06d0a2a0e92177c5130e69085e0a2814317fd084e0648133275e040400c82eb27ea029a0e1c14502860e045c641278426070c17782170f920cc203fc45b0b4248dc03f40c3824e030c1fd46878086591a33bc7490e8d))))) (q (q (q (ReplayFast.packedGroup 6 0x5c03093170ace168c00b877f02a60e149d182512b3602dc31c80e3234e045c9fc806908960acc094838104d904a68a080dd17a62f745a08be106ce074c3b840b78ace005c0a9859b010348fc9b0402d89e634e407493bb08be21749fc8445005901868a0856702a60e149d1877f0ade33ac93293170d02336c22691410efe15bc6758ced0b4653b419582dd05661f9c33f8ab6802f45042b7856d0ace14f42668017010201840a080b7161e4c5c8a08b23166a161c3bf8b3107722cb43808bc70c1a507c2eb889b0252464c9088412816f159c2b680170102168c2b7853d0a722c4498b8b09016e1dfc5868789161502de2b3856f162214f41b7923511361e1c51b965a81034504578853915e901868a080170b3e168c2b7856d0ace01840b6817909722a9c80b942d27763b242918f99088a026427884ed071a56bc28e878d07260e5419283192016080c9e5918703e9018603085a30ada12e4553942d2776083c77240618b46025c03084b90b82083c0404099812e16dc48940618b3e168c27993bb0063025c0eb84451c2638cc968402da77602da00bc59f0b46166c2b685670a7a13342c3801706de00b49ec88a10f7e00c4030823d0482050469c8639035e270404f809907f6362c84142418ada08f4a1680610a7a159c2d1859f002e00b49ec88a10f7e00c444d878706de166c26685870482027c04c9317051a05140b68264851b06b480c811d07f509968a08c47257e3102120cec902da3b9211ec0171cc2018429e85670ada168c2cf8017005a4f6445087bf00620dbc2cd84cd0b0e050444181532b364c841a581af035a281c05d809f020610dc25b83950e6227ec1c9820b050e094c1fd905c80c3005c2d1856d02ee05e40308e612642281c71193bb031a392a030c17902e606d40db81610a7a159c2b685a30b3e005c01693d911421efc018836f0b3613342c3942d00c2083c08181b3013e0fec9dd8f50841f159c0b981790ada50b403081ff82c207ca030cd390c724b12018c06102c205dc0bc803103a2106c69c8b9c80c30dbc03081ff1cd6083c0eb93bb0531083e31c908102fe3d920ffc0890835018604b942d035e05ac735402d802e167c2d1856f0ada159c016806103fe3baca1680ad264239ac0b58aac83ff450404f86c30a723122030c59f0b4615b42b3816102e605dc0bc803100c2074431c8f8683a3075c9dd88d680c305dc0b0859f00c23972018d42d26423972016d141002e159c2b783950b46166c2b6853d04ca074462e8cab0d86051420881ff00624844292802d036a3bb4990901880634504655814506de14f43dd881b035e06cc69b817902060f142f08f15006240e2016d1410ade159c655849d0d9a15b42cd85a3072a1b0c146931719b628c462e826510925acc15b86a90d5611d401685be83ff45042b7856719564c5c66d85af0ada31742088145146207fc1b7853d099a161c1fa820f1c2e142c4188837102a11fc15b860f0cba58e431d886b047a090490884130a4a127c3c1420fa28215b42b78c5d0ace32ac208814506de14f40da8129023a06b442287bd0da61b6c94b831f089907468a0856d0b46005c2b3856f072a09940ff836f0b3614f426685870a7231244da809f262e326c0e8820f036a04740d887bb0f0e4afc1b6836b1526078493241d18ace14e42b7931719361c142b68c49013e005c1ca85a30b360a343bf8ca9194a113c15a8c05152619e4ad881e1089a19940e88636851b3c04a1693211bed083e331809f07ea385c2858837102a11fc15b860f2c7221b44358869101a1e1c3ec95bd00160a349f6820e84cb02c4056941483ff45044d88539145901868a085670ade0e542cf85a30b3615b4441815326420d2c50389fb0836038c3bf839304ca128408081ff1c560184352943d08d60ea42e786ab1b92375a132d1412776106c4fd959b02a601a425780ff0e621bdc93283a7227a29541d48265041112be44184b7086d125607184a10b92040200bc0170b4615bc224837d070611368a084af17c9005e2b6801723f6167c2d185672776148c441959b241218e40718025055a113402691a718e22582226c6b70d7a162a00bc5a30ada159c00b808b2776281c69c86eb1e8a0a2415dc44d02e6395a045d42d264212e200bc77f0ada168c15d8383092a14f49ec889b229a159c0458539068a132c00b852324de5c6c31c8448802f50b49908a07275e005a265c15317fe300429184cb285a5c6a045d14105760e0c2d1856d0ace022c0a983472026148c0bb942d1cb5022e8a0877f0a7a4f6445087bf1136484444f881d0706168c2b685670b0e19fc34788cf152229e45578ab3028a027c2088d3727220ae415b86ab0366149404586cd09e91a3e8a0856f0ace4b842b682b51946315c20891eb262e334a24ad1db067d0aee8a085a30ade15b42b3849518ba32ac3bf931719da33ac66d860d0b5e19743658c2d0cfe2adc4548239057512562b3856f0a724c5c64d87050efe1254652844f180912562b3856f0ada312434785a30efe32a4652860d092a2a4c33fd37722da0e844bd8e14889b3a840b08e9e816f34e405b43b19c0205cc0bb8e3c81bb19fc52e877f14c21ddc533914101ba1f1453286bf14c6197c1d840dda2822994531865f0d76296438e86bf27c6227430680dd089a291235fc6bb0ac6) (ReplayFast.packedGroup 6 0x1bacaf58a0683774ccc9b1933081cb0f7c07282c9225506263848189201a1c240c4819f1dc103de12089390422086c07b914280b71ddc3b183870eea06ec9c1872d246e18941cf83290dde0c5c15e838b00b61b7c9b0835129ea0d4ca70864507de0e7413084d103b218a4ae885df1fdd0766377835104ae19141a994f5009a2c84b6781d883770e1c19486ef062e0e2c0dd805b0e5a04ec9b08351122e0b6c2ee836d14ba2a5c7e48a3a85b70e1c37783510cae4d84396872f19720b6a194c72f273906ee1c5872f0e5a016c377838703750af61c5805b0e5a1cbc3778387057a06ee227842526c20d449ce81bb05610af63778317057a0374396838b1786090c37f87170cf6224441d8dd30c0e2f1215ec38b04861bfc37783170e5a154c442887f10b61e1c15e93a30eea19ec54b8a9922f228ea15ec2430dfe18a419482bd0eea2a622a9c38b04861c5c6e985ff260e0e2c39687750bbd0e2e2a9867d0715154e2a9805b0a0a14ec195438b80b6152c377838b0e5e1d8c3b2911d06a64e74801818f034a4284a708f2a8cfb1cbc05285530eea14ec11e45538a761d8c3ba86ef070e016c1c5872f0dbe152c08381b90aa60df4108831f014a141480184dd2141154e36f8ff509ba423a0ddc9171f91016e39786ef00b606ec3bb8a7d062f0e1c9bb4293862e4c841ac41bb8dde0e2c02d872d0e5e1ddc5d4824318da2bec1be91610eea31ba02dc53b0e5e1bbc257838726ee06642a981bb0e0619fc02d87750481016e396872f0526149425787170c0e19f433096072676526c02d84f48aa71cbc377838726ee066439682930a4a12bc9d184f50eea34c412040f783ee1a2407b453f8a7e323c2a98c6e89d7365c27546cb834e1fca18bc25126dd0c560ad80c12b221c4a130d4f504060c5488390f11b821d1c13080dc862b1b2418b8fed1fb23f3c7f18261062a037218bc1a51e063c3478b8261062e0372364ce51034a38a2026c153009a038c3f040398072312a07dc2e301f509c613886fd20751b1e3a586d10b8912ee8a084ba826345040984027a282009a362d1410e891b0e8a0871a8d7f45049ab46bda2821f221a3d141068d1aee8a087dc8d6f4504363430da2820c322d8d1410b611abe8a0965c85a34504168437fa2820dfa354d1410f491a968a08b4486274504189469da2822aea347d14114491a068a08dd6854b4504152409da282027233fd1411bd919a68a08d588cbb4504523463ba282247231bd141271118a68a086288c1f450436e45e1a28230c22e7d141118517268a0887a8a43450429045c1a282293a2dfd141143916de8a08a208b5f4504479456fa282336a2b6d141172d151e8a08bbc8a4b45045d9450ba2822c3a27ad141160513ce8a08bee89e3450461d44eda282335a26fd1411565132e8a08c5a895f4504643449fa28230a224ed141198112568a08c9288ff45045fc4475a282329a235d1411805117e8a08b80889f45045e4444da2822da2212d1411975104e8a08cc88823450456c43f9a2822e921f6d14117c90f768a08c0e8773450463943b1a2823382195d14117c10c7e8a08b30857f450467642bba282313a158d14116350a4e8a08c7e851b45046454265a2823392120d141190508f68a08bdc84534504669421ba282315a108d1411659083e8a08c5c8403450467541f5a2822ada0f9d1411849075e8a08c4683a7450465141d1a2822d020e6d141171106ee8a08b58836f45045b041b5a2822a420ccd1411509062e8a08a7882d745045374133a2822aba094d14113d5015602a876d03760d64211842502470bac012411f954e1b2450341179fd2440c0d28f1281cb0fdc1fc83ec817f02fc0cb81a3202102fe83f818b206902ee695821109c604ec9dd84d4816f04cc3344081a2e23fd404080b701764dfc071804c81773cec0bf8fe6816f35941e581771f6d02c624081cc810335941728fa309c605ac7264061842219bc12c4031a28236b2016c751111644dc60f83791761005e2b68017005a50b42d184b8802f00b400b859f0b46166c2b685670b0e13340308161036e06d40b981d1010202349dd82bb00620fec7a8408d82f207fa040c17902c213cc0f940618a7a018404684f109e613b414c80b102da020477240b1899a406405f8f9907ea0474553850b22823e642918283107220dc3e89011070a0e4c1ca832505e2514410e9009057e180c12d85b0811b13340588ec9202a405c80c80bf088a02341fd8f9902464eec7a140b182da2a9c77293bb010306642e040618e9a1ba43788d1309fa02040588d7900c2050c0a28be6816305840b993bb1a7902066c781611b6501866d784451a3500b68a080170b3e168c2cd856d0ace13342c388832b3600b40308081277618e407191a128c64fe4129822901660a9420d83fb210605dc74940818ace15b4250815304a2167c2d1859b0ade13342c384c3010203a426f89c10d5e039442e83b107f602c498780ba810305449fc8077016621741d883fb1cc6047a030d3a302a500b62b385a30b3e00b400b81532412166c2b6858700c2128404080b709fa1bbc9b0408182a64e8c29c84a12b361cc4100869d13320a4c52581e50102054c1c293a304a2566c31c80e3092a46849fc8115016618141589563075249bc01d820907ee086c2a3878e816f472c6f083dc80c3)) (q (ReplayFast.packedGroup 6 0x1f40718009029e05448b7841f26c24c820bac17509c6060438686e102da397c73081a905e905d69dd84e302ea1c34370818102da390a0bad3bb09c606040bc8e4482b305643cc833a8197063c30c80cb074202ec99081e92aba10d4a7a838f051205d42638caf06062dea0bac0dd02ea0a2e1c0837d148509fe012841d07aa0eac3ff41e980b655da0c7c27f2aba02ec4729447266a0e840338289031e05d674c8175211d063e13a877528de07a49968d09031e05d472842899fda441c0c7908484ff308405d415d9b6e365c0ae8d0a84d30064053426780fa03a4a7a841d24550986ad693f30e8109262a896a484573d040bd8fec842b08ac8ac8a9b042908e61b18d60830f016c3b793af000d06160c387b7030a1f4a0c3cfaf1f36061c75a41ff83fe265210acc850ac231620c1c12d030507f638a811e83b70e0435f40ed8cf24d9c0768024836350b427184830801043622082832baa043499093ff077d024e0498036834f1c441e1861b065a130204ec49911360d7c3ae926b229500f601e82b3042a1a0c051809d06fa069c0fe80310472536c44e889b11424a5c3c387bf00161464b05814103b6005c0d8802d0d9e20040bc950a8473085404e81a703fa00c411c851905ba002c448888b252e1ee40d88260847300f405181a700620acc31a81dbac1610d411c87e30fc2076c071884d060a18e211cc2e3006507f60d38215013a0df401e80a304961d3415f94db0e4a227c42d82392c164d740a084ed2b0e0ec40fe824303721eac86784ca83fb028c01e82392c160504176809d042a0df40d382bf29b622843df889d10564a5c39285b70b7e0ae415b8683056612cc0fe8249002e06c401686db020e200426d83cf03660fac1438baf0641092621a955d046908e604e821506fa069c15f94db11421efc44e9297007a028c159851905ba00c425981b1086a55740fe823582b6017c18a41fd8aba158c23a94b1005906c61be853d002e00b40839263050e06cc0b081b0834f085404e837d014600f4159805b034e1ddc59e83870486001c25995770372423c2a784ca834f028c01e8b3d0146027410a803d0eee14641b5837d0566090c0dc84b3070e41fa04ec0a3042a00f4159832b013a1ddc59e838700b6090c00385192aee06e4259836b03f90276195865f0d0602745f185391776069c28c960b26ba05040a5828b01f61c1437687172b2a05e429d87ab048645645d141a78d4e0dac383897f2ce652c46ed40a3842a00f4051885f071a069c11a832b04fe2f8a11ac143047e1a0c08c888724e20afc44a836507c64afc28c935d19b1069e24f8c2b172a536c29c889b114230043c387bf001614640d38243296245dc016817d046a2fb4083809f1fce05b40d941a78d4e161c4bf40a385921d2410a86830d4e127c195823f06ee050c17081190ff61fe43fe87db252e1efc0d38777048606e43fb84cb047200b4397845b0d6e028c2bc880904160a541d886670e520c8a11cc1070a9606b20d3c49f0eee14641ae81430656085411f81190ffa1efc3fd87db06ee1d2401e8243000e06e43fb84cb0d3e069c0d781ad050e041c20a8249005a5a0c10590cc834f0ddc2a58545005a11d4ae583b10e52069a10ac31f0592099a0fec2b320fe0a241428ee520ae5514554403d83fa090c01e853b09bd07f63bb803d156a00f451f84df0a720e0c0fe917714ee503404f856511421efc8b294b1028200b48f080dc817f51d48e2409d8f221e14599403d813a00f413482b5017e08543c282390d060ad4330836d06560afc910848d113e132c3ed884707ce561414786b10762025c35b84730d36540c01682d108da11d4207883c842b1a9c4bf8397072a419466e805f22b902fe04e82690f0a0ad401e825b042a02fc11c8683056a198412d836d061a0d9c1958519244212348e2889f09961f6c42391e709fd085604e803d04c102fe86f9107073e085405f4269813a099e599831f0ae22b5a10ad0df0732512c746403d813a1a9c01e801712fd00f6353809d005a0a8415a803d057e2f8c1b6837d020e25fc3bc85a324564eec553403d813a1a9c01682a104720ad429e825b0cc2265c3c88ddb078e227c30991810f961f543ed83f7007a0854133958504d20e7c4b08111073602e44bf859b0b0e094caf8426984721a0c15a802d0d4e096c4bf85a313f60224134836d06ce0cac28c810702fa0a4430442a196660a8418f4261857e14e48b88ca8813b0be419e87770486096c35382610e5a0d8429d809c84c30be43bb824306c214ec17c833d04c208e415a866104b61a9c195809d06e2126c1a042f984c20ca43bb824305f20e8c02d95770b4e001a17cc24307160ad433082f910d21f6429d93bd06550e8e29d849e871714ec26542c98eee0b22130c77704c2090a194c387072a1ddc1cb824304c20ad41c5849f06da0ca21c5c2b506c20ca60dc9064857b1c5416642618a760c7a0fbc577145e543a0d3c23f0d1207dc8da81a7052900b61308243095e0e2c3a0865f057a0ca4644853918ce00b438294ad18f50af61308243095e0dac1b68519057a2a0a1c5c2610efe090a194c2610c5d0b6e02d94b685ab016c91142c98a76090a15ec587057a12bc29c8c670c6a45c215ec2430eee322425782d50e82197c1628b010d060e8c5fb839526d9098629d84ae83b3) (q (ReplayFast.packedGroup 6 0x5e42cd8093257e07845b740d392721ddc06981070096128c10a8b730e82007407b814727c2226c4509165000a1e1c3df8141182a11740d640f7927200743a086ff184e0b84b7c800507c9034e3a0804b12722fd40a38c84815f14ec00e404b815e034c49c804b01ee1cbc3bb83872b3e0884003919b28de354c5c98c9d041648a458540f792721d0438f801d015e012c5ae836b094232941c0809d1122222c94b883b226e191c6e7875b2436040c281853d2de23272025c0af01a6128400e851d05460b8c9d187170e5e32745858ca50e8259a43e3889b192e1e1c9ae804b0139034e0578bff01a603ce1b2801c81a702bc04e888b22ea02bc5ff801d08a624e2057d69d296225fa04ec01d257e001464b4093803a00146e2407988ba1eaa025c36d1519010e1b58b5c806f0dec04e4005806e001407381dd065a3442002c037008202bc0739307045e0f0c00285590986146c5eb82af0209001698380af0082001402184190a7e039c11781e5003600dc1e184c3081a012cad4959b0afa3402025c1e5086e3494acd84d4808716d4002d315082a01040739307045e010c287869b0009010e05792d3262a105401b80e7260e08bc338871103ba010c03586250d36163402580df08420484a308cca80971bc437980788087039c0ee9315260e08bc1e1867113f2121409080912cc100de021930701ce08bc02586250d364c5420a8041006e001633b8004806f010c98380e7045e012c0798037026e069a03cd18d12fd012e021930708164c4a021d30701ee010c20681a68087039c07b81dd260e08bc1e1871100860cb426081370126012a021d30701ce08bc31280f703ba02bc969804107861c4429f80fd01a6010c03c85e70202101463a86370872001c6f840fda60e039c11786250e5a25fa07bc0af0082039c983822f01ee03f4312897f0e5a1a6413e40fd81ce4c1c117804103a903de0739307045e010405781d501ce4c1c11783c30c4a03dc37b813710e503de0739307045e079400d83c304fa04144e5848f0129034e07184bd053a1d242bd82171b2d01e607381dd078615ac70486868083039c0ef9307045e0f0c33880f71a22130c37884a7008210340219243087a034c03c803717ae146c8d48c7481ef039c0ef9307045e1c4407e80ff0086143417d40afa62e25fc98380e70e220f0c07b934917ae1cc43a480ae81ef03dc25080e7260e08bc312829b066103de07b80e709421cc43018d1081ef4c5c33b40af89420f0c3888d110b764d2204bd30f00fa171440b401d803a025c189401d8eee08043a086af0eee080400e83810479007611e8777040202bc130889d10764a5c44f885b003a005c3a093170942144c11480f708be4e8c15182112b46450a07bd7230c8e5bcc34040af812e074c2ae854504021ddc24e4097803a02bc04b801d0aa2153c10081190435025e07b8201035e03dc100801d012e15cc10d89390e4a06cc0a08567093a06e43d58211012e00742b387ae836703dc00e80970ae6159c0274097803a12a429680f70402025c0d7c6af0e81025e0f98211028203dc10081b304361a2c49c917d11421efc00e94b1093a0e040dc81af012e4e8c30b83850b82441a0f9c141003a52c424e80f7040224e439281b3043606e43d541b3a292007207bc01d01ee0466140959e81ef03dc0f98939003a52c424e872f0aea2e4c10887f7043503de00e872f0aea2e4c108893906fa0e1c283875f2462086a057d4b10939007611e8241036608043bb849d0a9600740f981190e8100760d982010eee00743d7923c803b06cc100801d01ee016c3bb849d070e5a1411b401d84220df40d982010eee12741208107003a02bc2bb82378a6e074a057c241020e06cc100821106fa0b5400ec6990422016c1208777093a152c10d84f9013e08dc76280af1212007436042378ed215f475e932100a906ce1c082410ac61d040d9845f0b864a5c44e8260836706cc3a093a30d5d06ce120874104221abc11b81d3036608441c082410ac6051416381f32746117c2f7874083670e040e98241092e158c39581451b32086c08393dd0d1a227c44e889b1142200418992ab105648443df8b6509b606cc3158481262a0f1404b8cf1045224fc1d7868126821d0211bc2370282011a11bc5630e564f7445087bf0d1a0e040838801036606e404f849d22ee086a099c17902da1eb208cc93905c20cf41208505052212ec0e9814305c2041c395811909b20f140998211047e18cc04b809f07e6086a099c3c506e61a8411b8133047624dc31987f9012e4a5c1f98685043607bc1e48651228508de1b981070c5a026c04b81ef0366185434241198a960dcc0838829105e45343e087ef245e046449b81b30d0a084411b8133012e07bc16282aa85230dcc2a584970fd6052431842818eee12741c48387047a08440f984a30fee306c10d42798ec625fa0c9c27905223c5c0c9910684f341fc77281ab2109015e397876f0c9a18f4acf87770e920a0402b862107fa119411040578942015c28b83a104f20bf45b640578a2e145402b42818eee1cbcacf876f050232fa15cc05b26550a8634f83d8852b4bb4111405180a20d42148c1972d5106367858fdf031a41da147cda121050a268288ef3031a3f0a138c0d91bfd07a63bb8220831f138c13884d502eb05d427184b91972) (ReplayFast.packedGroup 6 0x3b2211ed4df0ad2107c8ab8531154e12d40874239a9be161c22a42158aee18b4352809f06fd010e1ee80378a7200dc021874f16b6024c38382df0cbe5be41b98bb4808714e43a78bfa806f010c29c82150e9e2fec01b8c94842b2d243a98b6a808714e40218239042a2d6a11cc043044214e411c8bfb192a243c5da42398086085629e8c0c808714f429c878b17f6251c5ad8c5f12660b7c38385610e9208e42908a890abe010c1f182148477134c1fd4103999e0e9201ac103006908de2c48204846302b4240803080b71a9c02d402f8d4e00ba00ac6a7002908be353848a80831a9c02041b18d4e09e202bc6a700ad00160d8800484531a9c2e342278d4e193a07cc0f9000907c60f8800481df03bc002421b8a82001210bd65500090856460800480a7014c00241578d4e055a108c6a710a500fe01f8004841b3994002420b8d4e17a2100c6a7198507ce3538d2483df37bc00241e58d4e352a0efcbe90009003e007800483ab1a9ca1f41d38d4e25820d9c6a7125d06be353829a835b1a9c14f41a78d4e53620c4c32f0009061eb33800482f71a9cad341478d4e44f2099c549000904be2a18004824f513400241238d4e50f2090d4e70009046e353934c823321bc00241138d4e4652082c6a70c49040e35c800481fb1ad400240f78d2e0012079c695000903c63368004818f19ac00240ad89060012049c7750009023e3538626810b1dfc00240798eea0052036c28b01b9016e00a897e805f016c017855d0f161544583402f800a00bc02d855d2962142c51b888b226e0de4568405b805e005402d94b11622156c0478af680b72c742a2854f1622452457b402f802a00bc28f8933011e0c9a017c02f009609242b1856522ee2bba017c01516222c142a58561163a45dc57b401580da0e1c3bb802f002a4ebc003852f0085005602d83870eee00543b7864d29ea0d4437c82eb060a1ddc036802f008500563a680070e2a046c00a406f8eee001a036d23d0eee1eba022c2e90245010e3078dc3056100be3bb802f0126010a017c02f073e0e1c141916d06a60d544b082eb0c9a042c03c4043808600bc1cd80ad070e53d4904804504960c5c004807728490116017839b0506511c0568387073e1ddc4b0944b234e001c12c4043870e016c3a6804305d631141a94043805e0e6c056839f070e0a0c002808500d624bc080831722da010c0638057014a0f042aa4043862e1b9c339838722da092c036806b29ea1d34283814d008a1f0c243806f076e1a642e58981008502160178387073602b407894f50eee0214283814d008a164c01280f323da1d9c65c40f3870e00bca7a814d004a0e6c056944b01e60d4437392dc80df11842ec85d30d320a6c03740f38c8a5942078d4f522da0d4c1aa84e729721b9c32292070ba502161c3802f073602b43bb805b02a2021406395770b69031ea1983510dce53d43b383f0815b0e1c02d82db275e046c02640879376031a03cc74d06aa148c322857e805f021c1c38777005e1d9c0c3839d0eee03da017c777010e4e0c259838729ea02b4141805b2aee1dbc15c93ff104e01e41f78433005e05ec68f4087870e016c04380f10ede19341a8805b28de55dc3a686e72dbe0b349dd87ce81e3021c3a683a106161b9c097408781e21ddc043805b05b651bcabb800507420834b7f932d092609aa043c777010d03c63bb828300b603cc3b3818700b603c2079c13b2aee4c82056c7770506016c05680f30ed203f419f835b01e34c842bb93f901e2147400340fd8ed21ddc141839d01fa032430c40fd942e03de03c87e1000d01e603c937e81e702b43bb828300b60014079923727060e1c16d880929ea12cc9ff83bd0406282c219862908ee0a92079c0ad0506016c3fa89fd24464c82056c28301e603dc1c380ad084d03de3b480f30eee0a0c18e80ad031248ac93f959f044231d448d40f3870e1daa056c0f32b3e0a4c05686e700c612b2079c1110226018c13440358dde00d2069c231044d02be12e8126805f1534017409d8e9a17ea04dc1a90d95012e3aa84288087108c1d6401d8aea097a007c66b0b9900160028539003900160258043001e0014049d171010f01e40034005815e0014007801d0e821bfc49c8c0b05c20dccb7c404b801e25fa002c00f12fe012c00e8663000a31e449c81070086459491587a322e205542c4932118a62c7c1be809f0ed23af2021c00f12fe003c647804b18ca1d0449c801d0dfe010c04e889110761cf45ae807917fe021c2fc8a8c810f1d0400e800f191e1bfc0258c651272010c04e88911076222c8ba873d16ba01e46a88bff252e026c0f7868480f3016c3d04043803a03cc5ff805b070e169c021400f801e01e43bb82fe80f3003c19e804b18ca24e43bb8ca50cb64f8444d878702660272007c9390096034c3bb8079190a041c8bb8c59003a1d0437f916522e20014007922b19aa024c558867b06da22443f2808717064e8cae0873f165d024e62c874b0bf614cc9bb95c1165e0e5404f94391d764f2c2d181790b2d01e6069833d139245dc3a589390e821c7c00e86ff00964f8444d87870cf6024c61b8a8122ca00142fd814118f201e457f40939272034c19e89c927c2227494b87410702170c44d8787003a1bfc8b2800f02821eb407b937702f2024a07bc00522e200743a086ff072a)))) (q (q (ReplayFast.packedGroup 6 0x21644b78069028e016410840f18e9a138c0788e6122d903c604e807d264203c42b495ae81e302cc3a684e30cea029a06fc099050e3d640bc8f74818b3aa40bc8ea0816f07741dd40b582e605e496240b3ac1602cc0a5814d049647141718033072e0f4c01280b5010a00fc65c40b5ac1601e401880b3029603ec37682e300660f4c182859b029a1c5421540b3849647141ca82e32c16482401987e101c603b202cc67300b102864918b4306fa2b2a04cc79b02f205fc7ad405184960142047c605067e1aac0434075814a005403a8469004d01d605280150e9201d4272876902a6148c27184b880eb00543a4802702a60af4038c18f06e901be6088bcb0bf22a7a000c02700a603c49b3825b246e4e0c101806f00e201d4aae81bf07d211bc18491b3022a297c13786f305ce0624337808f01260e5c13a80ab16260c0450b8e77018a0fd42c1821d058649e426687df005200043d88f3b06360422047c0fd060d01c6037802700a603c49b39383040648dc0ef8cbf0caa093430e807101ae236409584892c46024c1c6827505e6353c34e8365040901c6078802700a632fc0ef86550c3a04640f1824d00de4e0c91b9367024e024c1ce839704ea188c237848923661d6401086ef07ae1acc2c1406f80a603c4699863f01260e5c13a82f4807349bc015cca1023d009e0138397004e0264013839f0072220c01585b100e201bc2f994e080e3009c01c8d4902a6334407484a9060901be01585b1004e0e7c01c96231a92054c03786a52e1e0dfc03893830b9e02243478551040608b2044d46f2b3e0a82038c02b00de1a9401c917702a501be015806f0a9e15942e787770d1d01be015802700724dfc037817f0b7101be015802700724dfc01d817f1e8100ee0d2817f1d5d00ae013803900561ecc01d80578b2a16647f681a51e2d00ee01c86e3004d00ae01380390dc600e4013839f02a6107c295927b0962304c0a78595010636a413a402781e6023c01c962302a600ac06f85b1004e1ddc02b946f0b9e06e408982c5288e0dfc15088050d49009e01c808f0056037c2d880f302a600ec1d091a102c200c4295844922b2190c32587b5004d00ee01c808f0056037c34785b102a60b14a23837f0e16523c352403781120f2a015c08f00de044c015804908920b1429a80b4805705bc089839b011e01bc01c81530a5214f407996231a9254248d394e901c607e403581151826053c9378209007601c43c780b7022e0d2405983f5006e005c2b483db03620a0c16294b9051200ac10c87931c2e1e7c30f817701423b920d8cc7103a505be089803902a614a404788830b620b14a23816f03f25c6c0bc8181004e085470f416f940e11241278767004d044e01c808f11060e848d08e6301b6138c0b7817902fe2ca2079c23f0072044c07980f72642024c04780df0d1e1a94385837e822708fc089416f9106281c22480db09c6182c08fd4d11f69044e049808f0072220c06f85b10d1e03c4029858b0c7e4c3404285cf037215448478b7b09c6360206fc8830326304c61084e301c605ba047c0391a92054c4418395036e14a40478a0713f654248d394e9024a1da411f80b708361aac1d4823913f6106c35583a90072038c0a791a71bf6084205bc0630b3e044c05b81b11cb1023e01c8153036e14a41ca8d49110619bc0fc80db09c6023c11f811f01be17ac7108002823f00e4337888309c6036c03b81f902a614a46a4823d0006513c3e68223023e17940d7423d8b3e001a047c0390cde220c27180db00ee07e40a981b70a520e5411f823d2bd60254001806700ca490c047423d872a50e411e423f810a001a11ec1b70ed200e444181530a5213841c64003998e29fc0018b2b0d562e720dbc039110606dc0fc80db09c6067e0cf85dc836f06dc60b8038836f0e540db8a06847332fc13b87ed2a5906de01c8d492a12469c2ee80690b625a6c31f419f82fe0b620b0c8830dca1bb408f41298baa3602021c09b032e06ac7594037808600dc22683430825039e0bb81610c8100e60738039033e542409481fe833f039c55341298972038427140e7872e026401c8129207637c488386f5033e54240738f16825300e409481a103560e5c81a4129807204a47688d8309c60e5c2d09509058104a601c81a3072e16847888de92a12138c6dd40e789c6383201cc23d007102662d18006807300e40498039010a173c3478551000e537c11c84ea807308f404c8239036e00e4352855b09d6001c11e8099007208e40db86a50ab613ac3bb80a38b02005c2c24039847a02640db80390eee173c00383b4807308f404c82390b62090401c85cf037235e411f4039847a02640db868f0aba08e4120839509d614e422085b10b0e120425c8aa701c2273427195090abe0ebc178829906fe166c1c9817901460adc12990191d92341c2eb83f50072048c0738128848308f425c8aa701c2138c70d423da2ca08f211fc55f071908f611e85cf0a6e06da11ec7770b46537c3478239036e157411e81811cbd06de11f8dc7036d08fe1b5835d08d508f66cb817f072e138c7a990431db654243eb4239828605141a3836b168d0266a6f806f0972537c2d8874b09c608f4352823f013e0dfc16282390ace1e5c5539509011a05b42cf90171a0e1114ace8098847308f411c85ce847f1d2c271817902da) (ReplayFast.packedGroup 6 0x26403191a705da00dc079859b072646fc8de833520c500de010802319fe026403191a70e2a18e400b92d322ee07e405e801b002a01dc4ab93bb01c6161c03880370b360e4c3ff83851c5610ac12987e3048e176c9a981c1236e087402c82b501aa05e41b685af0c010356147910b1fde169411d40718d56166c1c98071031a1cdc36a84908047008407182ad002e220c01181532b3618e41a58015099e10dc0518671069e055c25b4023a2ee008c04c9463086e10ec3ca93530452048c2038393080608442fe8b21234d02660fc801b07a1008e96981e48043005c4418a0709c601dc3bb859f0b360e4c01081510cde006c1c283d1245602640118cc726360792010c393140e01dc44184e3004203a40018489004e0d3400d814b07a2028c0f296e1035d0336a23927f0071031602b917127f1030e02491a7097102dea238028816b0e0c1c08410816717fc9da85e0803f054c00f40ad802a054c002853703d21ddc2be409b8eee14dc15d40818aae052424b871d05c211440838373048a1fa441484d680871ddc121853b0eee010a028c1530009010e4d784748053010c014404bad3a4b4a01bcf2916ea427a002c01f072e001400f809b006e068c0ce80ad0101001600f8005037a026c01b81a30342012c8b680b300a24eec0238eab26d2058a059c04b000a007c0de8c50806f007c1cb80b5006e4eec05940b580961bd40258051006e138c04d816902ca05d471f409b806e012c04d8051016a02dc0ba903a816b02d405bc0370096026c02884e305ea1bd40d481811c8502d601b804b0167026c02884e31285026e00f804b01361dac013409b8136007a056c02701370e742374071870a00f201bc03700970e5c00f40378e9a1d2c3a480371bf2365c0e18658806f1d343a587490de21ba400f8005006e068c32c81450286012c2b28be70b521c9c27b8479078a2d2ca558084806f1d3401387490de61bc432a8649003e00146c381a90356355c68b839f073a50045d093bb04ea006418782a92d2e11e48c1401f81c2001401b85ad003e1a4407a84c3085e135201bc01f000a0dd4289938e803f02d49dd818e800b007c0138715000a00dc9dd84c526fa50d201bc01f004e1c5400280370599007e03c8031003601c400f80052776537c4d981ef09a901c601b801f000a4eec05a815a803f001400f83970ed5007ea6f8005006e04b42219383246e009c04d8071037e0e7c9dd81110216007c07594d5040e02b415382751afd02b61c8846e813701c438a93bb12660af49be40718e2a12b201bc74d0de2009c03880371a7e1d24a6f809b285a02ca04dc0710e9208c2038c7490ca619243a6800529be10044a38d971b1e24cc4d984cd088236fc23384e91b26110c0618d78806f1c5497d82d701fe1312002c005006e009c1cb839d00a203243868ccf09f50016038800506ea537c37486f10e92026c20082010a0224cc0dc8db6800b537c03883750126026c2008005015a02ce4d9815c813700dca6f894709d6355c0c88d78806f1d3403c803701660dd4271809b0e6a00c40c3409b8e9a02cc1ba84e30136349c05b409b81660dd401b809b070a4bf4066845710160d5a05bc375016b138c26a40b3806e0e5c04dc13b00a203243868ccf1c9239d4a0781c6806f1d340388079248e0e5c05d8051006e1862035c53d12664c0c2fa405f8c9a195c9b780cd08cd010e021809b1d7a06547db405185ca073a01bc0370be2018c08880c9199a2c4c06b8591015500de03181110192333458980d701560354032876d00f21a4c15385910956057a014c129043d006e01b801b0a7a18441ca843500a256443a684e3033e14f401440518e9a00dc00d853d072a10d427186110d2203d455340378c2200dc04e916d00f2006c29e80b31bba0e8499a8053032600bc018805106fa01aa028d16d003614f404e80b31bba4cd404d805f010100de04e916d003614f4059824b0e9a5bfc1cd81bb073a4cd421a8043006d011e37193631741006e0598047000e005c00d8079013a0e5416782d3073e53d4101861922da4e741cd80390b3605e40c0801300d6399c03b805080d7028435d836b07d9011e00d8079013a014c1ca839f019608d40184033aa1248ac6fa401b81661d3400d8007096610d4271815b2b22001c0ad8d0f005204f42ee4029a2e234e200dc74d003612cc21a84e30469006e04280b3002e011c91580f10496168c2cf859b0036281c03b80292dfe00ccac682eb016e0722014c09d0132281c12d8023198e01ac05a809913820314014817f1dca420c84084c920ad03161d0836f0132270406289ed1e6627c47b388ff01be0fd42f1831911b501ae9e581cb041651648f681e4804700f4355818d0e6e380a00dc59f008e038c156801b097e52f200dc0470166469c03480e30b36006c1d380770855006e03c80170e9a011c2d180b323420e841a5801b087e1ccc2ed859b049613048d3806300d603c42cf922b013a096c01181c12b5e15a41ed89d5086a56340e2812301ca2674129895700b203cc53a90531f6225b418c893b066503ce0bc91f080b300f402c8179173a1aac2844059892238ec35581fb20c1006e05991a700d221348c7801b074d011e078801700f202cc125874d008e0d5ca3f80a305d65b7c04285a30b3e166c14c82f103fe2a9c35581790202)) (q (ReplayFast.packedGroup 6 0xdbc354874b22ca10648b8838d028204bc29e913f00dd00ee121866906ca0da42f881431106054c20c82730076213c6bd403b848619a41a28867066e04bc19c40378b920db41b084f2806b056403b807d126100ce1c2800a80570fe41b28b8a804b0e742444013ad3a128c008d16501260054013917102fa1c54052847302aa1d2cb1180110ed21d8c3b385bd012e19e401c83490c7500468b8876922e2024c00a962302aa48dc1ed839f0f66009c0be80a50e960044121827303c2075408d863b137e39fa008d383073e005423b96231a92009c38a87630ece01cc2de866f01da19c40f385910a76098c0c5400d872e002e0158079001600c4029400b8056004c017800d00220e84999800b007e00a2005d3a30016557401280e3259900969d191c504ae4c8407c82550c9a01e401f827f00bd0046006802f0026004403e94f50742205c99a80a904a2579c9b080f708625404175803480230034015801307424ccc008400d873a004c00d83ef005e00948e280f9009a00341d9402580261b8c015800b26fe08fc3ac802529c100be02d802b8026002c015839f0036512c136402b8036004c015800b005e0f442d1826c805f53d400581bd074211242cd91a101c61c548e28257085500ae009802b005e00a49dd945d0b5a006c00581d8805f004c03e8033005e557405380bf102d00be009802b0e9a4e8c271802e806702c4009402f80160164966402b802632e4015807d29c201149b0402b837a004c371917100160e7400d87810eb201349bf40138026002c0178005005600cc3a684e30426039c6fe40338a7a1d34271847c805f004c02e93bb00165004375402b8026002c18085a30a45004e9d78007000900460038028801701e401b808f001614ec255400b806e0044005800529c20e7c8b8836f00f20e7425980128023002c8b8803706de001400885ad11ca00a4074802a80230dbc0058005006e00cc05b83a106de002c0148037000a02dc042801129ea032caf68197035200bc7d7828515e500ce005945d000900ae04e8150802302141b78011001600dc03c839d0736006c05d802b266600a2015c36f017645c4065932111ca065c0d4802f0d3605c41338fb1056a1742008c00b22e200dc1b78079003600440de8619000a004e026801306a250cc074805700da0d9c0504013803645c41b782eb0ed6023c05e80c480230dbc00d808529ea002c01b83a103a606cc00980330dde00ac1aa8011016d00ce042801b006e06cc0e9836f29ea002c1a9835100561cc49f880b68057195c32694f10bee03641ff82710b5a2bf4014401386de00dc1d094f513350046999927f03a60e82005c01b0b3e02142d1803706de01e400b808f001648ac00980112aba022c9fc80e3140d004603c8037011e0dbc302833f0d56021c00880a106d600aa008d1c5002201040f2401383a6512c1cd80cd018608941b6817900260372005c079006e023c29e836f275e0154050800b111644dc4cb803b06de148ca6280330a72199201dd55d097100de9d1836f006e0e7c1629361248e1b9c01d94eb2896030c0228049026e129201dc03700a601e401880b500e2491c9b082eb0df21bbc1b794f500f2166c2cf803b09fa161435193f90b6500ee05a93a3006e491c162807105960e7c01d956d005602f629c8a4a816b0dbc01b924726c20e7c04e8cb90089027603b807d016901c601b93bb058a0e7c024405d802e001202cc07d234e038c0318151291e4c3a023cb7b032e06a4691403786de4d8492394f505d600dc023917102a201dc03e80b52a1a16ac2674047806e0dbc012d24704a253d4012807700fa02d49c1844a804b4d8417594f5248e32e4012403786de1ebc9b082eb29ea491c9d182510b46011c01b917727f1011e1d080372dfe4c3a01dc05901aa01c401d80792746034c1b7809d002e011c0028367241202f202cd36100b20dbc038805d00fa24d202ec25100f200148b6876d06b255d42c282eb00ba118c22c4059807609441b7805900f2185c023803b2746034c9158367005500de01b83a081ab0dbc01d8071248e01e49d180d3013a482402383670f5e02f69b0859d032501c603c8070807701e401d807180e202f2069c1cd07020742023c0dd070207d201dc36f04a2011c1cf93a300f202749b0924705d64dfc1f7815100fa1c840518131018a1b2401d822a817b0afc1c0832a816b00a49dd825880e301c403c808f816a034a045c08b29d652ba045c03122ee022a038d171274601c43a5836f000e45dc02a814d0b3e02f49d1800706de01542cf814b055a05342b3825100e2006c2d180d5012a53ec356806323de13bc105808e81ab01c41b780d50a7a4e8c00383810b3e1e5421b83af0bae08ca06ad3a3000e01542cf814d00f245dc3628567041e03542d1805502960ab40a6801b01ae0acca7d82950f2a0ebcafc856e81af0a3402a814b055a0534128801b23de54341538de328c609941f080950c0e0f24031820b1e46426427789aa81ab001c8bb859f0e9602f698884e32d2e4c3c03191a710ba31343558c0904e60792038c071017a01e4069ca2906fa0fb205ec38307021044038c0f704a204ca02cc3592dbe148a01bc0d30895008e72281a51c3d0086441802101c6167c011807d09c64fe43ca8cff22ee0794054402380424eec2c3802319fe) (q (ReplayFast.packedGroup 6 0x1dc041800e800f0004b118027029e038c012400580f20024003803b0012000c01f8007000a002c0138001110605841c98034800b000400588830052138c002400b8002001c986808324fe01a406d9333184203a4013800300c20e340ef80f701dd001e00080090006006c019803f00164eec1c78006801700040048003007e006c441800b09c6001c10d863880170024001803f006600044418a070182038c03e8175264205444f99149021e12d403540078002281c0cf807708120252002c0472599000600180850022004c0018005000e0044b058000800f00540088003000a001c005812f248e077c0138091082e009200ac74d004e1bcc008800b08e10016005801709aa0e5c0018093002e001c00293b900160b0400a81db0d79005e00380052772002c00180112b52031c03d81f1002e1af435f8381072e005200bc00300a6001c00880c72b5201ec0f880191742033caba800527720e5c00182f3041a09d2002c005000608fa009c00d004d001e0098005000e007400880170cae002c001839d012646cc37c8531030e160200ec00b00362a9c00180850caa195c001812f0001005e06793688017002c0088d33002700442d1800480230024001803f0009002e0018187000a002c049804e8017000c3bb82170145002604280038012004c0058009000600449dd84b901c2138c04681ff02da3e642cd9019023a167c14c83f51d9202e429187770b0e005c0518441082a490c23d83fb10464c8c083883504661444306901d072a0e4c0d681a700920c940c280af2011005e005916480230014005c0030012038c00b922b0026002c8b8863902a201f4060400b8012004c00580090026000c07180990cde0344008400b80160e54010400b8012004c00180e30016304c00b922b04da00e40bc81810045005e00193bb0012004c00b85130b5a120417740038012004c001401582ce05b42c740138b460e5c01780408007004c8b88003003d004e55380090b36000c01381530e2a3842001caa70006006c67a40038012123c00481bd140e033c553806700ca018c50180d1019e49fc001819f00230024010800a8007018c93f888300ee019c0328a0301a2033c0048777004e01040a98d492c4619bc00b85290d8e09ec244831100061ccc1c9817b0bda179433882a7026900260048397008900260188015004e1c5402284dd0062002402184a3001201140188043003a00b400a80110a960e7c9c192370026009c1ce802b0dde1d8c39691b3020a1c344fa8d03009a282a015c009008a00c4021801d005a0054008854b073e4e0c91b8013004e1c543a49685087e00dc0f9830d0d86041c5088a131ffe00f402689532d8e258c08d401d802a009c397857509521b5ca1085010a2a0072004c031002a009c38a8011008a00ac0048051246e13740f9804b0ebe240c23b852080a30114018802b00120e7400a8027030600de00a923703e600dc025c7b302a6004c08b4037800a240c009857c801301140158031002a009c38a80112b3e002426e82f703ee00dc2828446806f40e47f5819b220900ae0188015004e1c540088749008a00dc015959f00120e7c26e82f7000a0e7402585051626289c03f84630e1a138c8d983090aaa30740f18227027d012e0188045002a00240fb959f088e0042015c037006200540088027008a0144015804b28de02cc23b92372706153c0f981052259012e01b8051005600c400a8011004e0114025856d0a6e151c1cf85750df614942828297021a08ccb5e8410809700dc028802b008a0e7c0188015002211dc022923703e6012c0a98347207e02b41b9846a8097011491b81f300620054013871509ba004423b85750df6012c11b847f0506027c08393ff1d81012e1b987f70286446481f85050ece1ecc9ea84f4805700c400a804509e600ac025801300aa15d4a0084f1246e041c1b981f31fe101560189171009500de0188015002214ec01880150022011402b8009006e0fbc37186bd00b205ac02a8477073e005491b81f300b6041c23f85750e5e00748ee405b93ba3f52004c0152c46054c00485770111016601880150d7a0d840088045006e11dc29b81b522e215d437d923703320dcc0f986d880af00140188015002214ec0188015008a009c38a84dd073a48dc1cf86bd0e92015c0b580590ebe15dc009847f03e602ac508810709c6277202cc031002a015400840578062011400a80270e2a137435e814306e60d847d1865d0aea15e405681b480ab14dc23540518062005429d8010809b00f40f5830c80130034013807d01921c3400481392365012e04d81d6808b012c4418045140e038c9dd8031002a01d4013812502a6304c38a80130182106c3b387630a4e10fc216896e808b012c44184e3006200540fc80db008a1d8c0cf404b800a00c407084b9154e1da427181ec80930bc42718df6808b07f4013403b806200fc00281f901c6304c9dd80c08023009c38a803b0442010450080450126012c8b284a3002215dc37d8e1126b207e49a9822710c628641d4822f0f3a18ec8884045807601041108243008a113c1ee83b901021252022c153128e36d41b28769206a0dcc29c8bb4808345c4028403b8d5200ec60882430cd2009c251841922e209cc29e8d7b0cc60f3401f81212706040a01dc2430cd21bfc1b280310076) (ReplayFast.packedGroup 1 0x8005001a000600180850002024c354400180060004042821a800300040a98041000214a4001874b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34991 : (runProg 6 (evenMask 217) (s34991,get4 s34991 0) p34991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h94 h96 h102 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34991 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7281,(R u1 Z5 1)⟩,⟨Z950,Z4701,Z950,Z950⟩,⟨(R u68 Z1854 68),(R Z5563 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6618,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R Z7447 u94 94),(R u65 Z214 65)⟩,⟨(R Z1128 u94 94),Z5161,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2058 102),(R Z5811 u124 124),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u53 Z2809 53),Z6820,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4258,Z7730,(R Z487 u78 78)⟩,⟨Z1322,(R Z5282 u124 124),Z1322,Z1322⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z6977,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4596,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u15 Z1572 15),Z5413,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2451 u79 79),(R Z6254 u94 94),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7123,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7322 u94 94),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z4723 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z5580,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2715,Z6718,Z2715,Z2715⟩⟩,⟨⟨Z304,Z3885,Z7480,Z304⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5832 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2847 117),Z6886,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4314 u91 91),Z7818,(R u4 Z560 4)⟩,⟨Z1366,(R Z5300 u124 124),Z1366,Z1366⟩,⟨(R u46 Z2297 46),Z6054,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u57 Z3010 57),Z7007,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4636,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5460 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2489,Z6306,Z2489,Z2489⟩,⟨Z3412,(R Z7178 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,Z7365,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),Z5071,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6746,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4169,Z7576,(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),Z5200,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5848,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u128 Z2903 128),Z6911,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z599,(R Z4364 u91 91),Z599,Z599⟩,⟨Z1469,(R Z5325 u91 91),Z1469,Z1469⟩,⟨Z2403,Z6114,Z2403,Z2403⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7050,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z811,Z4654,Z811,Z811⟩,⟨(R u106 Z1752 106),(R Z5488 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2582,Z6366,Z2582,Z2582⟩,⟨Z3467,Z7200,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,Z7421,(R u68 Z167 68)⟩,⟨Z1090,(R Z5098 u91 91),Z1090,Z1090⟩,⟨Z2018,Z5790,Z2018,Z2018⟩,⟨(R u53 Z2757 53),Z6777,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R Z7644 u94 94),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R Z5866 u124 124),Z2220,Z2220⟩,⟨(R u121 Z2931 121),Z6934,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4526,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u14 Z1508 14),Z5395,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u15 Z2419 15),(R Z6193 u94 94),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u128 Z3242 128),Z7073,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z901,Z4676,Z901,Z901⟩,⟨Z1816,(R (R Z5506 u91 91) u124 124),Z1816,Z1816⟩,⟨Z2635,(R Z6494 u94 94),Z2635,Z2635⟩,⟨Z3550,Z7243,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z7293,(R u65 Z20 65)⟩,⟨(R Z968 u91 91),Z4706,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z5567,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,Z6642,Z2674,Z2674⟩⟩,⟨⟨Z228,Z3868,Z7454,Z228⟩,⟨Z1137,Z5165,Z1137,Z1137⟩,⟨(R u102 Z2067 102),(R Z5815 u124 124),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2819 53),(R Z6829 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,Z4282,(R Z7739 u94 94),Z517⟩,⟨(R Z1335 u94 94),Z5286,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2252,Z6018,Z2252,Z2252⟩,⟨(R u57 Z2955 57),Z6983,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4612 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1588 96),Z5417,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2455 46),Z6262,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3337,(R Z7132 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,Z7334,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4727 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1954 102),(R Z5584 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2721 53),Z6728,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3954,(R Z7502 u94 94),(R Z329 u79 79)⟩,⟨Z1177,Z5185,Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z5836 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2875,(R Z6891 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z566 4),(R Z4338 u91 91),Z7834,(R u4 Z566 4)⟩,⟨Z1397,Z5306,Z1397,Z1397⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨(R u57 Z3014 57),Z7025,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4641,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u65 Z1698 65),(R Z5474 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2499 128),Z6316,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3418,Z7183,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,Z7385,(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z5077,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,Z5731,Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z6753,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4175,Z7586,(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),Z5206,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5852,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2914 57),Z6917,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4392,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1473,Z5333,Z1473,Z1473⟩,⟨Z2407,Z6134,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7058 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4662 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5492 u91 91),Z1782,Z1782⟩,⟨Z2599,Z6406,Z2599,Z2599⟩,⟨Z3493,Z7218,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3826,Z7428,(R u68 Z171 68)⟩,⟨Z1100,Z5104,Z1100,Z1100⟩,⟨Z2025,Z5794,Z2025,Z2025⟩,⟨(R u117 Z2780 117),Z6786,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R Z7649 u94 94),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5232 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z5870 u124 124),Z2224,Z2224⟩,⟨(R u121 Z2935 121),Z6939,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4533,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1518,Z5401,Z1518,Z1518⟩,⟨Z2429,Z6206,Z2429,Z2429⟩,⟨(R u128 Z3247 128),Z7079,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z914,(R Z4684 u124 124),Z914,Z914⟩,⟨(R u4 Z1825 4),Z5537,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z6536 u94 94),Z2646,Z2646⟩,⟨Z3574,(R Z7251 u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7297 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4712 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z5571,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,Z6664,Z2680,Z2680⟩⟩,⟨⟨(R u102 Z264 102),Z3876,Z7459,(R u102 Z264 102)⟩,⟨Z1153,Z5170,Z1153,Z1153⟩,⟨(R u102 Z2072 102),(R Z5820 u124 124),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2833 117),(R Z6842 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4294,(R Z7757 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1339 u94 94),Z5291,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2268 u42 42),Z6034,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6992 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4620,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1638 96),(R Z5425 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2465 46),Z6274,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3352,Z7140,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7344,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4731,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1966 102),Z5718,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2728 53),Z6736,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,(R Z4130 u91 91),(R Z7512 u94 94),Z334⟩,⟨Z1181,Z5189,Z1181,Z1181⟩,⟨(R u121 Z2128 121),(R Z5840 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2883 u64 64),Z6901,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4346 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),(R Z5310 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),Z6082,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3039 121),Z7037,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4645,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5478 u91 91) u124 124),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6326,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,Z7190,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R Z7401 u94 94),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z5085 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2005,Z5737,Z2005,Z2005⟩,⟨(R u117 Z2748 117),Z6761,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4182,Z7599,(R u68 Z372 68)⟩,⟨Z1221,(R Z5214 u91 91),Z1221,Z1221⟩,⟨Z2196,(R Z5857 u124 124),Z2196,Z2196⟩,⟨(R u57 Z2920 57),(R Z6922 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4406,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1495 u94 94),Z5339,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2411 15),Z6158,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3180 u64 64),Z7063,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z864,Z4666,Z864,Z864⟩,⟨Z1790,(R (R Z5496 u91 91) u124 124),Z1790,Z1790⟩,⟨Z2607,Z6442,Z2607,Z2607⟩,⟨Z3505,(R Z7228 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R Z7434 u94 94),Z175⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨Z2029,(R Z5799 u124 124),Z2029,Z2029⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6791,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4242 u124 124),Z7657,(R u65 Z431 65)⟩,⟨Z1300,Z5260,Z1300,Z1300⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨(R u121 Z2940 121),Z6944,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4544 u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1564,(R Z5405 u124 124),Z1564,Z1564⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨(R u128 Z3293 128),Z7095,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z922,Z4689,Z922,Z922⟩,⟨(R u4 Z1833 4),Z5551,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z6560 u94 94),Z2658,Z2658⟩,⟨Z3585,Z7259,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7302,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4719,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5576,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2693,Z6682,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z289 15),Z3881,Z7472,(R u15 Z289 15)⟩,⟨Z1158,Z5174,Z1158,Z1158⟩,⟨(R u57 Z2097 57),Z5826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),Z6853,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,Z7782,(R u4 Z551 4)⟩,⟨Z1349,(R Z5295 u124 124),Z1349,Z1349⟩,⟨(R u106 Z2279 106),Z6042,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3000 57),(R Z6999 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4628,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1649 96),(R Z5430 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2485,Z6286,Z2485,Z2485⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,(R Z7357 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5065,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1973 102),(R Z5722 u124 124),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2735 53),Z6741,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4162,(R Z7528 u94 94),(R u4 Z341 4)⟩,⟨Z1192,(R Z5193 u91 91),Z1192,Z1192⟩,⟨(R u106 Z2176 106),(R Z5844 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2896 128),Z6906,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4356 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1432 96),(R Z5320 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z6102,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R Z3073 u64 64),(R Z7043 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4649,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5484 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6342,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3460,Z7195,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,Z7414,(R u68 Z163 68)⟩,⟨Z1070,(R Z5093 u91 91),Z1070,Z1070⟩,⟨Z2011,Z5749,Z2011,Z2011⟩,⟨(R u117 Z2752 117),(R Z6769 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,Z7635,(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),(R Z5220 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2214,(R Z5861 u124 124),Z2214,Z2214⟩,⟨(R u57 Z2927 57),Z6927,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4520,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1499,Z5388,Z1499,Z1499⟩,⟨Z2415,Z6174,Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z7069,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z892,Z4670,Z892,Z892⟩,⟨Z1808,(R Z5502 u91 91),Z1808,Z1808⟩,⟨Z2611,Z6466,Z2611,Z2611⟩,⟨Z3536,Z7235,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3841,Z7439,(R u65 Z207 65)⟩,⟨(R Z1124 u94 94),Z5146,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,Z5803,Z2047,Z2047⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6803,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨Z469,Z4248,(R Z7688 u94 94),Z469⟩,⟨Z1312,Z5277,Z1312,Z1312⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z6968,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4552,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1568,(R Z5409 u124 124),Z1568,Z1568⟩,⟨Z2444,Z6236,Z2444,Z2444⟩,⟨(R u128 Z3304 128),(R Z7108 u94 94),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z938,Z4693,Z938,Z938⟩,⟨(R u4 Z1838 4),Z5557,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,Z6592,Z2662,Z2662⟩,⟨Z3593,Z7269,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7284,(R u1 Z7 1)⟩,⟨(R Z964 u91 91),Z4702,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z5564,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6622,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R Z7448 u94 94),(R u65 Z218 65)⟩,⟨Z1129,(R Z5162 u124 124),Z1129,Z1129⟩,⟨(R u102 Z2059 102),Z5812,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u53 Z2810 53),Z6824,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,Z4270,(R Z7735 u94 94),Z493⟩,⟨Z1328,Z5283,Z1328,Z1328⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z6979,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z673 14),Z4600,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u15 Z1573 15),Z5414,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2452 u79 79),(R Z6256 u94 94),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,Z7323,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z4724 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),(R Z5581 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2716 u124 124),(R Z6721 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z317,Z3886,Z7481,Z317⟩,⟨Z1172,(R Z5180 u124 124),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5833,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2848 117),Z6888,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4326 u91 91),Z7821,(R u4 Z561 4)⟩,⟨Z1367,Z5301,Z1367,Z1367⟩,⟨(R u46 Z2299 46),Z6058,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3011 57),Z7020,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4637 u124 124),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u1 Z1663 1),(R (R Z5461 u91 91) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2490 128),(R Z6310 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3413,Z7179,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,Z7367,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),Z5072,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1982,Z5728,Z1982,Z1982⟩,⟨(R u117 Z2740 117),Z6748,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R Z7578 u94 94),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),Z5201,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5849,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2904,Z6912,Z2904,Z2904⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4366 u91 91),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1470,(R Z5326 u91 91),Z1470,Z1470⟩,⟨Z2404,Z6118,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7053,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5489 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2583,Z6378,Z2583,Z2583⟩,⟨Z3488,(R Z7205 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,Z7423,(R u68 Z168 68)⟩,⟨Z1093,(R (R Z5099 u91 91) u124 124),Z1093,Z1093⟩,⟨Z2021,Z5791,Z2021,Z2021⟩,⟨(R u53 Z2758 53),Z6781,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4218,(R Z7645 u94 94),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5228,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,(R Z5867 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2932 121),Z6935,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4528,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1509,Z5396,Z1509,Z1509⟩,⟨(R u15 Z2420 15),(R Z6194 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 Z3243 128),Z7075,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z908,Z4678,Z908,Z908⟩,⟨Z1817,(R (R Z5507 u91 91) u124 124),Z1817,Z1817⟩,⟨Z2639,Z6510,Z2639,Z2639⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z7294,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z4707,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),Z5568,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2675,Z6646,Z2675,Z2675⟩⟩,⟨⟨(R Z251 u38 38),Z3873,Z7455,(R Z251 u38 38)⟩,⟨Z1146,Z5166,Z1146,Z1146⟩,⟨(R u102 Z2068 102),Z5816,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2820 53),Z6831,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4286,(R Z7752 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1336 u94 94),Z5288,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2264 u42 42),Z6020,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2977 121),Z6986,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4614,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1594,(R Z5420 u91 91),Z1594,Z1594⟩,⟨(R u46 Z2456 46),Z6266,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3339,(R Z7134 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,Z7338,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4728 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1957 102),(R Z5585 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2724 53),Z6732,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z330,Z3958,Z7507,Z330⟩,⟨Z1178,Z5186,Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z5837,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6892,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R Z4341 u91 91),Z7835,(R u68 Z574 68)⟩,⟨Z1398,(R Z5307 u124 124),Z1398,Z1398⟩,⟨(R Z2342 u110 110),Z6074,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3015 57),Z7028,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4642,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u65 Z1700 65),(R Z5475 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2500 128),Z6318,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3420,Z7185,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,Z7389,(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z5080,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2001,Z5734,Z2001,Z2001⟩,⟨(R u117 Z2744 117),(R Z6754 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4178 u124 124),(R Z7588 u94 94),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),Z5207,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5854 u124 124),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2916 57),Z6919,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z644,Z4394,Z644,Z644⟩,⟨Z1485,Z5335,Z1485,Z1485⟩,⟨(R u15 Z2408 15),Z6138,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7059,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4663 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5493 u91 91),Z1787,Z1787⟩,⟨Z2601,(R Z6410 u94 94),Z2601,Z2601⟩,⟨Z3495,Z7220,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3827,Z7429,(R u68 Z172 68)⟩,⟨Z1101,Z5108,Z1101,Z1101⟩,⟨Z2026,Z5795,Z2026,Z2026⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6787,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4230,(R Z7650 u94 94),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5233,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z5871,Z2225,Z2225⟩,⟨(R u121 Z2936 121),Z6940,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4534,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u14 Z1519 14),Z5402,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2430,Z6210,Z2430,Z2430⟩,⟨Z3255,Z7080,Z3255,Z3255⟩⟩,⟨⟨Z915,Z4685,Z915,Z915⟩,⟨(R u4 Z1827 4),Z5538,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,(R Z6542 u94 94),Z2647,Z2647⟩,⟨Z3575,(R Z7252 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7298,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4714,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1888 53),Z5572,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,Z6666,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z270 102),Z3877,Z7468,(R u102 Z270 102)⟩,⟨Z1154,Z5171,Z1154,Z1154⟩,⟨Z2081,Z5821,Z2081,Z2081⟩,⟨(R u117 Z2834 117),(R Z6843 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4298,(R Z7760 u94 94),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1340 u94 94),Z5292,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2269 106),Z6036,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2981 121),(R Z6995 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4622,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5427 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u46 Z2467 46),Z6276,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3353,Z7142,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,Z7350,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z4732,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1969 102),Z5719,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2729 53),Z6737,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4134,Z7514,(R u4 Z335 4)⟩,⟨Z1182,(R Z5190 u124 124),Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z5841,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2890 128),Z6902,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4348 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1419 u32 32),(R Z5311 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨(R (R Z3050 u91 91) u124 124),Z7038,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z731 15),Z4646,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),(R Z5479 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6328,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,Z7191,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3783,Z7411,(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),Z5086,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,Z5739,Z2007,Z2007⟩,⟨(R u117 Z2749 117),Z6764,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4184,Z7602,(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),(R Z5215 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,Z5858,Z2198,Z2198⟩,⟨(R u57 Z2921 57),Z6923,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4410 u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1496 u94 94),(R Z5370 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,Z6160,Z2412,Z2412⟩,⟨(R (R Z3209 u94 94) u110 110),Z7065,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z882,Z4667,Z882,Z882⟩,⟨Z1802,(R Z5497 u91 91),Z1802,Z1802⟩,⟨Z2608,(R Z6454 u94 94),Z2608,Z2608⟩,⟨Z3527,Z7229,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3832,Z7435,(R u1 Z176 1)⟩,⟨Z1118,Z5139,Z1118,Z1118⟩,⟨Z2030,Z5800,Z2030,Z2030⟩,⟨(R u117 Z2786 117),Z6795,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z436,Z4245,Z7658,Z436⟩,⟨Z1302,Z5262,Z1302,Z1302⟩,⟨Z2233,Z5962,Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R Z6949 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4546,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u15 Z1565 15),Z5406,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2438,Z6224,Z2438,Z2438⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7096,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z926,Z4690,Z926,Z926⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2659,(R Z6562 u94 94),Z2659,Z2659⟩,⟨Z3586,Z7260,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,Z7304,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4720,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5577,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2699,Z6702,Z2699,Z2699⟩⟩,⟨⟨(R u15 Z290 15),Z3882,Z7474,(R u15 Z290 15)⟩,⟨Z1160,(R Z5175 u124 124),Z1160,Z1160⟩,⟨(R u57 Z2099 57),Z5827,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2844 117),Z6875,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4309,Z7784,(R u4 Z554 4)⟩,⟨Z1358,Z5296,Z1358,Z1358⟩,⟨(R u106 Z2281 106),Z6044,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3001 57),Z7003,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4629,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5456 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2486 128),Z6294,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3375,Z7175,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,(R Z7359 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z5066,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5723,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2736 53),Z6742,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4164,Z7567,(R u4 Z345 4)⟩,⟨Z1195,Z5194,Z1195,Z1195⟩,⟨(R u106 Z2177 106),Z5845,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z2899 128),(R Z6907 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4357 u91 91) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5321 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6106,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R Z3074 u64 64),Z7044,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z771 14),Z4650,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u102 Z1744 102),(R (R Z5485 u91 91) u124 124),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3462,Z7196,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,Z7417,(R u68 Z164 68)⟩,⟨Z1076,(R Z5094 u91 91),Z1076,Z1076⟩,⟨Z2012,(R Z5750 u124 124),Z2012,Z2012⟩,⟨Z2753,Z6770,Z2753,Z2753⟩⟩,⟨⟨Z384,(R Z4193 u91 91),Z7637,Z384⟩,⟨Z1231,(R Z5221 u91 91),Z1231,Z1231⟩,⟨Z2215,Z5862,Z2215,Z2215⟩,⟨(R u57 Z2928 57),Z6929,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4522,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1505,Z5390,Z1505,Z1505⟩,⟨(R u15 Z2416 15),Z6176,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3234 u64 64),Z7070,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z895,Z4672,Z895,Z895⟩,⟨Z1813,(R (R Z5503 u91 91) u124 124),Z1813,Z1813⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,⟨Z3540,(R Z7238 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3854,Z7441,(R u65 Z208 65)⟩,⟨Z1125,Z5157,Z1125,Z1125⟩,⟨(R Z2052 u38 38),(R Z5804 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2806,Z6809,Z2806,Z2806⟩⟩,⟨⟨(R u106 Z470 106),Z4250,(R Z7695 u94 94),(R u106 Z470 106)⟩,⟨Z1313,Z5278,Z1313,Z1313⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨(R u121 Z2945 121),(R Z6972 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4590,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u15 Z1569 15),Z5410,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2448,Z6238,Z2448,Z2448⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7109,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z940,Z4694,Z940,Z940⟩,⟨(R u68 Z1848 68),Z5559,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,Z6594,Z2663,Z2663⟩,⟨Z3594,Z7275,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7285,(R u1 Z14 1)⟩,⟨Z966,Z4704,Z966,Z966⟩,⟨(R u68 Z1859 68),Z5565,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z6630,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z219 65),Z3862,(R Z7450 u94 94),(R u65 Z219 65)⟩,⟨Z1134,Z5163,Z1134,Z1134⟩,⟨(R u102 Z2060 102),Z5813,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u53 Z2817 53),Z6826,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z505 15),Z4278,(R Z7736 u94 94),(R u15 Z505 15)⟩,⟨Z1329,Z5284,Z1329,Z1329⟩,⟨Z2248,Z6002,Z2248,Z2248⟩,⟨(R u57 Z2951 57),Z6980,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4606,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1581 96),(R Z5415 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2453 u79 79),Z6258,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3325,(R Z7128 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7329,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z4725 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z5582,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2717 u124 124),Z6722,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z323,Z3930,Z7486,Z323⟩,⟨Z1174,Z5181,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5834,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2857,Z6889,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z563 4),(R Z4328 u91 91),Z7824,(R u4 Z563 4)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨Z2321,(R Z6062 u94 94),Z2321,Z2321⟩,⟨(R u57 Z3012 57),Z7022,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4638 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1668 1),(R Z5462 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u128 Z2497 128),(R Z6312 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,Z7380,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5073 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1984,(R Z5729 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z6749,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4171,Z7579,(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),Z5202,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5850 u124 124),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u128 Z2905 128),Z6914,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4368 u91 91),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1471,Z5329,Z1471,Z1471⟩,⟨(R u15 Z2405 15),Z6126,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7056,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4660,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5490 u91 91),Z1765,Z1765⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3489,Z7212,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3809,(R Z7424 u94 94),(R u68 Z169 68)⟩,⟨Z1098,(R Z5100 u91 91),Z1098,Z1098⟩,⟨Z2022,Z5792,Z2022,Z2022⟩,⟨(R u53 Z2760 53),(R Z6783 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4224,(R Z7646 u94 94),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5229,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z6936 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4529,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1510 14),Z5398,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u15 Z2421 15),Z6200,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u128 Z3244 128),Z7076,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z911,Z4680,Z911,Z911⟩,⟨Z1818,(R Z5508 u91 91),Z1818,Z1818⟩,⟨Z2644,Z6526,Z2644,Z2644⟩,⟨Z3566,Z7246,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z7295,(R u65 Z22 65)⟩,⟨Z970,Z4708,Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z5569 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2677,Z6654,Z2677,Z2677⟩⟩,⟨⟨Z257,Z3874,Z7456,Z257⟩,⟨Z1150,Z5168,Z1150,Z1150⟩,⟨(R u102 Z2070 102),Z5817,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u53 Z2821 53),(R Z6839 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4290,(R Z7754 u94 94),(R Z541 u79 79)⟩,⟨(R Z1337 u94 94),(R Z5289 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2266 u42 42),Z6022,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6989,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4616,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5423 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u46 Z2458 46),Z6270,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3341,(R Z7135 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,Z7340,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4729,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1962 102),Z5586,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2725 53),Z6733,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4122,Z7509,(R Z332 u79 79)⟩,⟨Z1179,(R Z5187 u124 124),Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z6895,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4342 u91 91),Z7840,(R u68 Z577 68)⟩,⟨Z1403,Z5308,Z1403,Z1403⟩,⟨(R Z2344 u110 110),Z6078,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3036 121),Z7029,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4643,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1706,(R Z5476 u91 91),Z1706,Z1706⟩,⟨(R Z2502 u110 110),Z6322,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3422,Z7186,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,Z7395,(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z5081,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2003,(R Z5735 u124 124),Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z6755,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4179 u124 124),(R Z7594 u94 94),(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),(R Z5208 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z6920,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z645,Z4396,Z645,Z645⟩,⟨Z1487,Z5336,Z1487,Z1487⟩,⟨Z2409,Z6142,Z2409,Z2409⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7061,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4664 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5494 u91 91),Z1788,Z1788⟩,⟨Z2602,Z6414,Z2602,Z2602⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3828,Z7431,(R u68 Z173 68)⟩,⟨Z1105,(R Z5112 u124 124),Z1105,Z1105⟩,⟨Z2027,Z5797,Z2027,Z2027⟩,⟨(R u117 Z2783 117),Z6788,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4233,Z7654,(R u65 Z428 65)⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨Z2226,(R Z5872 u124 124),Z2226,Z2226⟩,⟨(R u121 Z2937 121),Z6941,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4538,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u14 Z1520 14),Z5403,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2432,Z6212,Z2432,Z2432⟩,⟨Z3256,(R Z7085 u94 94),Z3256,Z3256⟩⟩,⟨⟨Z916,Z4686,Z916,Z916⟩,⟨(R u4 Z1828 4),(R Z5539 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R Z6546 u94 94),Z2648,Z2648⟩,⟨Z3577,(R Z7254 u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7300,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4716,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5573,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2690,Z6678,Z2690,Z2690⟩⟩,⟨⟨(R Z275 u78 78),Z3879,Z7469,(R Z275 u78 78)⟩,⟨Z1155,Z5172,Z1155,Z1155⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u117 Z2835 117),(R Z6845 u94 94),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R Z4302 u124 124),(R Z7766 u94 94),Z546⟩,⟨Z1346,Z5293,Z1346,Z1346⟩,⟨(R u106 Z2270 106),Z6038,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6996 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4624,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5428 u91 91) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u46 Z2469 46),Z6282,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3355,Z7143,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,(R Z7353 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5058 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5720,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2731 53),(R Z6738 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4158,(R Z7522 u94 94),(R u4 Z339 4)⟩,⟨Z1186,(R Z5191 u124 124),Z1186,Z1186⟩,⟨(R u106 Z2166 106),Z5842,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z2893 128),Z6904,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4349 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),Z5312,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2351 46),Z6092,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3068,Z7040,Z3068,Z3068⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4647,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5481 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7192 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,Z7412,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z5087,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,(R Z5747 u124 124),Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z6767,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4186,Z7618,(R u68 Z377 68)⟩,⟨(R u96 Z1223 96),(R Z5216 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2207,Z5859,Z2207,Z2207⟩,⟨(R u57 Z2922 57),Z6925,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4414,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1497 u94 94),Z5371,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2413,Z6170,Z2413,Z2413⟩,⟨Z3211,Z7066,Z3211,Z3211⟩⟩,⟨⟨Z885,Z4668,Z885,Z885⟩,⟨Z1803,(R Z5498 u91 91),Z1803,Z1803⟩,⟨Z2609,(R Z6456 u94 94),Z2609,Z2609⟩,⟨Z3531,Z7232,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3835,Z7437,(R u65 Z202 65)⟩,⟨Z1121,Z5142,Z1121,Z1121⟩,⟨Z2036,Z5801,Z2036,Z2036⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6796 u94 94),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z440,Z4246,Z7673,Z440⟩,⟨Z1305,Z5266,Z1305,Z1305⟩,⟨Z2234,Z5966,Z2234,Z2234⟩,⟨(R u121 Z2942 121),(R Z6961 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4548,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1566,Z5407,Z1566,Z1566⟩,⟨Z2439,Z6226,Z2439,Z2439⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7097 u94 94),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z928,Z4691,Z928,Z928⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z6578,Z2660,Z2660⟩,⟨Z3589,Z7262,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,Z7305,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4721 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),(R Z5578 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2713 u124 124),Z6713,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u15 Z295 15),Z3883,Z7476,(R u15 Z295 15)⟩,⟨Z1161,Z5176,Z1161,Z1161⟩,⟨(R u57 Z2100 57),Z5828,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),Z6884,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,Z7788,(R u4 Z555 4)⟩,⟨Z1363,Z5297,Z1363,Z1363⟩,⟨(R Z2293 u124 124),Z6046,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3002 57),Z7004,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4630,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5457 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2487,Z6298,Z2487,Z2487⟩,⟨Z3382,Z7176,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R Z7360 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),Z5067,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5724,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2737 117),Z6743,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4166,(R Z7568 u94 94),(R u4 Z346 4)⟩,⟨Z1198,Z5197,Z1198,Z1198⟩,⟨(R u106 Z2178 106),Z5846,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z2900 128),Z6908,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4358 u91 91) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z5323 u91 91),Z1447,Z1447⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨(R Z3075 u64 64),Z7047,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4652,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u106 Z1746 106),(R Z5486 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3463,Z7197,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,Z7418,(R u68 Z165 68)⟩,⟨Z1087,(R Z5095 u91 91),Z1087,Z1087⟩,⟨Z2014,Z5752,Z2014,Z2014⟩,⟨(R u53 Z2754 53),Z6773,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,(R Z4194 u91 91),Z7641,Z387⟩,⟨(R u57 Z1239 57),Z5224,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,Z5864,Z2216,Z2216⟩,⟨(R u57 Z2929 57),Z6930,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4524,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u14 Z1506 14),Z5393,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u15 Z2417 15),Z6182,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3235 u64 64),Z7071,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z897,Z4673,Z897,Z897⟩,⟨Z1814,(R Z5504 u91 91),Z1814,Z1814⟩,⟨Z2623,Z6482,Z2623,Z2623⟩,⟨Z3543,Z7239,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3858,Z7442,(R u65 Z212 65)⟩,⟨(R Z1126 u94 94),Z5158,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,Z5805,Z2055,Z2055⟩,⟨(R u53 Z2807 53),Z6818,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 Z476 106),Z4252,Z7699,(R u106 Z476 106)⟩,⟨Z1316,Z5279,Z1316,Z1316⟩,⟨Z2239,Z5982,Z2239,Z2239⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4592,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u15 Z1570 15),Z5411,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2449 u79 79),Z6242,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7118 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z941,(R Z4697 u124 124),Z941,Z941⟩,⟨(R u68 Z1851 68),Z5561,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3595,Z7278,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7290,(R u1 Z18 1)⟩,⟨(R Z967 u91 91),Z4705,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z5566,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2671,Z6634,Z2671,Z2671⟩⟩,⟨⟨Z225,Z3866,(R Z7451 u94 94),Z225⟩,⟨Z1135,Z5164,Z1135,Z1135⟩,⟨Z2062,(R Z5814 u124 124),Z2062,Z2062⟩,⟨(R u53 Z2818 53),Z6827,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4280,(R Z7738 u94 94),(R u15 Z512 15)⟩,⟨Z1334,Z5285,Z1334,Z1334⟩,⟨Z2250,Z6006,Z2250,Z2250⟩,⟨(R u57 Z2953 57),(R Z6982 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4608,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1583 96),(R Z5416 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3331,(R Z7131 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,(R Z7333 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4726 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1951 102),Z5583,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2718 u124 124),Z6725,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3950,Z7501,(R Z328 u79 79)⟩,⟨Z1176,Z5182,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5835 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2859,Z6890,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R Z4336 u91 91),Z7825,(R u4 Z564 4)⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨Z2334,Z6066,Z2334,Z2334⟩,⟨(R u57 Z3013 57),Z7024,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4640 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u65 Z1689 65),(R Z5473 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z6314,Z2498,Z2498⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,Z7383,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),Z5074,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1986,Z5730,Z1986,Z1986⟩,⟨(R u117 Z2742 117),Z6752,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4174,Z7582,(R u68 Z361 68)⟩,⟨Z1212,(R Z5205 u124 124),Z1212,Z1212⟩,⟨(R u106 Z2186 106),(R Z5851 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2908,Z6915,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z609 14),Z4390,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1472,Z5332,Z1472,Z1472⟩,⟨Z2406,(R Z6130 u94 94),Z2406,Z2406⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7057,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4661 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1777,(R (R Z5491 u91 91) u124 124),Z1777,Z1777⟩,⟨Z2598,Z6402,Z2598,Z2598⟩,⟨Z3491,(R Z7217 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3823,Z7425,(R u68 Z170 68)⟩,⟨Z1099,(R Z5101 u91 91),Z1099,Z1099⟩,⟨Z2024,(R Z5793 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2762 53),Z6784,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4225,(R Z7647 u94 94),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5231,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z5869 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2934 121),Z6937,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4532,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u14 Z1517 14),(R Z5400 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2428,Z6202,Z2428,Z2428⟩,⟨(R u128 Z3245 128),Z7077,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z913,(R Z4682 u124 124),Z913,Z913⟩,⟨(R u4 Z1822 4),Z5534,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z6534 u94 94),Z2645,Z2645⟩,⟨Z3568,(R Z7248 u94 94),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z7296,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4710 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨Z2679,Z6662,Z2679,Z2679⟩⟩,⟨⟨(R u102 Z258 102),Z3875,Z7458,(R u102 Z258 102)⟩,⟨Z1151,(R Z5169 u124 124),Z1151,Z1151⟩,⟨(R u102 Z2071 102),Z5819,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u53 Z2822 53),(R Z6841 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4293,(R Z7756 u94 94),(R Z543 u91 91)⟩,⟨Z1338,Z5290,Z1338,Z1338⟩,⟨Z2267,Z6030,Z2267,Z2267⟩,⟨(R u121 Z2979 121),Z6990,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4618,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1637 96),(R Z5424 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2459,Z6272,Z2459,Z2459⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3724,(R Z7343 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4730,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1963 102),Z5717,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2726 53),Z6734,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z333 u79 79),Z4126,Z7510,(R Z333 u79 79)⟩,⟨Z1180,Z5188,Z1180,Z1180⟩,⟨(R u121 Z2126 121),Z5839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2881 u64 64),Z6898,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4344 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,Z5309,Z1404,Z1404⟩,⟨(R Z2345 u110 110),Z6080,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z3037 121),Z7034,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4644,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1712,(R Z5477 u91 91),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6324,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7189,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,Z7400,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z5084,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2004,Z5736,Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z6758,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4181,(R Z7595 u94 94),(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),(R Z5211 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2194,Z5856,Z2194,Z2194⟩,⟨(R u57 Z2918 57),Z6921,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4398,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1490,Z5338,Z1490,Z1490⟩,⟨(R u15 Z2410 15),Z6146,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3158,Z7062,Z3158,Z3158⟩⟩,⟨⟨Z859,Z4665,Z859,Z859⟩,⟨Z1789,(R Z5495 u91 91),Z1789,Z1789⟩,⟨Z2605,Z6426,Z2605,Z2605⟩,⟨Z3501,Z7224,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3829,Z7432,(R u68 Z174 68)⟩,⟨Z1108,Z5113,Z1108,Z1108⟩,⟨Z2028,Z5798,Z2028,Z2028⟩,⟨(R u117 Z2784 117),Z6790,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4238,Z7655,(R u65 Z430 65)⟩,⟨Z1299,Z5259,Z1299,Z1299⟩,⟨Z2228,Z5954,Z2228,Z2228⟩,⟨(R u121 Z2938 121),Z6943,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4540,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨Z2433,Z6214,Z2433,Z2433⟩,⟨Z3263,Z7093,Z3263,Z3263⟩⟩,⟨⟨Z917,Z4688,Z917,Z917⟩,⟨(R u4 Z1831 4),Z5540,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R Z6558 u94 94),Z2649,Z2649⟩,⟨Z3579,(R Z7255 u94 94),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7301,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4718,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5575,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2691,Z6680,Z2691,Z2691⟩⟩,⟨⟨Z281,Z3880,Z7471,Z281⟩,⟨Z1156,Z5173,Z1156,Z1156⟩,⟨(R u57 Z2095 57),Z5824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),(R Z6846 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4305,Z7779,(R u4 Z548 4)⟩,⟨Z1347,Z5294,Z1347,Z1347⟩,⟨(R u106 Z2272 106),Z6040,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z2999,(R Z6998 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z715 15),Z4626,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5429 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2472,Z6284,Z2472,Z2472⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7356 u94 94),Z88⟩,⟨Z1023,Z5059,Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u110 110),Z5721,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2732 53),Z6739,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4161,(R Z7526 u94 94),(R u4 Z340 4)⟩,⟨Z1189,Z5192,Z1189,Z1189⟩,⟨(R u106 Z2171 106),Z5843,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z2894 128),Z6905,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4354 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1431 96),(R Z5313 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6094,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3072,Z7042,Z3072,Z3072⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4648,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1741,(R Z5482 u91 91),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6340,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3452,Z7193,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7413 u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5088 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z5748,Z2010,Z2010⟩,⟨(R u117 Z2751 117),Z6768,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4187,(R Z7633 u94 94),(R u68 Z378 68)⟩,⟨(R u96 Z1226 96),(R (R Z5219 u91 91) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2212,(R Z5860 u124 124),Z2212,Z2212⟩,⟨(R u57 Z2926 57),Z6926,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4518,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1498 u94 94),(R Z5387 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2414 15),Z6172,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3232 u64 64),Z7068,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z888,Z4669,Z888,Z888⟩,⟨Z1805,(R (R Z5500 u91 91) u124 124),Z1805,Z1805⟩,⟨Z2610,Z6458,Z2610,Z2610⟩,⟨Z3534,Z7233,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3837,Z7438,(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),(R Z5145 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2038,Z5802,Z2038,Z2038⟩,⟨(R u117 Z2788 117),Z6801,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4247,Z7675,(R Z464 u42 42)⟩,⟨Z1310,Z5267,Z1310,Z1310⟩,⟨Z2236,Z5970,Z2236,Z2236⟩,⟨(R u121 Z2943 121),Z6964,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4550,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u15 Z1567 15),Z5408,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2441,Z6234,Z2441,Z2441⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7098,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z935,Z4692,Z935,Z935⟩,⟨(R u4 Z1837 4),(R Z5556 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6590,Z2661,Z2661⟩,⟨Z3591,Z7263,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7310 u94 94),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z4722 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z5579,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2714 u124 124),Z6716,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u15 Z301 15),Z3884,Z7477,(R u15 Z301 15)⟩,⟨Z1163,Z5177,Z1163,Z1163⟩,⟨(R u57 Z2102 57),Z5831,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2846 117),Z6885,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4311,Z7789,(R u4 Z557 4)⟩,⟨Z1364,Z5299,Z1364,Z1364⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R u57 Z3003 57),Z7006,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4632,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5458 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2488 128),Z6302,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,Z7364,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5070 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5725,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2738 117),Z6745,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4167,Z7575,(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),Z5199,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2182 106),(R Z5847 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u128 Z2902 128),Z6910,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z595,(R Z4362 u91 91),Z595,Z595⟩,⟨Z1450,(R (R Z5324 u91 91) u124 124),Z1450,Z1450⟩,⟨Z2402,Z6110,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7048,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4653,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5487 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2581,(R Z6362 u94 94),Z2581,Z2581⟩,⟨Z3465,Z7199,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,Z7420,(R u68 Z166 68)⟩,⟨Z1088,(R Z5096 u91 91),Z1088,Z1088⟩,⟨Z2016,Z5789,Z2016,Z2016⟩,⟨(R u53 Z2755 53),Z6776,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4196 u91 91),(R Z7643 u94 94),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨(R u121 Z2930 121),Z6933,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z655 14),Z4525,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1507,(R Z5394 u124 124),Z1507,Z1507⟩,⟨Z2418,Z6186,Z2418,Z2418⟩,⟨Z3237,(R Z7072 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z899,Z4674,Z899,Z899⟩,⟨Z1815,(R Z5505 u91 91),Z1815,Z1815⟩,⟨Z2634,Z6486,Z2634,Z2634⟩,⟨Z3547,Z7242,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3859,(R Z7444 u94 94),(R u65 Z213 65)⟩,⟨(R Z1127 u94 94),Z5159,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2056 u38 38),Z5809,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2808 53),(R Z6819 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4254 u91 91),Z7702,(R u106 Z482 106)⟩,⟨Z1317,Z5281,Z1317,Z1317⟩,⟨Z2240,(R Z5990 u94 94),Z2240,Z2240⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4594,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1571,(R Z5412 u124 124),Z1571,Z1571⟩,⟨(R Z2450 u79 79),Z6246,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7119,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z942,(R Z4698 u124 124),Z942,Z942⟩,⟨(R u68 Z1853 68),Z5562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6610,Z2666,Z2666⟩,⟨Z3596,Z7280,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34991 ok34991)
